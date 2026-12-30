"""Common non-numerical custody checks. No trajectory generators or diagnostics."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import platform
import sys
import math
import itertools

HERE = Path(__file__).resolve().parent
THREADS = ("VECLIB_MAXIMUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
           "BLIS_NUM_THREADS", "OMP_NUM_THREADS", "OMP_THREAD_LIMIT", "NUMEXPR_NUM_THREADS")
PHASE = (HERE / "phase.txt").read_text(encoding="ascii").strip()
if PHASE not in ("design", "primary"):
    raise ValueError("unrecognized phase")
LABEL = "D" if PHASE == "design" else "C"
SHAPES = {LABEL+"4": (4,5,6), LABEL+"5": (5,6,7)}
PINS = {k:v for k,v in {
    "D4": "42bfb0dfc7c2639faaeca67393e47abe28336d05daa9dcd9d3ab3dc096807c12",
    "D5": "830d64fd5d4227bbf427182887c22ee7d22064bdc6ac901b65ae6aea56035378",
    "C4": "205640e07ba63f5b1bd620ea95e92f6ef896e8dffef85aeefaadee27f972c49a",
    "C5": "51153b2ffc977a7685977a6cece2dd1fa63e9277827d4a9547482c53b38b9296"
}.items() if k in SHAPES}
CORE = "03e3c3e3960c145cf9680c9c591ec9220e4a1c80fbdaca44fb6fb20b048bd75b"
TABLE = "59e4ec701a86481d24af8509331f95d657199ec50505e19b6930a38955965ae9"
RULES = "2f84046f8f5e776e23f151bca24bafb29ef6effcc8f99811b6fdbb215901f3f3"
SOLVER = HERE/"solver/openwave/m12"
HEAD = "case,x,y,z,u0,v0,u1,v1,ax,ay,az,ex,ey,ez,chi"


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def check(ok, why):
    if not ok:
        raise ValueError(why)


def digest(blob):
    return hashlib.sha256(blob).hexdigest()


def sha(path):
    check(not path.is_symlink() and path.is_file(), "not a regular file "+path.name)
    return digest(path.read_bytes())


def save(path, obj):
    text = json.dumps(obj, ensure_ascii=False, allow_nan=False, sort_keys=True, indent=2)
    with path.open("x", encoding="utf-8", newline="\n") as f:
        f.write(text+"\n")


def unique(pairs):
    out = {}
    for k,v in pairs:
        check(k not in out, "duplicate JSON key "+k)
        out[k] = v
    return out


def read(path):
    def invalid(value):
        raise ValueError("invalid number "+str(value))
    return json.loads(path.read_bytes(), object_pairs_hook=unique, parse_constant=invalid)


def files(root):
    check(root.is_dir() and not root.is_symlink(), "invalid directory "+root.name)
    out = {}
    for p in sorted(root.rglob("*")):
        check(not p.is_symlink(), "symbolic link "+p.name)
        if p.is_dir():
            continue
        out[p.relative_to(root).as_posix()] = sha(p)
    return out


def manifest(entries):
    return "".join(f"{h}  {name}\n" for name,h in sorted(entries.items())).encode()


def environment():
    for key in THREADS:
        check(os.environ.get(key) == "1", "thread configuration "+key)
    import numpy as np
    check(sys.flags.isolated and sys.flags.dont_write_bytecode and sys.flags.optimize == 0,
          "use python -I -B without optimization")
    check(platform.python_implementation() == "CPython" and platform.python_version() == "3.12.16"
          and np.__version__ == "2.3.5", "wrong interpreter or library version")
    check(sys.float_info.rounds == 1 and sys.float_info.mant_dig == 53 and
          sys.byteorder == "little" and np.dtype(np.complex128).itemsize == 16,
          "numeric profile")
    libs = np.__config__.CONFIG["Build Dependencies"]
    return dict(python=platform.python_version(), implementation=platform.python_implementation(),
                compiler=platform.python_compiler(), numpy=np.__version__, machine=platform.machine(),
                system=platform.system(), release=platform.release(), byteorder=sys.byteorder,
                blas=libs["blas"]["name"], lapack=libs["lapack"]["name"],
                library_threads={k:os.environ[k] for k in THREADS},
                paths="CPU, binary64 and complex128, round to nearest")


def source_check(pin):
    anchor = HERE.parent/"CODE.sha256"
    check(sha(anchor) == pin, "source digest differs from the external pin")
    src = files(HERE)
    check(anchor.read_bytes() == manifest(src), "source inventory mismatch")
    for path, target in [("solver/openwave/m12/m12.py", CORE), ("protocol/03_INPUTS.csv",TABLE),
                         ("protocol/05_VERDICT.py",RULES)]:
        check(src[path] == target, "historical source pin "+path)
    solver = files(SOLVER)
    del solver["SHA256SUMS"]
    check((SOLVER/"SHA256SUMS").read_bytes() == manifest(solver), "solver inventory")
    check(files(HERE/"inputs") == {t+".csv":h for t,h in PINS.items()}, "fixture file set")
    for t,p in PINS.items():
        check(solver[t+".csv"] == p, "standalone fixture")
    return src


def input_proof(folder, tag):
    """Check all CSV integers without using a solver or generating new inputs."""
    shp = SHAPES[tag]
    V = math.prod(shp)
    path = folder / (tag+".csv")
    check(sha(path) == PINS[tag], "bad input digest "+tag)
    lines = path.read_text(encoding="ascii").splitlines()
    check(len(lines) == V+1 and lines[0] == HEAD, "input length or header")
    pts = list(itertools.product(*map(range, shp)))
    def word(r, field):
        key = "/".join(("M12-3D-v1", tag, *map(str,r), field)).encode("ascii")
        return 2*(hashlib.sha256(key).digest()[0] % 32)-31
    def at(r,d,j):
        return r[:d]+(j,)+r[d+1:]
    s,e = {},{}
    for r,line in zip(pts,lines[1:],strict=True):
        parts = line.split(",")
        check(parts[:4] == [tag,*map(str,r)] and len(parts) == 15, "row coordinates")
        vals = [int(x) for x in parts[4:]]
        check(vals[:7]+vals[-1:] == [word(r,k) for k in ("u0","v0","u1","v1","ax","ay","az","chi")],
              "word mismatch")
        s[r] = sum(v*v for v in vals[:4])
        e[r] = vals[7:10]
    # Group by the coordinates that are not averaged. Verify electric values from
    # their differences and the last member on each ring, without prefix sums.
    total = sum(s.values())
    groups = []
    for d in range(4):
        den = math.prod(shp[:d])
        sums = {}
        for r in pts:
            sums[r[d:]] = sums.get(r[d:],0) + V*s[r]
        check(all(val%den == 0 for val in sums.values()), "non-integral mean")
        groups.append({r:sums[r[d:]]//den for r in pts})
    rings = 0
    for r in pts:
        div = 0
        for d,L in enumerate(shp):
            prev = at(r,d,(r[d]-1)%L)
            diff = e[r][d]-e[prev][d]
            check(diff == groups[d][r]-groups[d+1][r], "electric difference")
            div += diff
            if r[d] == L-1:
                rings += 1
                check(e[r][d] == 128*V*word(at(r,d,0),("ex","ey","ez")[d]),"ring constant")
        check(div == V*s[r]-total, "integer Gauss")
    return dict(tag=tag,sha256=PINS[tag],sites=V,shape=shp,words=8*V,link_differences=3*V,
                ring_constants=rings,integer_gauss=V,density_numerator=total,
                density_denominator=16384*V,rho_bar=total/(16384*V))
