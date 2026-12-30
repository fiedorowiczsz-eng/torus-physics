"""Static input recipe. Offline. No field solver, time evolution or output files."""
import hashlib
import itertools
from pathlib import Path
import sys

CASES = {"D4": (4, 5, 6), "D5": (5, 6, 7), "C4": (4, 5, 6), "C5": (5, 6, 7)}
HEADER = b"case,x,y,z,u0,v0,u1,v1,ax,ay,az,ex,ey,ez,chi\n"
PINS = {'D4': '42bfb0dfc7c2639faaeca67393e47abe28336d05daa9dcd9d3ab3dc096807c12', 'D5': '830d64fd5d4227bbf427182887c22ee7d22064bdc6ac901b65ae6aea56035378', 'C4': '205640e07ba63f5b1bd620ea95e92f6ef896e8dffef85aeefaadee27f972c49a', 'C5': '51153b2ffc977a7685977a6cece2dd1fa63e9277827d4a9547482c53b38b9296'}
ALL = '59e4ec701a86481d24af8509331f95d657199ec50505e19b6930a38955965ae9'

def digest(data):
    return hashlib.sha256(data).hexdigest()

def word(tag, xyz, name):
    key = "/".join(("M12-3D-v1", tag, *map(str, xyz), name))
    return 2 * (hashlib.sha256(key.encode("ascii")).digest()[0] % 32) - 31

def replace_axis(p, axis, k):
    return p[:axis] + (k,) + p[axis+1:]

def body(tag):
    dim = CASES[tag]
    points = list(itertools.product(*map(range, dim)))
    volume = len(points)
    z = {p: [word(tag, p, f) for f in ("u0","v0","u1","v1")] for p in points}
    m = {p: volume * sum(x*x for x in z[p]) for p in points}
    e = {p: [] for p in points}
    for d, length in enumerate(dim):
        avg = {}
        for p in points:
            numer = sum(m[replace_axis(p, d, t)] for t in range(length))
            avg[p], rem = divmod(numer, length)
            if rem:
                raise ArithmeticError("nonintegral construction")
        for p in points:
            prefix = 0
            for t in range(p[d]+1):
                at = replace_axis(p,d,t)
                prefix += m[at] - avg[at]
            offset = 128 * volume * word(tag, replace_axis(p,d,0), ("ex","ey","ez")[d])
            e[p].append(offset + prefix)
        m = avg
    lines = []
    for p in points:
        a = [word(tag,p,f) for f in ("ax","ay","az")]
        row = [tag, *p, *z[p], *a, *e[p], word(tag,p,"chi")]
        lines.append(",".join(map(str,row)) + "\n")
    return "".join(lines).encode("ascii")

def check(data):
    if digest(data) != ALL:
        raise ValueError("input file digest")
    expected = HEADER
    for name in CASES:
        b = body(name)
        if digest(HEADER+b) != PINS[name]:
            raise ValueError("case digest "+name)
        expected += b
    if data != expected:
        raise ValueError("input bytes differ from recipe")
    return len(data.splitlines())-1

if __name__ == "__main__":
    if len(sys.argv) != 1:
        raise SystemExit("Check only. No options or overwrite mode.")
    try:
        count = check(Path(__file__).with_name("03_INPUTS.csv").read_bytes())
    except (OSError,ValueError,ArithmeticError) as err:
        raise SystemExit("Invalid input set: "+str(err))
    print("Static input bytes verified.", count, "sites in four fixtures. No evolution.")
