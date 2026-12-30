"""Read sealed records. No reference or solver imports and no reconstruction of evidence."""
from pathlib import Path
import math
import csv
import io
import shutil
import tempfile
import zipfile
import numpy as np
from locks import SHAPES, PINS, HERE, check, read, files, digest, input_proof

LEVELS = {6:1.0/40,12:1.0/80,24:1.0/160}
MUTANTS = ("B","BS","X","Y","Z","S2","P")
STAGES = ["entry",*"PBXYZSZYXBP"]
AXES = [0,1,2,2,1,0]
FIELDS = ("z","A","E")


def filename(arm, m):
    if arm in MUTANTS:
        check(m == 6, "mutant level")
        return f"M_{arm}.npz"
    return f"{arm}_m{m}.npz"


def expected_names(kind):
    if kind == "candidate":
        return {filename("C",m) for m in LEVELS} | {filename(a,6) for a in MUTANTS} | {"execution.json"}
    check(kind == "reference", "unexpected family")
    return {filename(a,m) for a in ("R12","R16") for m in LEVELS}


def identity(x,y):
    return x.dtype == y.dtype and x.shape == y.shape and x.tobytes("C") == y.tobytes("C")


def clean_state(blob, tag):
    """Third byte decoder, independent of both drivers."""
    check(digest(blob) == PINS[tag], "bad input digest "+tag)
    g = SHAPES[tag]
    z = np.empty((*g,2),complex)
    A = np.empty((*g,3))
    E = np.empty_like(A)
    chi = np.empty(g)
    total = 0
    count = math.prod(g)
    rows = csv.DictReader(io.StringIO(blob.decode("ascii")))
    for r,item in zip(np.ndindex(g),rows,strict=True):
        check(item.pop("case") == tag, "case label")
        t = {k:int(v) for k,v in item.items()}
        check(tuple(t[k] for k in "xyz") == r,"coordinates")
        for c in range(2):
            u,v = t["u"+str(c)],t["v"+str(c)]
            z[r+(c,)] = complex(u/128,v/128)
            total += u*u+v*v
        for d,k in enumerate("xyz"):
            A[r+(d,)] = t["a"+k]/64
            E[r+(d,)] = t["e"+k]/(32768*count)
        chi[r] = t["chi"]/32
    return {"z":z, "A":A, "E":E, "chi":chi, "rho_bar":total/(16384*count)}


def schema(arm,m,shape):
    mutant = arm in MUTANTS
    length = 2 if mutant else m+1
    base = {"n":("i8",(length,)), "h":("f8",()),"tag":("U",()),"rho_bar":("f8",())}
    if arm in ("R12","R16"):
        base["degree"] = ("i8",())
    if arm != "R16":
        base.update(stages=("U",(12,)),axes=("i8",(6,)))
    if arm == "R12":
        base.update(b=("f8",(*shape,3)),Q=("f8",(6,*shape)))
    if arm == "C" or mutant:
        base.update(B_before=("f8",(2,*shape,3)),B_after=("f8",(2,*shape,3)))
    if mutant:
        base["fault"] = ("U",())
    if arm == "C":
        base["chi"] = ("f8",shape)
    for k in FIELDS:
        dtype,grid = ("c16",(*shape,2)) if k == "z" else ("f8",(*shape,3))
        base[k] = (dtype,(length,*grid))
        if arm != "R16":
            base["trace_"+k] = (dtype,(12,*grid))
        if arm == "C":
            base["return_"+k] = (dtype,grid)
            base["gauge_"+k] = (dtype,(length,*grid))
    return base


def load_arrays(path, spec):
    with zipfile.ZipFile(path) as z:
        names = z.namelist()
        check(len(names) == len(spec) and set(names) == {s+".npy" for s in spec},
              "NPZ key set "+path.name)
        check(all(0 < it.file_size < 2000000 for it in z.infolist()), "array lengths")
    with np.load(path,allow_pickle=False) as archive:
        arrays = {k:archive[k] for k in spec}
    for key, (dt,sh) in spec.items():
        arr = arrays[key]
        check(arr.dtype.kind == "U" if dt == "U" else arr.dtype == np.dtype("<"+dt),
              "dtype "+key)
        check(arr.flags.c_contiguous and arr.shape == sh and arr.size > 0, "storage "+key)
        if arr.dtype.kind in "fc":
            check(np.isfinite(arr).all(), "nonfinite "+key)
    return arrays


def inspect(arr,tag,m,arm,start):
    check(arr["tag"].item() == tag and arr["h"].item() == LEVELS[m], "tag or h")
    check(arr["rho_bar"].item() == start["rho_bar"], "initial background")
    check(arr["n"].tolist() == list(range(2 if arm in MUTANTS else m+1)), "step schedule")
    if arm == "C":
        check(identity(arr["chi"],start["chi"]), "gauge field")
    if arm in MUTANTS:
        check(arr["fault"].item() == arm, "mutant label")
    if arm.startswith("R"):
        check(arr["degree"].item() == int(arm[1:]),"Taylor degree")
    for f in FIELDS:
        check(identity(arr[f][0],start[f]),"start "+f)
    if arm != "R16":
        check(arr["stages"].tolist() == STAGES and arr["axes"].tolist() == AXES, "stages or axes")
        for f in FIELDS:
            hist = arr["trace_"+f]
            check(identity(hist[0],arr[f][0]) and identity(hist[-1],arr[f][1]), "trace equality "+f)
    if arm == "C" or arm in MUTANTS:
        check(identity(arr["B_before"],arr["trace_E"][[1,9]]) and
              identity(arr["B_after"],arr["trace_E"][[2,10]]), "B snapshot identity")
    if arm == "R12":
        # Relate the signed reference witnesses to their actual saved updates.
        for j in (2,10):
            check(identity(arr["trace_E"][j-1] + (LEVELS[m]/2)*arr["b"],arr["trace_E"][j]),
                  "reference force evidence")
        for i,j in enumerate((3,4,5,7,8,9)):
            E = arr["trace_E"][j-1].copy()
            E[...,AXES[i]] -= 0.5*arr["Q"][i]
            check(identity(E,arr["trace_E"][j]),"reference integrated current evidence")


def inspect_fault(data, arm):
    """Witness the intended location and the unchanged paths up to it."""
    clean, variant = data["C"],data[arm]
    j = {"B":2,"BS":2,"X":3,"Y":4,"Z":5,"S2":6,"P":11}[arm]
    for f in FIELDS:
        k = "trace_"+f
        check(identity(clean[k][:j],variant[k][:j]), "premature divergence "+arm)
    changed = {}
    for f in FIELDS:
        k = "trace_"+f
        loc = np.argwhere(clean[k][j] != variant[k][j])
        if len(loc):
            changed[f] = sorted({int(x[-1]) for x in loc})
    if arm in ("B","BS"):
        check(set(changed) == {"E"} and identity(clean["trace_z"],variant["trace_z"]),"magnetic fault scope")
        check(identity(clean["trace_A"][:11],variant["trace_A"][:11]),"potential before last P")
        check(all(not identity(variant["B_after"][i]-variant["B_before"][i],
                               clean["B_after"][i]-clean["B_before"][i]) for i in (0,1)),
              "magnetic alterations")
    elif arm in ("X","Y","Z"):
        d = "XYZ".index(arm)
        check(changed == {"E":[d]} and identity(clean["trace_z"],variant["trace_z"])
              and identity(clean["trace_A"][:11],variant["trace_A"][:11]), "axis fault scope")
        for b in range(3):
            if b != d:
                check(identity(clean["trace_E"][...,b],variant["trace_E"][...,b]),
                      "cross-axis mutation")
    elif arm == "P":
        check(set(changed) == {"A"} and
              all(identity(variant["trace_"+f][10],variant["trace_"+f][11]) for f in FIELDS),
              "missing final drift")
    else:
        check(changed == {"z":[1]} and
              identity(variant["trace_z"][6,...,1],variant["trace_z"][5,...,1]),"S2 fault scope")
    return {"first_changed_stage":j,"components_at_first_change":changed}


def inventory(raw,tag,pins):
    for kind in ("candidate","reference"):
        root = raw/kind/tag
        check(not root.is_symlink() and root.is_dir(), "missing directory "+kind)
        check({p.name for p in root.iterdir()} == expected_names(kind), "file set "+kind)
        check(files(root) == pins[kind][tag], "raw digest "+kind)


def load(inputs,raw,tag,pins):
    check(tag in SHAPES, "tag outside selected phase")
    input_proof(inputs,tag)
    inventory(raw,tag,pins)
    blob = (inputs/(tag+".csv")).read_bytes()
    start = clean_state(blob,tag)
    index = read(HERE/"variants/index.json")
    events = read(raw/"candidate"/tag/"execution.json")
    check(set(events) == expected_names("candidate")-{"execution.json"}, "event set")
    data, log = {}, {}
    for m in LEVELS:
        row = data[m] = {}
        for arm in ("C","R12","R16",*(MUTANTS if m == 6 else ())):
            name = filename(arm,m)
            kind = "reference" if arm.startswith("R") else "candidate"
            spec = schema(arm,m,SHAPES[tag])
            arr = row[arm] = load_arrays(raw/kind/tag/name,spec)
            inspect(arr,tag,m,arm,start)
            info = log[name] = dict(arrays=len(spec),snapshots=len(arr["n"]),
                                    scalars=sum(v.size for v in arr.values()),sha256=pins[kind][tag][name])
            if kind == "candidate":
                key = "clean" if arm == "C" else arm
                pin = index[key]
                hits = sorted([[int(k),v] for k,v in pin["changed_lines_in_trace"].items()])
                expected = dict(arm=key,h=LEVELS[m],observed_lines_and_axes=hits,stages=STAGES,axes=AXES,
                        source=pin["unobserved"],trace_source=pin["observed"],
                        endpoint_sha256={k:digest(arr[k][1].tobytes("C")) for k in FIELDS},
                        sha256=pins[kind][tag][name])
                check(events[name] == expected, "source and coverage "+name)
                info.update(trace_equal=True, changed_lines_and_axes=hits)
            if arm in MUTANTS:
                info.update(inspect_fault(row,arm))
    return blob,data,log


def challenges(inputs,raw,tag,pins):
    """Material copies. Each is tested with the same loader and original pins."""
    tests = {"deleted_reference":"file set reference", "edited_input":"bad input digest "+tag,
             "swapped_case":"bad input digest "+tag, "missing_level":"file set candidate",
             "modified_raw":"raw digest candidate", "swapped_archive":"raw digest candidate"}
    results = {}
    other = next(t for t in SHAPES if t != tag)
    for name,want in tests.items():
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for k in ("candidate","reference"):
                shutil.copytree(raw/k/tag,root/k/tag,copy_function=shutil.copyfile)
            inp = root/(tag+".csv")
            shutil.copyfile(inputs/inp.name,inp)
            if name == "deleted_reference":
                (root/"reference"/tag/"R12_m6.npz").unlink()
            elif name == "edited_input":
                b = bytearray(inp.read_bytes())
                b[b.index(b"\n")+len(tag.encode("ascii")+b",0,0,0,")+2] ^= 1
                inp.write_bytes(b)
            elif name == "swapped_case":
                shutil.copyfile(inputs/(other+".csv"),inp)
            elif name == "missing_level":
                for k,arm in [("candidate","C"),("reference","R12"),("reference","R16")]:
                    (root/k/tag/filename(arm,12)).unlink()
            elif name == "modified_raw":
                p = root/"candidate"/tag/"C_m6.npz"
                b = bytearray(p.read_bytes())
                b[120] ^= 1
                p.write_bytes(b)
            else:
                shutil.copyfile(raw/"candidate"/other/"C_m6.npz",root/"candidate"/tag/"C_m6.npz")
            actual = None
            try:
                load(root,root,tag,pins)
            except ValueError as exc:
                actual = str(exc)
            results[name] = {"expected":want, "observed":actual, "detected":actual == want}
    return results
