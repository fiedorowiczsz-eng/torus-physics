"""M12.2 independent reader. Usage: python3 -IB audit/second/derive.py ROOT
Reads sealed artifacts and static inputs. No solver imports or writes. JSON on stdout.
"""
import os
THREADS = "OMP_NUM_THREADS OMP_THREAD_LIMIT OPENBLAS_NUM_THREADS MKL_NUM_THREADS VECLIB_MAXIMUM_THREADS NUMEXPR_NUM_THREADS BLIS_NUM_THREADS".split()
for key in THREADS:
    os.environ[key] = "1"
import csv, difflib, hashlib, io, json, math, sys, zipfile
from pathlib import Path
from itertools import combinations, product
from copy import deepcopy
import numpy as np

M = {6:1/40, 12:1/80, 24:1/160}
GRID = {"C4":(4,5,6), "C5":(5,6,7)}
HASH = {"C4":"205640e07ba63f5b1bd620ea95e92f6ef896e8dffef85aeefaadee27f972c49a",
        "C5":"51153b2ffc977a7685977a6cece2dd1fa63e9277827d4a9547482c53b38b9296"}
TABLE = "59e4ec701a86481d24af8509331f95d657199ec50505e19b6930a38955965ae9"
CODE = "5389b8af43bfd014cf79e4684c3630b62d93ecaf8551b9068ee8810278b35c3c"
CORE = "03e3c3e3960c145cf9680c9c591ec9220e4a1c80fbdaca44fb6fb20b048bd75b"
COMMIT = "34e981366ec986c23cc4b737028957258147e8a0"
MERGE = "5e5c23d4d697e767cf010f5477dbec1f5c84fae6"
HANDOFF = "1f9bdaf18406224748071138f94a84106d29ced4ed63f31711ad8fc2b7fe7bf3"
FAULTS = ("B","BS","X","Y","Z","S2","P")
STAGE = ["entry",*"PBXYZSZYXBP"]
AXES = [0,1,2,2,1,0]
FIELDS = "zAE"
HOPS = dict(zip([3,4,5,7,8,9],AXES))
AX = range(3)
def check(test, why):
    if not test:
        raise ValueError(why)
def sha(b):
    return hashlib.sha256(b).hexdigest()
def digest(p):
    return sha(p.read_bytes())
def unique(items):
    d = dict(items)
    check(len(items)==len(d),"duplicate JSON key")
    return d
def read(p):
    return json.loads(p.read_bytes(), object_pairs_hook=unique)
def tree(p):
    paths = list(p.rglob("*"))
    check(p.is_dir() and not p.is_symlink() and not any(x.is_symlink() for x in paths),"unexpected link")
    return {x.relative_to(p).as_posix():digest(x) for x in sorted(paths) if x.is_file()}
def same(x,y):
    return x.dtype==y.dtype and x.shape==y.shape and x.tobytes()==y.tobytes()

def variants(trial, index):
    # Compare diffs as data. Verify each observation changes only snapshot/read calls.
    folder = trial/"variants"
    solver = trial/"solver/openwave/m12/m12.py"
    events = {"clean":[], "B":[[121,None],[137,None]], "BS":[[121,None],[137,None]],
              "P":[[140,None]], "S2":[[130,None]], **{k:[[129,i]] for i,k in enumerate("XYZ")}}
    def lines(p):
        return p.read_text().splitlines(True)
    def patch(x,y):
        diff = "".join(difflib.unified_diff(lines(x),lines(y),x.name,y.name,n=2))
        check(diff==y.with_suffix(".diff").read_text(),"source diff "+y.name)
    check(index==read(folder/"index.json") and set(index)==set(events),"variant index")
    for f, fired in events.items():
        plain = solver if f=="clean" else folder/(f+".py")
        trace = folder/(f+"_trace.py")
        if f!="clean":
            patch(solver,plain)
        patch(plain,trace)
        stripped = [l for l in lines(trace) if not l.strip().startswith(("snapshot(","magnetic("))]
        check(stripped==lines(plain) and len(lines(trace))-len(stripped)==12, "trace additions "+f)
        v = index[f]
        check(v["observed"]==digest(trace) and v["unobserved"]==digest(plain),"source hash "+f)
        check(v["changed_lines_in_trace"]=={str(k):a for k,a in fired},"event index "+f)
    return events

def envelope(root):
    w = root/"work/m12-primary"
    t,r = w/"trial", w/"record"
    pin = read(root/"logs/independent-anchor.json")
    hand = read(r/"handoff.json")
    check(digest(r/"handoff.json")==pin["handoff"]==HANDOFF,"handoff")
    check(hand["seals"]==pin["seals"] and tree(r/"jobs")==hand["job_files"],"handoff children")
    check(digest(w/"CODE.sha256")==hand["source_manifest_sha256"]==CODE,"inventory")
    code = tree(t)
    rows = (w/"CODE.sha256").read_text().splitlines()
    check(len(rows)==len(code)==57 and {l[66:]:l[:64] for l in rows}==code,"code tree")
    check((w/"OPENWAVE_COMMIT").read_text().strip()==MERGE and (t/"phase.txt").read_text().strip()=="primary","phase")
    pre = read(r/"preflight.json")
    check(digest(r/"preflight.json")==hand["preflight_sha256"] and pre["source_manifest_sha256"]==CODE
          and pre["accepted_at"]==MERGE and pre["phase"]=="primary" and pre["task_id"]=="M12.2"
          and pre["solver_sha256"]==CORE==code["solver/openwave/m12/m12.py"]
          and pre["rules_sha256"]==code["protocol/05_VERDICT.py"]
          and pre["table_sha256"]==TABLE==code["protocol/03_INPUTS.csv"], "preflight")
    env = pre["environment"]
    check(env["library_threads"]==dict.fromkeys(THREADS,"1") and
          [env[x] for x in ("implementation","python","numpy","byteorder")]==["CPython","3.12.16","2.3.5","little"],"recorded environment")
    events = variants(t,pre["variant_index"])
    check(set(x.name for x in r.iterdir())=={"jobs","raw","candidate.json","reference.json","preflight.json","handoff.json"}
          and set(x.name for x in (r/"raw").iterdir())=={"candidate","reference"},"record inventory")
    for role, count in (("candidate",22),("reference",12)):
        seal = read(r/(role+".json"))
        files = tree(r/"raw"/role)
        check(digest(r/(role+".json"))==pin["seals"][role] and len(files)==pin["sealed_files"][role]==count
              and seal["source_manifest_sha256"]==CODE and seal["family"]==role and seal["assets"]==files,"seal "+role)
        for tag in GRID:
            sub = {k[3:]:v for k,v in files.items() if k.startswith(tag+"/")}
            report = {"input_sha256":HASH[tag], "output_sha256":sub, "tag":tag,
                      "source_sha256":code["candidate.py" if role=="candidate" else "taylor.py"]}
            if role=="candidate":
                report["core_sha256"] = CORE
            check(read(r/"jobs"/(role+"_"+tag+".stdout"))==seal["reports"][tag]==report,"producer report")
    return t, r, pre, events, dict(handoff=HANDOFF, seals=hand["seals"], source=CODE, source_files=len(code),
                                  inputs=HASH, table=TABLE, solver=CORE, revision=COMMIT, accepted=MERGE,
                                  job_files=len(hand["job_files"]), environment=env)

def input_data(t, tag, pre):
    grid = GRID[tag]
    v = math.prod(grid)
    payload = (t/"inputs"/(tag+".csv")).read_bytes()
    full = (t/"protocol/03_INPUTS.csv").read_bytes().splitlines(True)
    check(len(full)==661 and sha(payload)==HASH[tag] and payload==(t/"solver/openwave/m12"/(tag+".csv")).read_bytes()
          and payload==full[0]+b"".join(x for x in full[1:] if x.startswith(tag.encode()+b",")),"input bytes")
    header, *rows = list(csv.reader(io.StringIO(payload.decode("ascii"))))
    check(header=="case x y z u0 v0 u1 v1 ax ay az ex ey ez chi".split() and len(rows)==v,"input schema")
    data = np.empty((*grid,11),np.int64)
    def word(idx,name):
        label = "M12-3D-v1/"+tag+"/" + "/".join(map(str,idx)) + "/" + name
        return 2*(hashlib.sha256(label.encode("ascii")).digest()[0]%32)-31
    for row,idx in zip(rows,np.ndindex(grid),strict=True):
        check(row[:4]==[tag,*map(str,idx)],"site order")
        data[idx] = list(map(int,row[4:]))
        for j in [*range(7),10]:
            check(data[idx][j]==word(idx,header[4+j]),"input word")
    s = (data[...,:4]**2).sum(-1)
    q = v*s
    div = np.zeros_like(s)
    for a in AX:
        qt = q.sum(a,keepdims=True)
        check(not np.any(qt%grid[a]),"integer line average")
        q2 = np.broadcast_to(qt//grid[a],grid)
        e = data[...,7+a]
        de = e-np.roll(e,1,a)
        check(np.array_equal(de,q-q2),"electric numerator difference")
        for idx in np.ndindex(grid):
            if idx[a]==0:
                last = (*idx[:a],-1,*idx[a+1:])
                check(e[last]==128*v*word(idx,header[11+a]),"ring constant")
        div += de
        q = q2
    check(np.array_equal(div,v*s-s.sum()),"initial integer Gauss")
    rho0 = int(s.sum())/(16384*v)
    z = (data[...,0:4:2]+1j*data[...,1:4:2])/128
    start = (z,data[...,4:7]/64,data[...,7:10]/(32768*v))
    info = dict(tag=tag,sha256=HASH[tag],shape=list(grid),sites=v,words=8*v,integer_gauss=v,
                link_differences=3*v,ring_constants=sum(v//a for a in grid),
                density_numerator=int(s.sum()),density_denominator=16384*v,rho_bar=rho0)
    check(info==pre["inputs"][tag],"input preflight")
    return start, data[...,10]/32, rho0, info, payload

def validate(d, tag, arm, m, start, chi, rho0):
    grid = GRID[tag]
    n = 2 if arm in FAULTS else m+1
    meta = dict(n=np.arange(n,dtype="<i8"),h=np.array(M[m]),tag=np.array(tag),rho_bar=np.array(rho0))
    spec = {}
    def fields(prefix,lead):
        for k,last,typ in zip(FIELDS,(2,3,3),("<c16","<f8","<f8")):
            spec[prefix+k]=(lead+grid+(last,),typ)
    fields("",(n,))
    if arm!="R16":
        fields("trace_",(12,))
        meta.update(stages=np.array(STAGE),axes=np.array(AXES,dtype="<i8"))
    if arm.startswith("R"):
        meta["degree"] = np.array(int(arm[1:]),dtype="<i8")
        if arm=="R12":
            spec.update(Q=((6,*grid),"<f8"),b=((*grid,3),"<f8"))
    else:
        spec["B_before"]=spec["B_after"]=((2,*grid,3),"<f8")
        if arm=="C":
            fields("gauge_",(n,))
            fields("return_",())
            meta["chi"]=chi
        else:
            meta["fault"]=np.array(arm)
    check(d.keys()==spec.keys()|meta.keys(),"member set")
    for k,x in d.items():
        check(x.flags.c_contiguous, "layout "+k)
        if k in meta:
            check(same(x,meta[k]), "metadata "+k)
        else:
            check((x.shape,x.dtype.str)==spec[k] and np.isfinite(x).all(),"numeric "+k)
    for k,x in zip(FIELDS,start):
        check(same(d[k][0],x),"initial "+k)
        if arm!="R16":
            check(same(d["trace_"+k][0],x) and same(d["trace_"+k][-1],d[k][1]), "trace equality "+k)
    if not arm.startswith("R"):
        check(same(d["trace_E"][[1,9]],d["B_before"]) and same(d["trace_E"][[2,10]],d["B_after"]),"B copies")

def reject(fn, expected):
    try:
        fn()
    except ValueError as exc:
        check(str(exc)==expected,"unexpected rejection "+str(exc))
        return expected
    raise ValueError("missed rejection "+expected)

def load_case(t,r,tag,pre,events):
    start, chi, rho0, info, payload = input_data(t,tag,pre)
    schedule = {(m,a):("candidate" if a=="C" else "reference",f"{a}_m{m}.npz")
                for m in M for a in ("C","R12","R16")}
    schedule.update({(6,f):("candidate","M_"+f+".npz") for f in FAULTS})
    raw = r/"raw"
    blobs = {(role,p.name):p.read_bytes() for role in ("candidate","reference") for p in (raw/role/tag).glob("*.npz")}
    wanted = {(role,k.split("/")[1]):v for role in ("candidate","reference")
              for k,v in read(r/(role+".json"))["assets"].items() if k.startswith(tag+"/") and k.endswith(".npz")}
    def screen(d,b):
        check(sha(b)==HASH[tag],"input hash")
        check(d.keys()==wanted.keys()==set(schedule.values()),"schedule")
        check({k:sha(x) for k,x in d.items()}==wanted,"asset hash")
    screen(blobs,payload)
    # Copy-on-write in-memory file views. Mutate no retained bytes.
    tests = {}
    for kind,removed in [("missing_reference",[(6,"R12")]),("missing_level",[(24,a) for a in ("C","R12","R16")])]:
        copy = blobs.copy()
        for key in removed:
            del copy[schedule[key]]
        tests[kind]=reject(lambda:screen(copy,payload),"schedule")
    b = bytearray(payload)
    b[b.index(10)+4]^=1
    tests["byte"]=reject(lambda:screen(blobs,bytes(b)),"input hash")
    other = "C5" if tag=="C4" else "C4"
    flipped = {(role,name):(raw/role/other/name).read_bytes() for role,name in blobs}
    tests["case_swap"]=reject(lambda:screen(flipped,payload),"asset hash")
    data = {}
    execution = read(raw/"candidate"/tag/"execution.json")
    check(set(execution)=={name for role,name in blobs if role=="candidate"},"execution list")
    for (m,a),(role,name) in schedule.items():
        blob = blobs[role,name]
        with zipfile.ZipFile(io.BytesIO(blob)) as zipdata, np.load(io.BytesIO(blob),allow_pickle=False) as archive:
            d = {key:archive[key] for key in archive.files}
            check(sorted(zipdata.namelist())==sorted(k+".npy" for k in d),"ZIP members")
        validate(d,tag,a,m,start,chi,rho0)
        data[m,a] = d
        if role=="candidate":
            f = "clean" if a=="C" else a
            v = pre["variant_index"][f]
            rec = dict(arm=f,axes=AXES,stages=STAGE,observed_lines_and_axes=events[f],h=M[m],sha256=sha(blob),
                       source=v["unobserved"],trace_source=v["observed"],
                       endpoint_sha256={k:sha(d[k][1].tobytes()) for k in FIELDS})
            check(rec==execution[name],"event or endpoint hash "+name)
    info.update(files=len(blobs),arrays=sum(map(len,data.values())),ordinary_traces=3,mutant_traces=7,
                reference_traces=3,observed_fault_events=sum(map(len,events.values())))
    extra = {}
    for key,idx,value,reason in [
            ("h",(),1/80,"metadata h"),("n",3,2,"metadata n"),("axes",0,2,"metadata axes"),
            ("stages",2,"X","metadata stages"),("tag",(),other,"metadata tag"),
            ("z",(0,0,0,0,1),0,"initial z"),("trace_z",(-1,0,0,0,0),0,"trace equality z"),
            ("B_after",(0,0,0,0,0),0,"B copies"),("E",(3,0,0,0,0),math.nan,"numeric E"),
            ("chi",(1,1,1),math.inf,"metadata chi")]:
        d = deepcopy(data[6,"C"])
        d[key][idx]=value
        extra[key]=reject(lambda:validate(d,tag,"C",6,start,chi,rho0),reason)
    for key,new in [("E",data[6,"C"]["E"].astype("f4")),("A",data[6,"C"]["A"][:-1])]:
        d = dict(data[6,"C"],**{key:new})
        extra["format_"+key]=reject(lambda:validate(d,tag,"C",6,start,chi,rho0),"numeric "+key)
    return data, start, chi, rho0, info, tests, extra

def peak(x,field=None):
    mag = np.abs(x)
    check(mag.size and np.isfinite(mag).all(),"empty or nonfinite peak")
    idx = np.unravel_index(mag.argmax(),mag.shape)
    val = x[idx]
    return dict(max=float(mag[idx]),index=list(map(int,idx)),field=field,
                signed=[float(val.real),float(val.imag)] if np.iscomplexobj(x) else float(val))
def largest(seq):
    return max(seq,key=lambda p:p["max"])
def state(d,n=slice(None),prefix=""):
    return tuple(d[prefix+k][n] for k in FIELDS)
def distance(x,y):
    return largest(peak(a-b,k) for k,a,b in zip(FIELDS,x,y,strict=True))
def density(z):
    return (z.real*z.real+z.imag*z.imag).sum(-1)
def plus(x,a):
    return np.roll(x,-1,axis=a)
def flux(A):
    return {(a,b): (plus(A[...,b],a)-A[...,b])-(plus(A[...,a],b)-A[...,a]) for a,b in combinations(AX,2)}
def force(A):
    f = flux(A)
    out = np.zeros_like(A)
    for (a,b),face in f.items():
        out[...,a] += face-np.roll(face,1,b)
        out[...,b] -= face-np.roll(face,1,a)
    return out
def hamiltonian(x):
    z,A,E = x
    terms = [0.5*E**2, 0.25*density(z)**2]
    terms += [0.5*f**2 for f in flux(A).values()]
    for a in AX:
        dz = plus(z,a) - np.exp(.5j*A[...,a,None])*z
        terms += [0.5*dz.real**2,0.5*dz.imag**2]
    return math.fsum(t for block in terms for t in block.flat)
def invariants(d,bar):
    rho = density(d["z"])
    N = np.array([math.fsum(r.flat) for r in rho])
    E = d["E"]
    div = sum(E[...,a]-np.roll(E[...,a],1,a+1) for a in AX)
    return N,div-0.5*(rho-bar)
def gauge(d,chi):
    return (np.exp(.5j*chi[...,None])*d["z"], d["A"]+np.stack([plus(chi,a)-chi for a in AX],-1),d["E"])
def increments(d):
    return d["trace_E"][[2,10]]-d["trace_E"][[1,9]]
def compare_traces(c,r):
    gaps = [distance(state(c,j,"trace_"),state(r,j,"trace_")) for j in range(1,12)]
    return gaps,[peak(x-.5*float(r["h"])*r["b"],"E") for x in increments(c)]
def measure(c,r,t,chi,bar):
    st,b = compare_traces(c,r)
    ref = distance(state(r),state(t))
    x = gauge(c,chi)
    out = dict(first=distance(state(c,1),state(r,1)),stages=largest(st),b1=b[0],b2=b[1],
               track=distance(state(c),state(r)),reverse=distance(state(c,Ellipsis,"return_"),state(c,0)),
               gauge=distance(state(c,prefix="gauge_"),x),gauge0=distance(state(c,0,"gauge_"),tuple(y[0] for y in x)),
               endpoint=distance(state(c,-1),state(r,-1)),reference_gap=ref)
    for name,d in (("",c),("R12_",r),("R16_",t)):
        n,g = invariants(d,bar)
        out[name+"norm"]=peak(n/n[0]-1,"N")
        out[name+"gauss"]=peak(g,"G")
    return out,st

def hop_residuals(z, links, a, tau, z_saved, delta_e, sign, q_saved=None):
    """Residuals at ONE retained transition. No output is passed to the next."""
    n = z.shape[a]
    row = np.arange(n)
    col = (row+1)%n
    x = np.moveaxis(z,a,-2)
    U = np.exp(-.5j*np.moveaxis(links,a,-1))
    I = np.eye(n,dtype=complex)
    L = np.broadcast_to(I,(*U.shape,n)).copy()
    L[...,row,col] = -0.5*U
    L[...,col,row] = -0.5*U.conj()
    # Closed, nine-point Newton-Cotes integration. Re-evaluate from x at each node.
    weights = (989,5888,-928,10496,-4540,10496,-928,5888,989)
    integral = np.zeros(U.shape)
    for k,w in enumerate(weights):
        D = (-1j*tau*(k/8))*L
        D2 = D@D
        even = 30240*I + D2@(3360*I+30*D2)
        odd = D@(15120*I+D2@(420*I+D2))
        u = np.linalg.solve(even-odd,(even+odd)@x) if k else x
        integral += w*(U*(u.conj()*u[...,col,:]).sum(-1)).imag
    Q = np.moveaxis(integral*(tau/28350),-1,a)
    residuals = dict(z=peak(z_saved-np.moveaxis(u,-2,a),"z"),
                     current=peak(delta_e+sign*0.5*Q,"E"))
    if q_saved is not None:
        residuals["Q"]=peak(q_saved-Q,"Q")
    return residuals

def probe(d,arm):
    # Every subtraction uses the recorded input AND recorded output of this stage.
    tau = float(d["h"])/2
    probes = {}
    if "b" in d:
        probes["force"] = peak(d["b"]-force(d["trace_A"][1]),"b")
    for j in range(1,12):
        z,A,E = state(d,j-1,"trace_")
        z1,A1,E1 = state(d,j,"trace_")
        label = f"{j:02}_{STAGE[j]}_"
        untouched = {"z":z1-z,"A":A1-A,"E":E1-E}
        if j in HOPS:
            a = HOPS[j]
            sign = -1 if arm=="XYZ"[a] and j<=5 else 1
            q = d["Q"][list(HOPS).index(j)] if "Q" in d else None
            checks = hop_residuals(z,A[...,a],a,tau,z1,(E1-E)[...,a],sign,q)
            probes.update({label+k:v for k,v in checks.items()})
            del untouched["z"]
            untouched["E"][...,a]=0
        elif j==6:
            phase = np.exp(-1j*tau*density(z))[...,None]
            res = z1-z*phase
            if arm=="S2":
                res[...,1]=z1[...,1]-z[...,1]
            probes[label+"phase"]=peak(res,"z")
            del untouched["z"]
        elif j in (2,10):
            factor = {"B":-1,"BS":.5 if j==2 else 1.5}.get(arm,1)
            probes[label+"impulse"]=peak((E1-E)-factor*tau*force(A),"E")
            del untouched["E"]
        elif j==1 or arm!="P":
            probes[label+"drift"]=peak((A1-A)+tau*E,"A")
            del untouched["A"]
        probes[label+"inert"]=largest(peak(y,k) for k,y in untouched.items())
    return probes

def activity(start,chi,r,bar):
    z,A,E = start
    trial = r["trace_A"]
    mid = trial[1]
    check(same(mid,A-E*(1/80)),"first P")
    b = force(mid)
    n,g = invariants(r,bar)
    result = {"initial_G":peak(g[0]),"H0":hamiltonian(start),"N0":float(n[0]),
              "component":[peak(z[...,a]) for a in range(2)],
              "gradient":[peak(plus(chi,a)-chi) for a in AX],
              "plaquette":[peak(p) for p in flux(mid).values()],"force":[peak(b[...,a]) for a in AX],
              "first_P":[peak((mid-A)[...,a]) for a in AX],
              "last_P":[peak((trial[-1]-trial[-2])[...,a]) for a in AX],
              "hopping_E":[peak((r["trace_E"][j]-r["trace_E"][j-1])[...,a]) for j,a in HOPS.items()],
              "matter": [peak((r["trace_z"][j]-r["trace_z"][j-1])[...,a]) for j in range(3,10) for a in (0,1)],
              "coarse_K":peak(b/80), "ideal_BS":peak(b/160)}
    return result

def witnesses(data,bar):
    c,r = data[6,"C"], data[6,"R12"]
    K = M[6]/2*r["b"]
    results = {}
    for f in FAULTS:
        d = data[6,f]
        gap = lambda k: d[k][1]-r[k][1]
        entry = dict(reference=distance(state(d,1),state(r,1)),endpoint=distance(state(d,1),state(c,1)),
                     gauss=peak(invariants(d,bar)[1][1]))
        if f=="BS":
            change = increments(d)-increments(c)
            for i,sgn in enumerate((-1,1)):
                entry[f"gap{i+1}"] = peak(increments(d)[i]-K,"E")
                entry[f"residual{i+1}"] = peak(change[i]-sgn*K/2,"E")
                entry[f"signed_change{i+1}"] = peak(change[i],"E")
        elif f=="B":
            entry.update(gap=peak(gap("E"),"E"),residual=peak((d["E"][1]-c["E"][1])+4*K,"E"))
        elif f in ("X","Y","Z"):
            a = "XYZ".index(f)
            entry.update(gap=peak(gap("E")[...,a],"E"),
                         residual=peak((d["E"][1]-c["E"][1])[...,a]-r["Q"][a],"E"))
        elif f=="P":
            entry["gap"]=peak(gap("A"),"A")
        else:
            entry["gap"]=peak(gap("z")[...,1],"z1")
        results[f]=entry
    return results

LIMITS = dict(first=3e-12,stages=3e-12,b1=3e-12,b2=3e-12,track=3e-11,reverse=3e-12,gauge=2e-11,gauss=2e-11,norm=1e-11)
HEALTH = dict(gauge0=2e-11,reference_gap=3e-13,R12_gauss=2e-11,R12_norm=1e-11,R16_gauss=2e-11,R16_norm=1e-11)
MINIMA = dict(component=1e-2,gradient=1e-3,plaquette=1e-3,force=1e-3,first_P=1e-6,last_P=1e-6,hopping_E=1e-6,matter=1e-6)
GAPS = dict(B=1e-6,X=1e-7,Y=1e-7,Z=1e-7,S2=1e-8,P=1e-7)
def challenge(data,chi,bar):
    tests = {}
    for m in M:
        c,r,t = (data[m,a] for a in ("C","R12","R16"))
        base,st = measure(c,r,t,chi,bar)
        if m==6:
            for name,key,pos,expect in [
                 ("step1","E",(1,0,0,0,0),["first","track","gauss"]),
                 ("step3","E",(3,0,0,0,0),["track","gauss"]),
                 ("step6","E",(6,0,0,0,0),["track","gauss"]),
                 ("R16","E",(3,0,0,0,0),["reference_gap"]),
                 ("return","return_A",(0,0,0,0),["reverse"]),
                 ("gauge","gauge_A",(1,0,0,0,0),["gauge"]),
                 ("norm","z",1,["norm"])]:
                u,v = deepcopy(c),deepcopy(t)
                arr = (v if name=="R16" else u)[key]
                x = arr[pos].copy()
                arr[pos] = x*1.001 if name=="norm" else x+1e-5
                delta = arr[pos]-x
                if name=="norm":
                    check(np.array_equal(arr[pos],x*1.001) and np.all(abs(delta)>0),"norm edit")
                else:
                    check(abs(delta-1e-5)<1e-15,"signed edit")
                got,_ = measure(u,r,v,chi,bar)
                if name in {"step3","step6"}:
                    check(got["first"]==base["first"],"first changed")
                ok = all(got[k]["max"] >= (LIMITS|HEALTH)[k] for k in expect)
                tests[name]=dict(ok=ok,edit=1.001 if name=="norm" else float(delta),
                                 after={k:got[k] for k in expect},first=got["first"]["max"])
        for j in range(1,12):
            u = deepcopy(c)
            b = {2:"b1",10:"b2"}.get(j)
            key = "trace_E" if b else "trace_z"
            pos = (j,0,0,0,0 if b else 1)
            u[key][pos] += 1e-5
            delta = u[key][pos]-c[key][pos]
            check(abs(delta-1e-5)<1e-15 and delta.imag==0 and np.count_nonzero(u[key]!=c[key])==1,"trace edit")
            got,edited = measure(u,r,t,chi,bar)
            check(all(p==q for i,(p,q) in enumerate(zip(st,edited),1) if i!=j),"other stage changed")
            check(all(got[k]==base[k] for k in got if k not in ("stages",b)),"non-target changed")
            ok = edited[j-1]["max"]>=3e-12 and got["stages"]["max"]>=3e-12 and (not b or got[b]["max"]>=3e-12)
            tests[f"trace_{m}_{j}"]=dict(ok=ok,edit=float(delta.real),stage=edited[j-1],maximum=got["stages"]["max"],
                                          b1=got["b1"]["max"],b2=got["b2"]["max"])
    check(len(tests)==40,"numerical reader count")
    return tests

def stress(data,chi,bar):
    # Independent sensitivity diagnostics only. These do not redefine a registered gate.
    results = {}
    for fault,targets in {"X":["03_X_current"],"Y":["04_Y_current"],"Z":["05_Z_current"],
                          "B":["02_B_impulse","10_B_impulse"],"BS":["02_B_impulse","10_B_impulse"],
                          "S2":["06_S_phase"],"P":["11_P_drift"]}.items():
        res = probe(data[6,fault],"C")
        signals = {k:v for k,v in res.items() if v["max"]>1e-12}
        check(set(signals)==set(targets),"wrong injection pattern "+fault)
        results[fault+"_as_clean"]=signals
    c,r,t = (data[6,a] for a in ("C","R12","R16"))
    for name,key,idx in [("uniform_Q","Q",(5,slice(None),0,0)),("force_sign","b",(0,0,0,0)),
                         ("wrong_S","trace_z",(6,0,0,0,0)),("wrong_direction","trace_E",(3,0,0,0,1)),
                         ("changed_phase","trace_z",(7,0,0,0,1))]:
        d = deepcopy(r)
        if name=="force_sign":
            d[key][idx]*=-1
        elif name=="changed_phase":
            d[key][idx]*=np.exp(1j*1e-5)
        else:
            d[key][idx]+=1e-5
        signals = {k:v for k,v in probe(d,"R12").items() if v["max"]>1e-12}
        check(signals,"missed physics perturbation "+name)
        results[name]=signals
    for n in (0,1):
        u = deepcopy(c)
        u["gauge_A"][n,0,0,0,0]+=1e-5
        got = measure(u,r,t,chi,bar)[0]
        check((got["gauge0"]["max"]>=2e-11)==(n==0) and got["gauge"]["max"]>=2e-11,"gauge split")
        results[f"gauge_n{n}"]={k:got[k] for k in ("gauge0","gauge")}
    return results

FLOOR = 1e-11
# Bits are independent. The leading set bit picks the verdict, OR retains the rest.
NAMES = ("PASS","INCONCLUSIVE","FAIL","INVALID")
def label(mask):
    return NAMES[mask.bit_length()]
def numeric(x):
    return type(x) in (int,float) and math.isfinite(x) and x>=0
def ratio(x,y):
    if not numeric(x) or not numeric(y):
        return 4,None
    if y<=FLOOR:
        return (2 if x>4.5*FLOOR else 1),None
    z = x/y
    if not math.isfinite(z):
        return 4,None
    return (0 if 3.5<=z<=4.5 else 2),z
def rates(errors):
    pairs = {}
    for k,i,j in [("energy6","e6","e12"),("energy12","e12","e24"),("state","d6","d12")]:
        mask,z = ratio(errors.get(i),errors.get(j))
        pairs[k] = dict(verdict=label(mask),ratio=z,mask=mask)
    return pairs

def bound_rules():
    rules = {}
    for m in M:
        rules.update({f"{m}.{k}":("<",lim,2) for k,lim in LIMITS.items()})
        rules.update({f"{m}.{k}":("<",lim,4) for k,lim in HEALTH.items()})
        rules.update({f"{m}.count.{a}":("=",m+1,4) for a in ("C","gauge","R12","R16")})
    rules.update({k:(">",lim,4) for k,lim in MINIMA.items()})
    rules.update({"initial_G":("<",2e-13,4),"N0":(">",0,4),"H0":(">",0,4)})
    rules.update({f"{f}.gap":(">",lim,4) for f,lim in GAPS.items()})
    rules.update({f"{f}.residual":("<",3e-11,4) for f in ("B","X","Y","Z")})
    for i in ("1","2"):
        rules["BS.gap"+i] = (">",1e-7,4)
        rules["BS.residual"+i] = ("<",3e-11,4)
    rules["BS.endpoint"] = rules["BS.reference"] = ("<",3e-12,4)
    rules["reader_edits"] = ("=",40,4)
    rules["file_challenges"] = ("=",4,4)
    return rules
RULES = bound_rules()
def decide(values,C,R):
    reasons = {1:[],2:[],4:[]}
    for key,(op,limit,bit) in RULES.items():
        x = values.get(key)
        if not numeric(x):
            reasons[4].append(key+" missing or malformed")
        elif key=="BS.reference" and numeric(values.get("6.first")) and values["6.first"]>=3e-12:
            continue
        elif not {"<":x<limit,">":x>limit,"=":x==limit and type(x)==int}[op]:
            reasons[bit].append(key)
    cp,rp = rates(C),rates(R)
    for k,x in cp.items():
        if x["mask"]:
            reasons[x["mask"]].append("C."+k)
        if rp[k]["mask"]==4:
            reasons[4].append("R12."+k+" unavailable")
    mask = sum(k for k,v in reasons.items() if v)
    return dict(mask=mask,verdict=label(mask),candidate_misses=reasons[2],invalid=reasons[4],
                unresolved=reasons[1],all_reasons=reasons[2]+reasons[4]+reasons[1],
                open_disagreement=bool(reasons[2] and reasons[4]),
                C=cp,R12=rp,sensitive=[k for k in cp if cp[k]["mask"]!=rp[k]["mask"]])

def rule_tests():
    valid = {k: (v if op=="=" else 0. if op=="<" else 1.) for k,(op,v,b) in RULES.items()}
    normal = dict(e6=16.,e12=4.,e24=1.,d6=4.,d12=1.)
    check(decide(valid,normal,normal)["verdict"]=="PASS","control row")
    out = {}
    for kind in ("equality_or_bad_count","missing","nan","infinity","negative","boolean"):
        count = 0
        for key,(op,v,bit) in RULES.items():
            copy = valid.copy()
            if kind=="missing":
                del copy[key]
            else:
                copy[key] = {"nan":math.nan,"infinity":math.inf,"negative":-1,"boolean":True,
                             "equality_or_bad_count": v if op!="=" else v-1}[kind]
            expected = bit if kind=="equality_or_bad_count" else 4
            check(decide(copy,normal,normal)["mask"]==expected,kind+" "+key)
            count+=1
        out[kind]=count
    for x,y,expected in [(3.5,1,0),(4.5,1,0),(math.nextafter(3.5,0),1,2),(math.nextafter(4.5,5),1,2),
                         (0,0,1),(4.5*FLOOR,0,1),(4.5*FLOOR,FLOOR,1),(math.nextafter(4.5*FLOOR,1),FLOOR,2),
                         (0,math.nextafter(FLOOR,1),2),(math.nextafter(FLOOR,1)*4,math.nextafter(FLOOR,1),0),
                         (1,0,2),(math.nan,0,4),(1,math.inf,4),(1,None,4),(-1,2,4),(True,1,4),(1e308,1e-10,4)]:
        bit,q = ratio(x,y)
        check(bit==expected and ((q is None)==(bit==4 or y<=FLOOR)),"ratio boundary")
        out["ratio"]=out.get("ratio",0)+1
    for fam,key in product(("C","R12"),normal):
        partial = normal.copy()
        del partial[key]
        check(decide(valid,partial if fam=="C" else normal,partial if fam!="C" else normal)["mask"]==4,"missing ratio input")
        out["missing_rate"]=out.get("missing_rate",0)+1
    # Compare every possible severity mask against an explicit priority list.
    for a,b in product(range(8),repeat=2):
        got=[]
        for m in (a,b):
            vals,e = valid.copy(),normal.copy()
            if m&1:
                e.update(d6=0.,d12=0.)
            if m&2:
                vals["24.first"] = 3e-12
            if m&4:
                vals["X.gap"] = 0.
            result = decide(vals,e,normal)
            check(result["mask"]==m,"reason loss")
            got.append(result["mask"])
        exp = next((name for bit,name in [(4,"INVALID"),(2,"FAIL"),(1,"INCONCLUSIVE")] if a&bit or b&bit),"PASS")
        check(label(got[0]|got[1])==exp,"pair priority")
    out["ordered_masks"]=64
    for name,edits,rate_edits,expect in [
        ("passing_clean_failing_BS",{"BS.reference":3e-12},{},4),
        ("already_failed_clean",{"6.first":3e-12,"BS.reference":9.},{},2),
        ("mixed",{"6.first":3e-12,"BS.gap2":0.,"B.residual":3e-11},{"d12":0.,"d6":0.},7),
        ("invalid_start",{"6.gauge0":2e-11,"6.gauge":2e-11},{},6),
        ("later_gauge",{"6.gauge":2e-11},{},2),
        ("short_invalid_plus_failed",{"12.count.R16":1,"24.track":3e-11},{},6),
        ("ratio_fail_and_floor",{},{"e6":24.,"d6":0.,"d12":0.},3)]:
        v = decide(valid|edits,normal|rate_edits,normal)
        check(v["mask"]==expect,name)
        if name=="mixed":
            check(v["all_reasons"]==["6.first","B.residual","BS.gap2","C.state"] and v["open_disagreement"],name)
        out[name]=1
    for mode in (0,1):
        ref = normal | ({"d6":9.} if mode else {"d6":0.,"d12":0.})
        v = decide(valid,normal,ref)
        check(v["mask"]==0 and v["sensitive"]==["state"],"reference context")
    out["reference_context"]=2
    return out

def derive(t,r,tag,pre,events):
    data,start,chi,bar,info,files,extra = load_case(t,r,tag,pre,events)
    edits = challenge(data,chi,bar)
    sensitive = stress(data,chi,bar)
    physics = {f"{arm}_m{m}":probe(d,arm) for (m,arm),d in data.items() if arm!="R16"}
    values = {"reader_edits":sum(v["ok"] for v in edits.values()),"file_challenges":len(files)}
    act = activity(start,chi,data[6,"R12"],bar)
    values.update({k:min(x["max"] for x in act[k]) for k in MINIMA})
    values.update(H0=act["H0"],N0=act["N0"],initial_G=act["initial_G"]["max"])
    mutants = witnesses(data,bar)
    for f,group in mutants.items():
        values.update({f+"."+k:v["max"] for k,v in group.items() if f+"."+k in RULES})
    levels,err,delta = {},{"C":{},"R12":{}},{}
    for m in M:
        c,u,v = (data[m,a] for a in ("C","R12","R16"))
        measurements,st = measure(c,u,v,chi,bar)
        values.update({f"{m}.{k}":measurements[k]["max"] for k in LIMITS|HEALTH})
        for a,x in [("C",c["z"]),("gauge",c["gauge_z"]),("R12",u["z"]),("R16",v["z"])]:
            values[f"{m}.count.{a}"]=len(x)
        energies = {}
        for arm in err:
            d = data[m,arm]
            h = hamiltonian(state(d,-1))
            h0 = hamiltonian(state(d,0))
            em = abs(h/h0-1)
            err[arm]["e"+str(m)]=em
            energies[arm]=dict(H0=h0,H=h,e=em)
            if m!=24:
                p = distance(state(d,-1),state(data[2*m,arm],-1))
                delta[f"{arm}_d{m}"]=p
                err[arm]["d"+str(m)]=p["max"]
        energies["C_minus_R12"]=energies["C"]["e"]-energies["R12"]["e"]
        levels[m]=dict(metrics=measurements,stages=st,energy=energies)
    check(RULES.keys()==values.keys(),"gate coverage")
    decision = decide(values,err["C"],err["R12"])
    return dict(integrity=info,activity=act,levels=levels,mutants=mutants,refinement=err,
                state_peaks=delta,values=values,decision=decision,reader=edits,file_tests=files,
                format_negatives=extra,local_residuals=physics,local_negatives=sensitive)

def main(root):
    t,r,pre,events,info = envelope(root)
    tests = rule_tests()
    cases = {tag:derive(t,r,tag,pre,events) for tag in GRID}
    combined = cases["C4"]["decision"]["mask"]|cases["C5"]["decision"]["mask"]
    return dict(provenance=info,rule_tests=tests,cases=cases,pair=label(combined),pair_mask=combined)

if __name__=="__main__":
    try:
        result = main(Path(sys.argv[1]))
        print(json.dumps(result,sort_keys=True,allow_nan=False,indent=2))
    except (ValueError, KeyError, OSError, zipfile.BadZipFile, FloatingPointError, IndexError) as exc:
        # A broken package cannot receive a positive independent receipt.
        print(json.dumps({"audit":"INCOMPLETE","incident":type(exc).__name__,
                          "reason":str(exc) if type(exc)==ValueError else "input or execution error"}))
        sys.exit(1)
