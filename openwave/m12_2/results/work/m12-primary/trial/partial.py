"""Invalid-evidence path only. Read intact authenticated members, never fill in a gap."""
import runpy
import zipfile
import math
import numpy as np
import locks as L
import integrity as I
import measure as M

F = ("z","A","E")
rules = runpy.run_path(str(L.HERE/"protocol/05_VERDICT.py"))


def reason(err):
    return str(err) if isinstance(err,ValueError) and len(str(err))<100 and "/" not in str(err) else type(err).__name__


def surviving(path,spec,issues):
    """Individually screen fields from an already authenticated archive."""
    valid={}
    with zipfile.ZipFile(path) as z, np.load(path,allow_pickle=False) as archive:
        members=z.namelist()
        if set(members)!={k+".npy" for k in spec}:
            issues.append([path.name,"key set"])
        for k,(dt,shape) in spec.items():
            try:
                L.check(members.count(k+".npy")==1,"missing or duplicate")
                L.check(0<z.getinfo(k+".npy").file_size<2000000,"file size")
                arr=archive[k]
                L.check(arr.dtype.kind=="U" if dt=="U" else arr.dtype==np.dtype("<"+dt),"type")
                L.check(arr.shape==shape and arr.flags.c_contiguous,"shape or storage")
                L.check(dt=="U" or np.isfinite(arr).all(),"nonfinite")
                valid[k]=arr
            except Exception as err:
                issues.append([path.name,k,reason(err)])
    return valid


def metrics(data,raw):
    """Every bound is attempted in isolation, using only identified arrays."""
    values, misses, unavailable = {}, [], []
    def test(name,fn,limit=None,lower=False,status="FAIL"):
        try:
            v=float(fn())
            L.check(math.isfinite(v),"nonfinite")
            values[name]=v
            if limit is not None and not (v>limit if lower else v<limit):
                misses.append([name,status])
        except Exception as err:
            unavailable.append([name,reason(err)])
    def peak(a):
        return float(np.max(np.abs(a)))
    def distance(a,b,i=-1,j=-1,x="",y=""):
        return max(peak(a[x+k][i]-b[y+k][j]) for k in F)
    def rate(k,x,y,primary):
        if x not in values or y not in values:
            unavailable.append([k,"incomplete pair"])
            return
        a,b=values[x],values[y]
        v=rules["rate"](a,b)
        values[k]=dict(x=a,y=b,decision=v)
        if primary and v!="PASS":
            misses.append([k,v])
    def gauge(a,n):
        g=M._gauge(M._read(a,n),raw)
        return max(peak(a["gauge_"+k][n]-v) for k,v in zip(F,g,strict=True))
    def gauss(a,n):
        return peak(M._gauss(a["E"][n],M._density(a["z"][n]),raw.rho_bar))
    def energy(a,n):
        st=M._read(a,n)
        return M._energy(st,M._density(st.z))[0]
    def norm(a,n):
        return math.fsum(M._density(a["z"][n]).flat)
    test("H0",lambda:M._energy(raw.start,M._density(raw.start.z))[0],0,True,"INVALID")
    test("N0",lambda:math.fsum(M._density(raw.start.z).flat),0,True,"INVALID")
    test("gauss0",lambda:peak(M._gauss(raw.start.E,M._density(raw.start.z),raw.rho_bar)),2e-13,status="INVALID")
    test("amplitude",lambda:np.abs(raw.start.z).max(axis=(0,1,2)).min(),1e-2,True,"INVALID")
    test("gauge_gradient",lambda:np.abs(raw.gradient).max(axis=(0,1,2)).min(),1e-3,True,"INVALID")
    for m,arms in data.items():
        C,R,T=[arms.get(k,{}) for k in ("C","R12","R16")]
        if m==6:
            test("force",lambda:np.abs(R["b"]).max(axis=(0,1,2)).min(),1e-3,True,"INVALID")
            test("flux",lambda:min(peak(v) for v in M._plaquettes(R["trace_A"][1]).values()),1e-3,True,"INVALID")
            for j in (1,11):
                test(f"p_shift.{j}",lambda:np.abs(R["trace_A"][j]-R["trace_A"][j-1]).max(axis=(0,1,2)).min(),1e-6,True,"INVALID")
            for j in range(3,10):
                test(f"matter_change.{j}",lambda:np.abs(R["trace_z"][j]-R["trace_z"][j-1]).max(axis=(0,1,2)).min(),1e-6,True,"INVALID")
                if j!=6:
                    test(f"axis_kick.{j}",lambda:peak(M._increment(R,j)[...,"XYZ".index(I.STAGES[j])]),1e-6,True,"INVALID")
        for arm,a in (("C",C),("R12",R),("R16",T)):
            prefix=f"{arm}.{m}."
            status="FAIL" if arm=="C" else "INVALID"
            test(prefix+"gauss",lambda:max(gauss(a,n) for n in range(m+1)),2e-11,status=status)
            test(prefix+"norm",lambda:max(abs(norm(a,n)/norm(a,0)-1) for n in range(m+1)),1e-11,status=status)
            test(prefix+"energy",lambda:abs(energy(a,m)/energy(a,0)-1))
        pre=f"C.{m}."
        test(f"R12-R16.{m}",lambda:max(distance(R,T,n,n) for n in range(m+1)),3e-13,status="INVALID")
        test(pre+"reverse",lambda:max(peak(C["return_"+k]-C[k][0]) for k in F),3e-12)
        test(pre+"gauge0",lambda:gauge(C,0),2e-11,status="INVALID")
        test(pre+"gauge",lambda:max(gauge(C,n) for n in range(m+1)),2e-11,
             status="INVALID" if values.get(pre+"gauge0",math.inf)>=2e-11 else "FAIL")
        test(pre+"first",lambda:distance(C,R,1,1),3e-12)
        test(pre+"track",lambda:max(distance(C,R,n,n) for n in range(m+1)),3e-11)
        test(pre+"stages",lambda:max(distance(C,R,n,n,"trace_","trace_") for n in range(1,12)),3e-12)
        for i,j in enumerate((2,10)):
            test(pre+f"b{i+1}",lambda:peak(M._increment(C,j)-M._kick(m,R)),3e-12)
        if m!=6:
            continue
        for arm in I.MUTANTS:
            a=arms.get(arm,{})
            if arm=="BS":
                test("BS.endpoint",lambda:distance(a,C,1,1),3e-12,status="INVALID")
                limit=3e-12 if values.get(pre+"first",math.inf)<3e-12 else None
                test("BS.reference",lambda:distance(a,R,1,1),limit,status="INVALID")
                for i,j in enumerate((2,10)):
                    test(f"BS.gap{i+1}",lambda:peak(M._increment(a,j)-M._kick(6,R)),1e-7,True,"INVALID")
                    test(f"BS.residual{i+1}",lambda:peak(M._increment(a,j)-M._increment(C,j)-
                            (-1,1)[i]*M._kick(6,R)/2),3e-11,status="INVALID")
            else:
                def gap():
                    k={"S2":"z","P":"A"}.get(arm,"E")
                    diff=a[k][1]-R[k][1]
                    if arm in ("X","Y","Z","S2"):
                        diff=diff[...,1 if arm=="S2" else "XYZ".index(arm)]
                    return peak(diff)
                test(arm+".gap",gap,rules["ARMS"][arm],True,"INVALID")
                if arm in ("B","X","Y","Z"):
                    def signed():
                        res=a["E"][1]-C["E"][1]
                        if arm=="B":
                            return peak(res+2*I.LEVELS[6]*R["b"])
                        d="XYZ".index(arm)
                        return peak(res[...,d]-R["Q"][d])
                    test(arm+".residual",signed,3e-11,status="INVALID")
    for arm in ("C","R12"):
        for m in (6,12):
            test(f"{arm}.{m}.state_diff",lambda:distance(data[m][arm],data[2*m][arm]))
            rate(f"{arm}.{m}.energy_pair",f"{arm}.{m}.energy",f"{arm}.{2*m}.energy",arm=="C")
        rate(arm+".state_pair",arm+".6.state_diff",arm+".12.state_diff",arm=="C")
    return dict(status="INVALID",available=values,additional_findings=misses,unassessable=unavailable)


def rescue(record,pin,anchor):
    """Only trust source and producer digests still connected to the supplied anchor."""
    L.check(L.sha(L.HERE.parent/"CODE.sha256")==pin,"untrusted code manifest")
    for line in (L.HERE.parent/"CODE.sha256").read_text().splitlines():
        h,key=line.split("  ",1)
        if key.endswith(".py"):
            L.check(L.sha(L.HERE/key)==h,"source code change")
    L.check(L.sha(record/"handoff.json")==anchor,"untrusted handoff, no authenticated arrays")
    h=L.read(record/"handoff.json")
    L.check(h["source_manifest_sha256"]==pin,"handoff from other sources")
    result={}
    for tag in L.SHAPES:
        issues=[]
        try:
            raw=start=None
            try:
                blob=(L.HERE/"inputs"/(tag+".csv")).read_bytes()
                start=I.clean_state(blob,tag)
                raw=M._decode(tag,blob)
            except Exception as err:
                issues.append(["input",reason(err)])
            data={m:{} for m in I.LEVELS}
            for kind in ("candidate","reference"):
                p=record/(kind+".json")
                try:
                    L.check(L.sha(p)==h["seals"][kind],"family manifest")
                    pins=L.read(p)["reports"][tag]["output_sha256"]
                except Exception as err:
                    issues.append([kind,reason(err)])
                    continue
                for m in I.LEVELS:
                    arms=["R12","R16"] if kind=="reference" else ["C",*(I.MUTANTS if m==6 else ())]
                    for arm in arms:
                        name=I.filename(arm,m)
                        try:
                            path=record/"raw"/kind/tag/name
                            L.check(L.sha(path)==pins[name],"file digest")
                            arr=surviving(path,I.schema(arm,m,L.SHAPES[tag]),issues)
                            L.check(arr["tag"].item()==tag and arr["h"].item()==I.LEVELS[m],"case or level")
                            L.check(arr["n"].tolist()==list(range(2 if arm in I.MUTANTS else m+1)),"schedule")
                            if arm in I.MUTANTS:
                                L.check(arr["fault"].item()==arm,"fault label")
                            if arm.startswith("R"):
                                L.check(arr["degree"].item()==int(arm[1:]),"degree")
                            if arm!="R16" and (arr.get("stages",np.array([])).tolist()!=I.STAGES or
                                                 arr.get("axes",np.array([])).tolist()!=I.AXES):
                                issues.append([name,"trace schedule"])
                                arr={k:v for k,v in arr.items() if not k.startswith("trace_")}
                            data[m][arm]=arr
                            if start is not None:
                                I.inspect(arr,tag,m,arm,start)
                        except Exception as err:
                            issues.append([name,reason(err)])
            result[tag]=dict(metrics(data,raw),unavailable=issues)
        except Exception as err:
            result[tag]=dict(status="INVALID",unavailable=issues,incident=reason(err))
    return dict(status="INVALID",cases=result)
