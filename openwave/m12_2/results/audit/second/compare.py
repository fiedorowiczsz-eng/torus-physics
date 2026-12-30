"""Post-derivation evidence review. Usage: python3 -IB audit/second/compare.py ROOT
This loads only our sibling reader. All trial files, including scripts, are data.
"""
import importlib.util, math, sys, json, hashlib, tarfile
from pathlib import Path
from collections import Counter
from datetime import datetime
import itertools

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("second_reader", HERE/"derive.py")
D = importlib.util.module_from_spec(spec)
spec.loader.exec_module(D)
np,check,read,sha,digest = D.np,D.check,D.read,D.sha,D.digest
def dt(s):
    return datetime.fromisoformat(s)
def logs(root,info):
    a,l,w = root/"admission",root/"logs",root/"work/m12-primary"
    pin = read(l/"independent-anchor.json")
    rows = (l/"access.jsonl").read_bytes().splitlines(True)[:14]
    log = list(map(json.loads,rows))
    check([x["event"] for x in log]==["01_registration","02_verified","03_source","04_inventory_start",
          "04_inventory_end","05_prepare_start","05_prepare_end","06_staged","07_collect_start","07_collect_end",
          "08_handoff_before_comparison","09_assess_start","09_assess_end","10_preserved"],"event sequence")
    for n,e in enumerate(log):
        check(e["seq"]==n and e["prior_log_sha256"]==sha(b"".join(rows[:n])),"log chain")
        if n:
            check(dt(log[n-1]["utc"])<=dt(e["utc"]),"log time")
    check(log[11]["prior_log_sha256"]==pin["access_log_sha256"] and
          dt(log[10]["utc"])<=dt(pin["utc"])<dt(log[11]["start"]),"anchor time")
    check(all(pin[k]==log[i][k] for i in (10,13) for k in ("handoff","seals","sealed_files")),"access seals")
    ac,gh,tag = (read(a/k) for k in ("acceptance.json","github.json","tag23.json"))
    check(gh["state"]=="merged" and gh["number"]==861 and ac["head"]==gh["head"]
          and gh["conversation"][-1]["reviewState"]=="APPROVED" and
          dt(gh["conversation"][-1]["createdAt"])<=dt(ac["merge_utc"])<dt(log[0]["utc"]),"admission")
    check(log[0]["first_P_seen"] and log[0]["preserved_cases"]==list(D.GRID) and log[0]["release"]
          and log[0]["disclosure_sha256"]==digest(a/"disclosure.md"),"disclosure record")
    check(log[0]["accepted"]==ac["merge"]==D.MERGE==log[7]["accepted"] and
          log[1]["pin"]==ac["primary_pin"]==D.CODE==log[7]["pin"] and
          ac["ref_checks"]["public_tag"].split()[0]==ac["solver"]==tag["commit"]==D.COMMIT==log[0]["solver"]
          and ac["solver_sha256"]==tag["solver_sha256"]==D.CORE,"revision references")
    check(ac["plan_sha256"]==log[1]["confirmed_identical_task"]==digest(a/"m12_2_task_details.md")
          =="d79e2d72858bf2ad94103c10e50ce73a8cb65bc7e6cde942e82221747bf98e1b","accepted page")
    for i,k in ((1,"environment"),(1,"acceptance"),(2,"source")):
        check(log[i][k+"_sha256"]==digest(a/(k+".json")),"admission digest")
    env = read(a/"environment.json")
    check(env["threads"]==info["environment"]["library_threads"] and env["rounds"]==1 and env["fegetround"]==0 and
          all(env[k]==info["environment"][k] for k in ["system","machine","numpy","python","byteorder"]),"environment")
    src = read(a/"source.json")
    check(digest(root/"input/solver.tar")==log[2]["git_archive_sha256"],"source tar")
    with tarfile.open(root/"input/solver.tar","r:") as tar:
        files = [x for x in tar.getmembers() if x.isfile()]
        check(len(files)==len(src)==log[2]["source_files"] and {x.name:sha(tar.extractfile(x).read()) for x in files}==src,"tar members")
    check(src==D.tree(root/"work/source"),"archived source")
    for ln in (a/"source-tree.txt").read_text().splitlines():
        obj,name = ln.split("\t")
        check(name in src,"source tree row")
        b = (root/"work/source"/name).read_bytes()
        check(hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==obj.split()[2],"source object")
    manifest = w/"analysis/analysis.json"
    assessment = read(manifest)
    all_files = D.tree(w/"analysis")
    check(all_files.pop("analysis.json")==log[13]["analysis_sha256"] and
          assessment["assets"]==all_files and len(all_files)==29 and
          assessment["source_manifest_sha256"]==D.CODE and assessment["handoff_sha256"]==D.HANDOFF and
          log[13]["verdict_sha256"]==all_files["verdict.json"],"analysis assets")
    history = {}
    for i in (3,5,8,11):
        name = log[i]["operation"]
        op = read(l/(name+".json"))
        check(digest(l/(name+".json"))==log[i+1]["receipt_sha256"] and
              op["command"]==log[i]["command"] and op["start"]==log[i]["start"] and
              op["exit_code"]==log[i+1]["exit_code"]==0 and op["seconds"]>0 and
              dt(op["start"])<dt(op["end"])<=dt(log[i+1]["utc"]),"operation "+name)
        for channel in ("stdout","stderr"):
            p = l/(name+"."+channel)
            check(p.name==op[channel] and digest(p)==op[channel+"_sha256"] and
                  (channel=="stdout")==bool(p.stat().st_size),"streams "+name)
        history[name]=op
    check(read(l/"04_inventory.stdout")["primary"]==(l/"05_prepare.stdout").read_text().strip()==D.CODE
          and history["07_collect"]["command"][3:]==["collect","record",D.CODE]
          and history["09_assess"]["command"][3:]==["assess","analysis",D.CODE,"record",D.HANDOFF],"driver args")
    receipt = {}
    for side,op,names in [("record","07_collect",["preflight_tests","decisions","decision_mutations","candidate_C4",
                                                  "candidate_C5","reference_C4","reference_C5"]),
                          ("analysis","09_assess",["reader","eigen_C4","eigen_C5"])]:
        jobdir = w/side/"jobs"
        text = (l/(op+".stdout")).read_text().splitlines()
        check(len(list(jobdir.iterdir()))==4*len(names),"job cardinality")
        boundary = dt(history[op]["start"])
        for name in names:
            start = read(jobdir/(name+".start.json"))
            end = read(jobdir/(name+".json"))
            check(all(end[k]==v for k,v in start.items()) and not end["interrupted"] and end["exit_code"]==0
                  and end["seconds"]>0 and boundary<=dt(end["start_utc"])<dt(end["end_utc"])<=dt(history[op]["end"])
                  and text.count("START "+name+" "+end["start_utc"])==1
                  and sum(x.startswith("END "+name+" ") and x.endswith(" 0") for x in text)==1,"job "+name)
            boundary = dt(end["end_utc"])
            for ch in ("stdout","stderr"):
                p = jobdir/(name+"."+ch)
                check(end[ch]==p.name and end[ch+"_bytes"]==p.stat().st_size and bool(p.stat().st_size)==(ch=="stdout"),"job streams")
            check(end["command"][:4]==["python","-I","-B","-u"],"isolated job")
            receipt[name]=end
    for role,script in [("candidate","candidate"),("reference","taylor")]:
        for case in D.GRID:
            check(receipt[role+"_"+case]["command"][4:]==[f"trial/{script}.py","trial/inputs",case,
                  f"record/raw/{role}/{case}"],"producer command")
        check(dt(receipt[role+"_C5"]["end_utc"])<=dt(read(w/"record"/(role+".json"))["created_utc"])
              <=dt(receipt["reference_C4"]["start_utc"] if role=="candidate" else log[10]["utc"]),"producer seal time")
    check(receipt["reader"]["command"][4:]==["trial/grade.py","record","analysis",D.CODE,D.HANDOFF],"reader command")
    for k,target in [("decisions","Total: 699"),("decision_mutations","detected: 34 / 34"),("preflight_tests","Prepin checks OK")]:
        check(target in (w/"record/jobs"/(k+".stdout")).read_text(),"static log")
    return dict(operations=history,jobs=receipt,anchor_utc=pin["utc"],access_events=len(log),
                access_prefix_sha256=sha(b"".join(rows)),access_anchored_prefix_sha256=pin["access_log_sha256"],
                source_files=len(src),plan_sha256=ac["plan_sha256"],merge_utc=ac["merge_utc"],
                sealed_analysis_files=len(all_files),analysis_sha256=digest(manifest),verdict_sha256=all_files["verdict.json"],
                logged_synthetic_tests=699,logged_rule_mutations=34)

def scalar(x):
    return complex(x["real"],x["imag"]) if isinstance(x,dict) else x
def components(x):
    z,A,E = x
    return {"z0":z[...,0],"z1":z[...,1],**links(A,"A"),**links(E,"E")}
def links(x,prefix="E"):
    return {prefix+k:x[...,i] for i,k in enumerate("XYZ")}
def point(record,x,name):
    idx = tuple(record["xyz"])
    check(record["component"]==name and x[idx]==scalar(record["signed"]) and
          record["value"]==np.abs(x).max()==np.abs(x[idx]),"signed peak "+name)
def block(arch,x,y=None):
    check(set(arch["components"])==set(x),"component labels")
    for k,item in arch["components"].items():
        left = x[k]
        arr = left if y is None else left-y[k]
        point(item,arr,k)
        if "left" in item:
            idx = tuple(item["xyz"])
            check(item["left"] is not None and scalar(item["left"])==left[idx] and
                  scalar(item["right"])==y[k][idx],"peak operands")
    check(arch["peak"] in arch["components"].values() and arch["peak"]["value"]==
          max(z["value"] for z in arch["components"].values()),"overall peak")
    return len(x)
def aligned(z,A,E,bar):
    # Compare grouping effects without changing the original results.
    squares = np.stack((z.real**2,z.imag**2),axis=-1).reshape(-1,4)
    rho = np.array([math.fsum(row) for row in squares]).reshape(z.shape[:3])
    G = sum(E[...,a]-np.roll(E[...,a],1,a) for a in range(3))-.5*(rho-bar)
    terms = {"onsite":.25*rho**2}
    for (i,j),v in D.flux(A).items():
        terms["magnetic_"+"XYZ"[i]+"XYZ"[j]]=.5*v**2
    for i,axis in enumerate("XYZ"):
        terms["electric_"+axis]=.5*E[...,i]**2
        diff = D.plus(z,i)-np.exp(.5j*A[...,i,None])*z
        for c in range(2):
            terms[f"hopping_{axis}_z{c}"]=.5*np.stack((diff[...,c].real**2,diff[...,c].imag**2))
    H = math.fsum(t for v in terms.values() for t in v.flat)
    N = math.fsum(rho.flat)
    terms = {k:math.fsum(v.flat) for k,v in terms.items()}
    parts = {f"z{i}":math.fsum(squares[:,2*i:2*i+2].flat) for i in (0,1)}
    return H,N,terms,parts,G

def trace(report,x,r):
    n = 0
    check(len(report["stages"])==12,"stage count")
    for j,row in enumerate(report["stages"]):
        check(row["stage"]==D.STAGE[j] and row["index"]==j,"stage order")
        n+=block(row["gap"],components(D.state(x,j,"trace_")),components(D.state(r,j,"trace_")))
    for i,val in enumerate(D.increments(x)):
        imp = report["impulses"]["b"+str(i+1)]
        n+=block(imp["increment"],links(val))
        n+=block(imp["gap"],links(val),links(float(r["h"])*.5*r["b"]))
    check(report["maximum"]["value"]==max(row["gap"]["peak"]["value"] for row in report["stages"][1:]),"stage maximum")
    return n

def details(tag,raw,archive,data,chi,bar):
    a=archive
    check(a["tag"]==tag and a["grid"]==list(D.GRID[tag]) and a["pin"]==D.HASH[tag] and a["starts_match"] and
          all(all(v.values()) for level in a["starts"].values() for v in level.values()),"start receipts")
    count = Counter()
    ref = a["refinement"]
    drift = {}
    health = {}
    for m,h in D.M.items():
        key = str(m)
        c,r,t = (data[m,k] for k in ("C","R12","R16"))
        base = raw["levels"][key]
        level = a["levels"][key]
        ordinary = level["ordinary"]
        check(level["m"]==m and level["h"]==h and len(ordinary["snapshots"])==m+1,"schedule")
        count["trace"]+=trace(level["trace"],c,r)
        count["return"]+=block(ordinary["return"],components(D.state(c,Ellipsis,"return_")),components(D.state(c,0)))
        compare = D.gauge(c,chi)
        states = {"C":D.state(c),"R12":D.state(r),"R16":D.state(t),"gauge":D.state(c,prefix="gauge_")}
        initial = {}
        norm,gauss = {},{}
        for n,s in enumerate(ordinary["snapshots"]):
            check(s["n"]==n,"snapshot index")
            at = {k:tuple(j[n] for j in v) for k,v in states.items()}
            for name,p,q in [("candidate_gap",at["C"],at["R12"]),("degree_gap",at["R12"],at["R16"]),
                             ("gauge_gap",at["gauge"],tuple(j[n] for j in compare))]:
                count["snapshot_gap"]+=block(s[name],components(p),components(q))
            for arm,x in at.items():
                measured = s["states"][arm]
                H,N,parts,Ns,G = aligned(*x,bar)
                if n==0:
                    initial[arm]=(H,N)
                nh = N/initial[arm][1]-1
                eh = H/initial[arm][0]-1
                check(measured["H"]==H and measured["N"]==N and measured["H_terms"]==parts and
                      measured["N_components"]==Ns and measured["norm_error"]["signed"]==nh and
                      measured["energy_error"]["signed"]==eh and measured["energy_error"]["value"]==abs(eh)
                      and measured["norm_error"]["value"]==abs(nh),"health arithmetic")
                point(measured["gauss"],G,"G")
                norm[arm]=max(norm.get(arm,0),abs(nh))
                gauss[arm]=max(gauss.get(arm,0),float(np.abs(G).max()))
                count["state_functionals"]+=1
        for arm in states:
            branch = ordinary["health"][arm]
            check(branch["gauss"]["value"]==gauss[arm] and branch["norm"]["value"]==norm[arm],"health maxima")
            if arm.startswith("R"):
                for k,v in (("norm",norm[arm]),("gauss",gauss[arm])):
                    name = f"{m}.{arm}_{k}"
                    health[name]=v
                    if v!=raw["values"][name]:
                        drift[name]=[raw["values"][name],v]
        for k,item in level["readouts"].items():
            target = base["metrics"][k]["max"] if k!="energy" else base["energy"]["C"]["e"]
            check(item["value"]==target,"level readout "+k)
        for j,gap in enumerate(base["stages"],1):
            check(gap["max"]==level["trace"]["stages"][j]["gap"]["peak"]["value"],"stage gap")
        act = level["reference_activity"]
        mid = r["trace_A"][1]
        stored = r["b"]
        direct = D.force(mid)
        faces = {"F"+"XYZ"[i]+"XYZ"[j]:v for (i,j),v in D.flux(mid).items()}
        for name,val in [("flux",faces),("force",links(stored,"b")),("force_direct",links(direct,"b")),("K",links(h/2*stored))]:
            count["reference_activity"]+=block(act[name],val)
        count["reference_activity"]+=block(act["direct_minus_stored"],links(direct,"b"),links(stored,"b"))
        check(len(act["changes"])==11,"changed stages")
        for j,row in enumerate(act["changes"],1):
            check(row["index"]==j and row["stage"]==D.STAGE[j],"activity stage")
            count["reference_activity"]+=block(row["exit_minus_entry"],components(D.state(r,j,"trace_")),components(D.state(r,j-1,"trace_")))
        end = ref["endpoints"][key]
        count["endpoint"]+=block(end["candidate_gap"],components(D.state(c,-1)),components(D.state(r,-1)))
        de = base["energy"]["C_minus_R12"]
        check(end["e_C_minus_e_R12"]==de and end["absolute_difference"]==abs(de),"endpoint energy difference")
        for arm in ("C","R12"):
            rec = ref[arm]["energy"][key]
            src = base["energy"][arm]
            check(rec["initial"]==src["H0"] and rec["current"]==src["H"] and rec["value"]==src["e"],"endpoint energy")
            if m!=24:
                count["state_refinement"]+=block(ref[arm]["state_diff"][key],components(D.state(data[m,arm],-1)),
                                                 components(D.state(data[2*m,arm],-1)))
        check(end["signed_drift_difference"]==ref["C"]["energy"][key]["signed"]-ref["R12"]["energy"][key]["signed"],"energy drift")
    for k,idx in [("energy_6_12",("energy6","e6","e12")),("energy_12_24",("energy12","e12","e24")),("state_6_12",("state","d6","d12"))]:
        name,x,y=idx
        for arm in ("C","R12"):
            dec = raw["decision"][arm][name]
            report = ref[arm]["pairs"][k]
            check(report==dict(decision=dec["verdict"],floor=D.FLOOR,ratio=dec["ratio"],x=raw["refinement"][arm][x],
                               y=raw["refinement"][arm][y]),"refinement pair")
        check(ref["decision_changed"][k]==(name in raw["decision"]["sensitive"]),"sensitivity")
    check(ref["sensitive_to_implementation"]==bool(raw["decision"]["sensitive"]),"sensitivity flag")
    c,r = data[6,"C"],data[6,"R12"]
    clean_g = aligned(*D.state(c,1),bar)[-1]
    K = D.M[6]*.5*r["b"]
    for f in D.FAULTS:
        d,y = data[6,f],a["faults"][f]
        count["mutant_trace"]+=trace(y["trace"],d,r)
        for name,other in (("against_reference",r),("against_clean",c)):
            count["mutant_endpoint"]+=block(y[name],components(D.state(d,1)),components(D.state(other,1)))
        G = aligned(*D.state(d,1),bar)[-1]
        point(y["gauss"],G,"G")
        point(y["clean_gauss"],clean_g,"G")
        point(y["gauss_change"],G-clean_g,"G")
        if f!="BS":
            check(y["violates_first_limit"] and y["specified_gap"]["value"]==raw["mutants"][f]["gap"]["max"],"fault response")
        else:
            check(y["ordinary_insensitivity"] and y["stage_test_rejects"] and y["clean_endpoint_passes"],"BS response")
        tests = []
        if f=="BS":
            for i,sgn in enumerate((-1,1)):
                tests.append((y[f"b{i+1}"],links((D.increments(d)-D.increments(c))[i]),links(sgn*.5*K)))
        elif f=="B":
            tests.append((y["signed_test"],links(d["E"][1]-c["E"][1]),links(-4*K)))
        elif f in "XYZ":
            ax = "XYZ".index(f)
            tests.append((y["signed_test"],{"E"+f:(d["E"][1]-c["E"][1])[...,ax]},{"E"+f:r["Q"][ax]}))
        for test,obs,pred in tests:
            count["fault_signed"]+=block(test["observed_change"],obs)
            count["fault_signed"]+=block(test["predicted_change"],pred)
            count["fault_signed"]+=block(test["residual"],obs,pred)
    return dict(counts=dict(count),reference_health=health,observed_grouping_differences=drift)

def summary(raw,data,diag,summary,detail):
    v=raw["values"]
    keys = dict(H0="H0",N0="N0",amplitude="component",axis_kick="hopping_E",flux="plaquette",force="force",
                gauge_gradient="gradient",gauss0="initial_G",matter_change="matter")
    eligibility = {k:v[idx] for k,idx in keys.items()}
    eligibility["p_shift"]=min(v["first_P"],v["last_P"])
    for k in ("gap","norm","gauss"):
        eligibility["reference_"+k]=max(x for name,x in v.items() if name.endswith(".reference_gap" if k=="gap" else "_"+k))
    regular = {"eligibility":eligibility,"levels":{},"faults":{},"state_diff":{}}
    for m in D.M:
        lev = {k:v[f"{m}.{k}"] for k in (*D.LIMITS,"gauge0")}
        lev["energy"]=raw["refinement"]["C"][f"e{m}"]
        lev["snapshots"]={k:v[f"{m}.count.{k}"] for k in ("C","R12","R16","gauge")}
        regular["levels"][str(m)]=lev
        if m!=24:
            regular["state_diff"][str(m)]=raw["refinement"]["C"][f"d{m}"]
    for f in D.FAULTS:
        lab = {"gap1":"b1_gap","gap2":"b2_gap","residual1":"b1_residual","residual2":"b2_residual"}
        regular["faults"][f]={lab.get(name,name):v[f+"."+name] for name in raw["mutants"][f] if f+"."+name in v}
    def flatten(obj,key=""):
        if isinstance(obj,dict):
            return {k:v for name,val in obj.items() for k,v in flatten(val,key+"."+name).items()}
        return {key[1:]:obj}
    x=flatten(regular)
    y=flatten({k:summary[k] for k in regular})
    check(x.keys()==y.keys(),"summary metrics")
    diff = {k:dict(derived=x[k],archive=y[k],absolute=abs(x[k]-y[k]),
                   relative_to_archive=abs(x[k]-y[k])/abs(y[k]) if y[k]!=0 else None)
            for k in x if x[k]!=y[k]}
    force = data[6,"R12"]["b"]
    eligibility["force"]=min(float(np.abs(force[...,i]).max()) for i in range(3))
    for k in ("norm","gauss"):
        eligibility["reference_"+k]=max(v for name,v in detail["reference_health"].items() if name.endswith("_"+k))
    check(regular=={k:summary[k] for k in regular},"unresolved summary discrepancy")
    receipt_keys = set(("source_and_inputs schedule_and_arrays precision fault_injection_traces deleted_reference edited_input "
                        "swapped_case missing_level early_link late_link return_link gauge_link matter_scale interior_link "
                        "reference_16 b1_trace_edit b2_trace_edit other_stage_edits trace_coverage trace_identity "
                        "refinement_comparison scalar_challenges").split())
    check(set(summary)==set(regular)|{"pin","receipts"} and summary["pin"]==raw["integrity"]["sha256"] and
          set(summary["receipts"])==receipt_keys and
          all(x is True for x in summary["receipts"].values()),"summary receipts")
    acts = raw["activity"]
    for k,ref in diag["eligibility"]["applicable_peaks"].items():
        if k=="p_shift":
            want = acts["first_P"]+acts["last_P"]
        elif k=="force":
            want = [D.peak(force[...,a]) for a in range(3)]
        else:
            want = acts[keys[k]]
        check([p["max"] for p in want]==[p["value"] for p in ref],"all coverage peaks "+k)
    return dict(numeric_count=len(x),identical_unaligned=len(x)-len(diff),differences=diff,
                identical_aligned=len(y),receipts=len(summary["receipts"]))

def reader(tag,raw,data,diag,base,bar):
    tests = read(base/f"{tag}_numeric_tests.json")
    events = [json.loads(row,object_pairs_hook=D.unique) for row in (base/f"{tag}_edits.jsonl").read_bytes().splitlines()]
    check(tests["tag"]==tag and tests["pin"]==D.HASH[tag] and events==tests["edits"] and len(events)==40,"edit records")
    check(Counter(x["receipt"] for x in events)==tests["expected_counts"],"edit counts")
    origins = [("early_link","step1","E",1),("interior_link","step3","E",3),("late_link","step6","E",6),
               ("reference_16","R16","E",3),("return_link","return","return_A",0),
               ("gauge_link","gauge","gauge_A",1),("matter_scale","norm","z",1)]
    limits = D.LIMITS|D.HEALTH
    controls,metrics=0,0
    drift={}
    for i,rec in enumerate(events):
        if i<7:
            receipt,name,field,n=origins[i]
            m,j,b = 6,None,None
            which = [1] if name=="norm" else ([] if name=="return" else [n])+[0,0,0,0]
        else:
            idx,stage = divmod(i-7,11)
            m,j,n = list(D.M)[idx],stage+1,1
            b = {2:"b1",10:"b2"}.get(j)
            which = [j,0,0,0,0 if b else 1]
            receipt = b+"_trace_edit" if b else "other_stage_edits"
            name,field = f"trace_{m}_{j}","trace_E" if b else "trace_z"
            check(rec["stage_index"]==j and rec["stage"]==D.STAGE[j],"edited stage")
        arm = "R16" if name=="R16" else "C"
        check([rec[k] for k in ("receipt","m","n","arm","field","index")]==[receipt,m,n,arm,field,which],"edit identity")
        orig = data[m,arm][field][tuple(which)]
        if name=="norm":
            for k,req in [("before",orig),("after",orig*1.001),("signed_change",orig*1.001-orig)]:
                check(np.array_equal(rec[k]["real"],req.real) and np.array_equal(rec[k]["imag"],req.imag),"norm payload")
            check(rec["factor"]==1.001,"norm scale")
        else:
            check(rec["add"]==1e-5 and rec["xyz"]==[0,0,0] and scalar(rec["before"])==orig and
                  scalar(rec["after"])==scalar(rec["expected_after"])==orig+1e-5 and
                  scalar(rec["signed_change"])==(orig+1e-5)-orig,"edit payload")
        check(rec["demonstrated"] and rec["signed_change_verified"] and rec["other_arrays_checked"]==236 and
              rec["other_arrays_unchanged"] and rec["status"]=="DEMONSTRATED" and not rec["unexpected_changes"],"edit isolation")
        independent = raw["reader"][name]
        check(independent["ok"],"independent edit")
        lvl = raw["levels"][str(m)]
        default = {k:s["max"] for k,s in lvl["metrics"].items()}
        if j:
            wanted = {"stages":independent["maximum"],"stage_at_edit":independent["stage"]["max"]}
            if b:
                wanted[b]=independent[b]
            expected_controls = {"other_stages","refinement","ordinary","b1","b2"}-{b}
        else:
            wanted = {k:val["max"] for k,val in independent["after"].items()}
            expected_controls = {"step3":{"first"},"step6":{"first"},"R16":{"R12"},"gauge":{"gauge0"}}.get(name,set())
            if "gauss" in wanted:
                z,A,E = D.state(data[m,"C"],n)
                copy=E.copy()
                copy[0,0,0,0]+=1e-5
                peak=float(np.abs(aligned(z,A,copy,bar)[-1]).max())
                if peak!=wanted["gauss"]:
                    drift[name]=[wanted["gauss"],peak]
                wanted["gauss"]=peak
            for k in ("track","gauss","gauge","norm"):
                if k in wanted:
                    wanted[k+"_at_edit"]=wanted[k]
            if name=="R16":
                wanted.update(degree_gap_at_edit=wanted["reference_gap"],level_reference_gap=wanted["reference_gap"])
        check(set(rec["metrics"])==set(wanted) and set(rec["controls"])==expected_controls,"edit coverage "+name)
        for k,target in wanted.items():
            val = rec["metrics"][k]
            basekey = {"stage_at_edit":"stages","degree_gap_at_edit":"reference_gap",
                       "level_reference_gap":"reference_gap"}.get(k,k.removesuffix("_at_edit"))
            before = default[basekey]
            if j and k=="stage_at_edit":
                before=lvl["stages"][j-1]["max"]
            elif k.endswith("_at_edit"):
                sn=diag["levels"][str(m)]["ordinary"]["snapshots"][n]
                if basekey in ("gauss","norm"):
                    before=sn["states"]["C"]["gauss" if basekey=="gauss" else "norm_error"]["value"]
                else:
                    before=sn[{"track":"candidate_gap","gauge":"gauge_gap","reference_gap":"degree_gap"}[basekey]]["peak"]["value"]
            check(before==val["before"]["value"] and val["after"]["value"]==target and
                  before<val["limit"]==limits[basekey]<=target and val["metric_change"]==target-before and
                  val["crossed"] and val["edited_rejected"] and not val["already_rejected"] and
                  not val["masked_failure"],"edit crossing "+tag+" "+name+" "+k)
            metrics+=1
        for k,item in rec["controls"].items():
            check(item["unchanged"] and item.get("before")==item.get("after"),"edit control")
            if k in default:
                check((item["before"]["value"] if k=="gauge0" else item["before"])==default[k],"control value")
            if k=="other_stages":
                check(item["before"]=={str(n):p["max"] for n,p in enumerate([{"max":0}]+lvl["stages"]) if n!=j},"off-target stages")
            if k=="refinement":
                check(item["before"]=={a:diag["refinement"][a]["pairs"] for a in ("C","R12")},"refinement control")
            if k=="ordinary":
                ref=diag["levels"][str(m)]["ordinary"]["maxima"]
                check(item["before"]=={key:p["value"] for key,p in ref.items()}|{"energy":lvl["energy"]["C"]["e"]},"ordinary controls")
            controls+=1
    store = read(base/f"{tag}_storage_tests.json")
    check(set(store)=={"files","structure"} and len(store["files"])==6 and len(store["structure"])==14 and
          all(x["expected"]==x["observed"] and x["detected"] for y in store.values() for x in y.values()),"storage rejections")
    return dict(edits=len(events),gauss_grouping_differences=drift,threshold_crossings=metrics,unchanged_controls=controls,receipt_counts=tests["expected_counts"],
                recorded_file_negatives=6,recorded_structure_negatives=14)

def witnesses(tag,data,arch,bar):
    def verify(p,x):
        top=D.peak(x)
        check(p=={"abs":top["max"],"index":top["index"],"signed":top["signed"]},"supplemental signed peak")
    for f in ("C","R12","R16",*D.FAULTS):
        verify(arch["coarse_step_gauss"][f],D.invariants(data[6,f],bar)[1][1])
    worst = {}
    ratios = {}
    lines=0
    for m,h in D.M.items():
        c,r = data[m,"C"],data[m,"R12"]
        evidence=arch[str(m)]
        check(len(evidence["circulation"])==6,"circulation observations")
        for idx,(j,a) in enumerate(D.HOPS.items()):
            row=evidence["circulation"][idx]
            x,y=r["trace_z"][j-1:j+1]
            Q=r["Q"][idx]
            U=np.exp(-.5j*r["trace_A"][j-1,...,a,None])
            def current(z):
                return (z.conj()*U*D.plus(z,a)).imag.sum(-1)
            def line(arr):
                return np.apply_along_axis(math.fsum,a,arr)
            lines+=Q.size//Q.shape[a]
            check([row[k] for k in ("stage","axis","lines")]==[j,a,Q.size//Q.shape[a]],"line metadata")
            err = -2*np.diff(c["trace_E"][j-1:j+1,...,a],axis=0)[0]-Q
            residuals=dict(candidate_Q_from_E_minus_reference=err,reference_Q_peak=Q,
                candidate_minus_reference_circulation=line(err),
                continuity_residual=D.density(y)-D.density(x)+Q-np.roll(Q,1,a),
                reference_line_integral_minus_initial=line(Q)-(h/2)*line(current(x)),
                reference_end_minus_start_line_current=line(current(y))-line(current(x)))
            for key,arr in residuals.items():
                verify(row[key],arr)
                if key not in worst or row[key]["abs"]>worst[key]["abs"]:
                    worst[key]=dict(m=m,stage=j,**row[key])
        for arm in (("C","R12","B","BS") if m==6 else ("C","R12")):
            d=data[m,arm]
            A=d["trace_A"][1]
            loops=[A[...,a]+D.plus(A[...,b],a)-D.plus(A[...,a],b)-A[...,b] for a,b in itertools.combinations(range(3),2)]
            total=(h/2)*math.fsum(t for face in loops for t in (face*face).flat)
            observed=[math.fsum((A*inc).flat) for inc in D.increments(d)]
            norm=[x/total for x in observed]
            check(evidence["magnetic"][arm]==dict(tau_sum_F_squared=total,dot_A_delta_E=observed,normalized=norm,
                  residual=[x-total for x in observed]),"signed magnetic contraction")
            ratios[f"{arm}_m{m}"]=norm
    return dict(lines=lines,peaks=worst,normalized_magnetic=ratios,coarse_gauss=arch["coarse_step_gauss"])

def inventory(tag,data,base):
    # Check the numeric provenance of the archived eigen report, never run it.
    raw=base.parent/"record/raw"
    recorded=read(base/f"{tag}_integrity.json")
    ext=read(base/f"eigen_{tag}.json")
    check(ext["tag"]==tag and ext["input"]["sha256"]==D.HASH[tag] and not ext["issues"] and
          not ext["observation_index"]["missed_bounds"] and not ext["observation_index"]["unavailable"] and
          len(recorded)==len(ext["files"])==len(data)==16,"auxiliary archive")
    total=Counter()
    maxima={}
    file_counts={}
    for (m,f),d in data.items():
        file=f"M_{f}.npz" if f in D.FAULTS else f"{f}_m{m}.npz"
        role="reference" if f.startswith("R") else "candidate"
        ident=role+"/"+tag+"/"+file
        path=raw/ident
        obs,aux=recorded[file],ext["files"][ident]
        cardinality=sum(x.size for x in d.values())
        text=sum(x.size for x in d.values() if x.dtype.kind=="U")
        file_counts[ident]=dict(arrays=len(d),elements=cardinality,numeric=cardinality-text,text=text,sha256=digest(path))
        count=aux["counts"]
        check(obs["sha256"]==aux["sha256"]==digest(path) and aux["bytes"]==path.stat().st_size and
              len(d)==obs["arrays"]==count["arrays_read"]==count["arrays_expected"]==count["arrays_compared"] and
              obs["snapshots"]==len(d["n"]) and cardinality==obs["scalars"]==count["elements_expected"]==count["elements_compared"]
              and text==count["text_elements"] and cardinality-text==count["numeric_elements"],"file cardinality")
        total.update(files_compared_in_full=1,arrays_compared=len(d),elements_compared=cardinality,
                     text_elements=text,numeric_elements=cardinality-text)
        if role=="candidate":
            checks=read(path.parent/"execution.json")[file]
            check(obs["trace_equal"] and obs["changed_lines_and_axes"]==checks["observed_lines_and_axes"],"event receipt")
        if f in D.FAULTS:
            clean=data[6,"C"]
            for j in range(12):
                changed={}
                for k in D.FIELDS:
                    mask=d["trace_"+k][j]!=clean["trace_"+k][j]
                    ids=np.flatnonzero(mask.any(axis=(0,1,2))).tolist()
                    if ids:
                        changed[k]=ids
                if changed:
                    break
            check(j==obs["first_changed_stage"] and changed==obs["components_at_first_change"],"first changed components")
        check(not aux["missing_comparisons"] and not aux["issues"] and aux["status"]=="compared" and
              all(aux["exact_checks"].values()) and set(aux["fields"])==set(d),"auxiliary coverage")
        high={}
        for k,x in d.items():
            field=aux["fields"][k]
            check(field["shape"]==list(x.shape) and field["dtype"]==x.dtype.str and field["elements"]==x.size,"auxiliary schema")
            if x.dtype.kind=="U":
                check(field["text_mismatches"]==0,"text mismatch")
                continue
            for key in ("absolute","relative"):
                record=field["max_"+key]
                val=x[tuple(record["index"])]
                other=scalar(record["fresh"])
                check(k==record["field"] and val==scalar(record["saved"]),"auxiliary peak identity")
                delta=float(np.abs(val-other))
                expected=delta if key=="absolute" else delta/float(np.abs(other)) if other!=0 else 0 if delta==0 else math.inf
                check(math.isclose(record["value"],expected,rel_tol=1e-15,abs_tol=0),"auxiliary peak arithmetic")
                if "by_first_index" in field:
                    slices=field["by_first_index"]
                    check([k["i"] for k in slices]==list(range(len(x))) and max(k[key] for k in slices)==record["value"],"slice maxima")
                high[key]=max(high.get(key,0),record["value"])
        for k,v in high.items():
            peak=aux["max_"+k]
            check(peak["value"]==v and peak==aux["fields"][peak["field"]]["max_"+k],"file peak")
        maxima[ident]={k:aux["max_"+k] for k in high}
    evidence=ext["summary"]
    check(evidence["all_counts_match"] and evidence["issue_count"]==0 and dict(total)==evidence["expected_counts"]
          and all(evidence[k]==v for k,v in total.items()),"auxiliary totals")
    for k in ("absolute","relative"):
        peak=evidence["max_"+k]
        check(peak["value"]==max(f[k]["value"] for f in maxima.values()) and peak==dict(file=peak["file"],**maxima[peak["file"]][k]),"case peak")
    degree_equal={str(m):{k:D.same(data[m,"R12"][k],data[m,"R16"][k]) for k in D.FIELDS} for m in D.M}
    return dict(actual_counts=dict(total),reported_maxima=maxima,files=file_counts,reference_histories_equal=degree_equal,
                scope="Checked retained values, location, arithmetic and report rollups. Fresh trajectory values are quoted, not independently regenerated.")

def review_case(values,C,R,incidents=()):
    # A second truth table treats gauge as a downstream test of a valid start.
    # A malformed or internally impossible summary still retains every other miss.
    missing=list(incidents)
    failed=[]
    unknown=[]
    if set(values)!=set(D.RULES):
        missing.append("schema")
    for k,(op,bound,bit) in D.RULES.items():
        x=values.get(k)
        if not D.numeric(x):
            missing.append(k)
            continue
        if k.endswith(".gauge"):
            g0=values.get(k+"0")
            if not D.numeric(g0) or g0>=2e-11:
                continue
        if k=="BS.reference" and D.numeric(values.get("6.first")) and values["6.first"]>=3e-12:
            continue
        bad = x>=bound if op=="<" else x<=bound if op==">" else type(x)!=int or x!=bound
        if bad:
            (failed if bit==2 else missing).append(k)
    for m in D.M:
        for lo,hi in [("gauge0","gauge"),("first","track"),("first","stages")]:
            x,y=values.get(f"{m}.{lo}"),values.get(f"{m}.{hi}")
            if D.numeric(x) and D.numeric(y) and x>y:
                missing.append(f"{m}.impossible {hi}")
    for arm,tab in (("C",C),("R12",R)):
        for p,q in (("e6","e12"),("e12","e24"),("d6","d12")):
            key=arm+"."+p+"/"+q
            x,y=tab.get(p),tab.get(q)
            if not D.numeric(x) or not D.numeric(y) or (y>1e-11 and not math.isfinite(x/y)):
                missing.append(key)
            elif arm=="C" and y<=1e-11:
                (failed if x>4.5e-11 else unknown).append(key)
            elif arm=="C" and not 3.5<=x/y<=4.5:
                failed.append(key)
    status = "INVALID" if missing else "FAIL" if failed else "INCONCLUSIVE" if unknown else "PASS"
    return dict(verdict=status,candidate=failed,invalid=missing,unresolved=unknown,ordered=failed+missing+unknown,
                open_disagreement=bool(failed and missing))

def negative(tag,raw,data,start,chi,bar):
    v=raw["values"]
    C,R=(raw["refinement"][a] for a in ("C","R12"))
    runs={}
    def test(name,label,mods=None,errors=None,incidents=(),remove=()):
        vals=v|dict(mods or {})
        for k in remove:
            del vals[k]
        result=review_case(vals,C|dict(errors or {}),R,incidents)
        check(result["verdict"]==label,"negative verdict "+name)
        runs[name]=result
        return result
    def changed(d):
        return {f"6.{k}":p["max"] for k,p in D.measure(d,data[6,"R12"],data[6,"R16"],chi,bar)[0].items() if f"6.{k}" in v}
    c=data[6,"C"]
    for n in (0,1):
        ed = D.deepcopy(c)
        ed["gauge_A"][n,0,0,0,0]+=1e-5
        row=test(f"gauge_n{n}","FAIL" if n else "INVALID",changed(ed))
        check(row["candidate"]==(["6.gauge"] if n else []) and row["invalid"]==([] if n else ["6.gauge0"]),"gauge attribution")
    for f in D.FAULTS:
        # Keep the mutant identifier and give the witness test clean numerical fields.
        temp=data.copy()
        temp[6,f]={**data[6,f],**{k:c[k][:2].copy() for k in "zAE"},
                   **{"trace_"+k:c["trace_"+k].copy() for k in "zAE"}}
        outcome=D.witnesses(temp,bar)[f]
        changes={f+"."+k:p["max"] for k,p in outcome.items() if f+"."+k in v}
        test("neutral_"+f,"INVALID",changes)
    r = D.deepcopy(data[6,"R12"])
    r["b"]*=-1
    r["Q"]*=-1
    bad=D.witnesses(data|{(6,"R12"):r},bar)
    for f in ("B","X","Y","Z"):
        test("wrong_sign_"+f,"INVALID",{f+".residual":bad[f]["residual"]["max"]})
    bs=D.deepcopy(data[6,"BS"])
    # The first BS displacement persists through the nine intermediate snapshots.
    # Reflect the entire offset through the second kick to reverse both changes.
    for j in range(2,11):
        bs["trace_E"][j]=2*c["trace_E"][j]-bs["trace_E"][j]
    observed=D.witnesses(data|{(6,"BS"):bs},bar)["BS"]
    response = test("BS_sign_swap","INVALID",{"BS."+k:p["max"] for k,p in observed.items() if "BS."+k in v})
    check(response["invalid"]==["BS.residual1","BS.residual2"],"BS signed sensitivity")
    corrupt=D.deepcopy(c)
    corrupt["E"][3,0,0,0,0]+=1e-5
    mixed=test("conflict","INVALID",changed(corrupt)|{"Y.residual":bad["Y"]["residual"]["max"]},
               {"d6":0.,"d12":0.},remove=["12.count.R16"])
    check(mixed["candidate"]==["6.track","6.gauge","6.gauss"] and mixed["open_disagreement"] and
          mixed["unresolved"] and "Y.residual" in mixed["invalid"],"loss of mixed reasons")
    test("impossible_track","INVALID",{"12.track":0.})
    test("impossible_stage","INVALID",{"24.stages":0.})
    test("impossible_gauge","INVALID",{"6.gauge":0.})
    test("absent_reader","INVALID",{"reader_edits":39})
    test("nonfinite","INVALID",{"24.norm":math.inf})
    test("missing_level","INVALID",remove=[k for k in v if k.startswith("24.")])
    test("masked_by_witness","INVALID",{"24.norm":1e-11,"BS.reference":3e-12})
    test("floor","INCONCLUSIVE",errors={"d6":4.5*D.FLOOR,"d12":D.FLOOR})
    test("above_floor","FAIL",errors={"d6":math.nextafter(4.5*D.FLOOR,1),"d12":D.FLOOR})
    test("fail_over_floor","FAIL",{"12.reverse":3e-12},{"d6":0.,"d12":0.})
    test("BS_conditional","FAIL",{"6.first":4e-12,"6.track":4e-12,"6.stages":4e-12,"BS.reference":4e-12})
    test("overflow_inside_ratio","INVALID",errors={"d6":1e308,"d12":1e-10})
    # Two equal stage shifts preserve a cross-gap yet must break local equations.
    other=D.deepcopy(data[6,"R12"])
    copy=D.deepcopy(c)
    for d in (copy,other):
        d["trace_A"][4,0,0,0,0]+=1e-5
    check(D.compare_traces(copy,other)==D.compare_traces(c,data[6,"R12"]),"shared error design")
    injected = [D.probe(q,arm)["04_Y_inert"]["max"] for q,arm in ((copy,"C"),(other,"R12"))]
    check(min(injected)>1e-6,"shared error missed")
    return dict(trials=runs,counts=dict(Counter(x["verdict"] for x in runs.values())),
                shared_potential_error=injected,cross_comparison_unchanged=True)

def storage(tag,data,start,chi,bar,t,r):
    # Recreate the 20 archived file and structural attacks in memory.
    other="C5" if tag=="C4" else "C4"
    source=(t/"inputs"/(tag+".csv")).read_bytes()
    sealed={(role,name.split("/")[1]):v for role in ("candidate","reference")
            for name,v in read(r/(role+".json"))["assets"].items() if name.startswith(tag+"/")}
    original={(role,name):(r/"raw"/role/tag/name).read_bytes() for role,name in sealed}
    def screen(input_bytes,files):
        check(sha(input_bytes)==D.HASH[tag],"input bytes")
        check(files.keys()==sealed.keys(),"file set")
        check({k:sha(v) for k,v in files.items()}==sealed,"file hash")
    screen(source,original)
    filetests={}
    changes = [("edited_input","input bytes"),("swapped_case","input bytes"),("deleted_reference","file set"),
               ("missing_level","file set"),("modified_raw","file hash"),("swapped_archive","file hash")]
    for name,why in changes:
        inp,copy=source,original.copy()
        ck=("candidate","C_m6.npz")
        if name=="edited_input":
            b=bytearray(inp)
            b[b.index(10)+len(tag+",0,0,0,")+2]^=1
            inp=bytes(b)
        elif name=="swapped_case":
            inp=(t/"inputs"/(other+".csv")).read_bytes()
        elif name=="deleted_reference":
            del copy["reference","R12_m6.npz"]
        elif name=="missing_level":
            copy={k:v for k,v in copy.items() if not k[1].endswith("_m12.npz")}
        elif name=="modified_raw":
            b=bytearray(copy[ck])
            b[120]^=1
            copy[ck]=bytes(b)
        else:
            copy[ck]=(r/"raw"/ck[0]/other/ck[1]).read_bytes()
        filetests[name]=D.reject(lambda:screen(inp,copy),why)
    structural={}
    for name,f,k,idx,x,why in [
        ("time","C","h",(),1/80,"metadata h"),("order","C","n",2,4,"metadata n"),
        ("degree","R16","degree",(),12,"metadata degree"),("background","R12","rho_bar",(),0.,"metadata rho_bar"),
        ("input","C","A",(0,0,0,0,0),0.,"initial A"),("label","C","tag",(),other,"metadata tag"),
        ("stage","C","stages",3,"Y","metadata stages"),("axis","R12","axes",4,0,"metadata axes"),
        ("magnetic_before","C","B_before",(0,0,0,0,0),0.,"B copies"),
        ("magnetic_after","BS","B_after",(1,0,0,0,0),0.,"B copies"),
        ("force","R12","b",(0,0,0,0),100.,"force"),("integral","R12","Q",(5,0,0,0),100.,"09_X_Q"),
        ("mutant_endpoint","X","trace_A",(-1,0,0,0,0),100.,"trace equality A"),
        ("fault","S2","fault",(),"X","metadata fault")]:
        d=D.deepcopy(data[6,f])
        d[k][idx]=x
        if name in ("force","integral"):
            peak=D.probe(d,f)[why]["max"]
            check(peak>90.,"missed physics edit")
            structural[name]=peak
        else:
            structural[name]=D.reject(lambda:D.validate(d,tag,f,6,start,chi,bar),why)
    return dict(files=filetests,structure=structural)

def decision_matrix(cases):
    # All eight possible sets of non-pass reasons on each side, including
    # combinations in which the public category alone discards information.
    rows=Counter()
    for left,right in itertools.product(range(8),repeat=2):
        bad=[]
        for tag,mask in zip(D.GRID,(left,right)):
            case=cases[tag]
            v=case["values"].copy()
            e=case["refinement"]["C"].copy()
            r=case["refinement"]["R12"]
            if mask&1:
                e.update(d6=0.,d12=0.)
            if mask&2:
                v["24.norm"]=1e-11
            if mask&4:
                v["BS.residual2"]=3e-11
            x=review_case(v,e,r)
            y=D.decide(v,e,r)
            check(x["verdict"]==y["verdict"] and y["mask"]==mask and
                  len(x["ordered"])==mask.bit_count(),"reason-set independence")
            bad.extend(k for k in ("invalid","candidate","unresolved") if x[k])
        worst = "INVALID" if "invalid" in bad else "FAIL" if "candidate" in bad else "INCONCLUSIVE" if bad else "PASS"
        check(worst==D.label(left|right),"pair reduction")
        rows[worst]+=1
    return dict(rows)

def run(root):
    t,r,pre,events,info=D.envelope(root)
    deriv=read(HERE/"derivation-receipt.json")
    check(digest(HERE/"derive.py")==deriv["script_sha256"] and
          digest(HERE/"derived.json")==deriv["stdout_sha256"],"independent derivation identity")
    frozen=read(HERE/"derived.json")
    check(frozen["provenance"]==info,"revisions")
    provenance=logs(root,info)
    base=r.parent/"analysis"
    cases={}
    pair={}
    for tag in D.GRID:
        case=frozen["cases"][tag]
        data,start,chi,bar,*rest=D.load_case(t,r,tag,pre,events)
        diag=read(base/f"{tag}_diagnostics.json")
        row=read(base/f"{tag}_summary.json")
        checks=details(tag,case,diag,data,chi,bar)
        summary_check=summary(case,data,diag,row,checks)
        tests=reader(tag,case,data,diag,base,bar)
        attacks=negative(tag,case,data,start,chi,bar)
        structure=storage(tag,data,start,chi,bar,t,r)
        record=read(base/f"{tag}_storage_tests.json")
        check(all(set(record[k])==set(v) for k,v in structure.items()),"structural trial labels")
        counts=inventory(tag,data,base)
        witness=witnesses(tag,data,read(base/f"{tag}_witnesses.json"),bar)
        review=review_case(case["values"],case["refinement"]["C"],case["refinement"]["R12"])
        check(review["verdict"]==case["decision"]["verdict"] and review["ordered"]==case["decision"]["all_reasons"],"second decision")
        pair[tag]=[review["verdict"],review["ordered"]]
        cases[tag]=dict(summary=summary_check,diagnostics=checks,reader=tests,independent_storage=structure,
                        signed_witnesses=witness,negative=attacks,independent_verdict=review,inventory=counts)
    verdict=next(name for name in reversed(D.NAMES) if any(v[0]==name for v in pair.values()))
    archived=read(base/"verdict.json")
    check(archived==dict(cases=pair,phase=verdict,handoff_sha256=D.HANDOFF,scope="primary",source_manifest_sha256=D.CODE,
          rule_sha256=digest(t/"protocol/05_VERDICT.py")) and frozen["pair"]==verdict,"archived verdict")
    check((base/"jobs/reader.stdout").read_text().splitlines()==
          [k+" "+json.dumps(v) for k,v in pair.items()]+["primary "+verdict],"reader stdout")
    return dict(cases=cases,verdict=archived,derivation_sha256=deriv["stdout_sha256"],logs=provenance,
                synthetic_pair_matrix=decision_matrix(frozen["cases"]),
                independent_rule_tests=sum(frozen["rule_tests"].values()),scope="Retained primary artifacts only")

if __name__=="__main__":
    try:
        print(json.dumps(run(Path(sys.argv[1])),indent=2,sort_keys=True,allow_nan=False))
    except (ValueError, KeyError, OSError, FloatingPointError, IndexError) as exc:
        print(json.dumps({"audit":"INCOMPLETE","incident":type(exc).__name__,
                          "reason":str(exc) if type(exc)==ValueError else "input or execution error"}))
        sys.exit(1)
