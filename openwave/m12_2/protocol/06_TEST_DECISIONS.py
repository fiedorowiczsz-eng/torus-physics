"""Synthetic tests of section 7. No solver, dynamics or real measurement."""
import hashlib
import itertools
import math
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
rules = runpy.run_path(str(HERE/"05_VERDICT.py"))
assess = rules["assess"]
rate = rules["rate"]
source = runpy.run_path(str(HERE/"04_INPUTS.py"))
data = (HERE/"03_INPUTS.csv").read_bytes()
lines = data.splitlines(keepends=True)
tags = ("D4","D5","C4","C5")
stamps = {t:hashlib.sha256(lines[0]+b"".join(b for b in lines[1:] if b.startswith(t.encode()+b","))).hexdigest()
          for t in tags}
count = {}

def insist(group, condition, name):
    if not condition:
        raise ValueError(f"{group} / {name}")
    count[group] = count.get(group,0)+1

def synthetic(t, outcome="PASS"):
    item = {
      "pin":stamps[t],
      "eligibility":dict(H0=1.,N0=1.,amplitude=0.1,gauge_gradient=0.1,flux=0.1,force=0.1,
         p_shift=1e-4,axis_kick=1e-4,matter_change=1e-4,gauss0=1e-16,
         reference_gap=1e-16,reference_gauss=1e-15,reference_norm=1e-15),
      "receipts":{k:True for k in ("source_and_inputs","schedule_and_arrays","precision",
         "fault_injection_traces","deleted_reference","edited_input","swapped_case",
         "missing_level","early_link","late_link","return_link","gauge_link","matter_scale",
         "interior_link","reference_16","b1_trace_edit","b2_trace_edit","other_stage_edits","trace_coverage",
         "trace_identity","refinement_comparison","scalar_challenges")},
      "faults":{k: (dict(gap=1e-4,residual=1e-15) if k in ("B","X","Y","Z") else
                    dict(gap=1e-4)) for k in ("X","Y","Z","B","S2","P")},
      "levels":{n:dict(first=1e-15,stages=1e-14,b1=1e-15,b2=1e-15,
          track=1e-13,reverse=1e-15,gauge=1e-14,gauge0=1e-16,
          gauss=1e-14,norm=1e-14,energy=err,
          snapshots={k:int(n)+1 for k in ["C","R12","R16","gauge"]})
                for n,err in (("6",16e-6),("12",4e-6),("24",1e-6))},
      "state_diff":{"6":4e-4,"12":1e-4},
    }
    item["faults"]["BS"] = dict(b1_gap=1e-4,b2_gap=1e-4,b1_residual=1e-15,
                                b2_residual=1e-15,endpoint=1e-15,reference=1e-15)
    if outcome=="INCONCLUSIVE":
        item["state_diff"]={"6":0.0,"12":0.0}
    elif outcome=="INVALID":
        del item["faults"]["Z"]
    elif outcome=="FAIL":
        item["levels"]["12"]["reverse"]=1e-8
    return item

def fixtures():
    insist("input",source["check"](data)==660,"size")
    for x in [data[:-1], data.replace(b"D4",b"D5",1), b"", data+b"\n", lines[0]+b"".join(lines[2:])]:
        try:
            source["check"](x)
        except ValueError:
            insist("input",True,"corruption")
        else:
            raise ValueError("input accepted corruption")

def bounds():
    d=1e-11
    up=lambda v:math.nextafter(v,math.inf)
    down=lambda v:math.nextafter(v,0.)
    for x,y,expected in [(3.5,1.,"PASS"),(4.5,1.,"PASS"),(down(3.5),1.,"FAIL"),
              (up(4.5),1.,"FAIL"),(4*d,d,"INCONCLUSIVE"),(4.5*d,0.,"INCONCLUSIVE"),
              (up(4.5*d),d,"FAIL"),(4*up(d),up(d),"PASS"),(0.,0.,"INCONCLUSIVE"),
              (0.,up(d),"FAIL"),(4.,0.,"FAIL"),(d,d,"INCONCLUSIVE")]:
        insist("rates",rate(x,y)==expected,(x,y,expected))
    for bad in (True,False,None,-1.,math.nan,math.inf,-math.inf,"0",[],10**400):
        insist("rates",rate(bad,0.)==rate(0.,bad)=="INVALID","domain")
    def pert(path,v,want):
        a,b = synthetic("C4"),synthetic("C5")
        block = a
        for key in path[:-1]:
            block = block[key]
        block[path[-1]]=v
        actual = assess("primary",dict(C4=a,C5=b))[0]
        insist("boundary",actual==want,(path,actual,want))
    for n in ("6","12","24"):
        for key,v in dict(first=3e-12,stages=3e-12,b1=3e-12,b2=3e-12,
                           track=3e-11,reverse=3e-12,gauge=2e-11,
                           gauss=2e-11,norm=1e-11).items():
            for value,w in [(v,"FAIL"),(up(v),"FAIL"),(down(v),"PASS"),(math.nan,"INVALID"),
                            (-v,"INVALID"), (True,"INVALID")]:
                a = synthetic("C4")
                a["levels"][n][key]=value
                if key=="first":
                    a["levels"][n]["track"]=1e-11
                    a["levels"][n]["stages"]=value
                insist("limits",assess("primary",dict(C4=a,C5=synthetic("C5")))[0]==w,(n,key,value,w))
        for family in ("C","R12","R16","gauge"):
            pert(["levels",n,"snapshots",family],int(n),"INVALID")
        pert(["levels",n,"energy"],-1,"INVALID")
        pert(["levels",n,"energy"],1e-2,"FAIL")
    pert(["levels","6","track"],0,"INVALID")
    pert(["levels","6","stages"],0,"INVALID")
    for key,v in dict(H0=0.,N0=0.,amplitude=.01,gauge_gradient=.001,flux=.001,force=.001,
                      p_shift=1e-6,axis_kick=1e-6,matter_change=1e-6).items():
        pert(["eligibility",key],v,"INVALID")
        pert(["eligibility",key],up(v),"PASS")
    for key,v in dict(gauss0=2e-13,reference_gap=3e-13,reference_gauss=2e-11,
                      reference_norm=1e-11).items():
        pert(["eligibility",key],v,"INVALID")
        pert(["eligibility",key],down(v),"PASS")
    for name,v in dict(B=1e-6,X=1e-7,Y=1e-7,Z=1e-7,S2=1e-8,P=1e-7).items():
        pert(["faults",name,"gap"],v,"INVALID")
        pert(["faults",name,"gap"],up(v),"PASS")
        if name in ["B","X","Y","Z"]:
            pert(["faults",name,"residual"],3e-11,"INVALID")
            pert(["faults",name,"residual"],down(3e-11),"PASS")
    for key,v in dict(b1_gap=1e-7,b2_gap=1e-7,b1_residual=3e-11,
                      b2_residual=3e-11,endpoint=3e-12).items():
        low=key.endswith("_gap")
        for value,w in [(v,"INVALID"), (down(v),"INVALID" if low else "PASS"),
                        (up(v),"PASS" if low else "INVALID"),
                        (math.inf,"INVALID"),(math.nan,"INVALID"),(-1,"INVALID"),(False,"INVALID")]:
            pert(["faults","BS",key],value,w)
    for v in (None,math.inf,-1.,True):
        pert(["faults","BS","reference"],v,"INVALID")
    for item in synthetic("D4")["receipts"]:
        for v in (False,1):
            pert(["receipts",item],v,"INVALID")
    pert(["pin"],stamps["C5"],"INVALID")
    pert(["state_diff","12"],0,"FAIL")
    pert(["state_diff","12"],math.nan,"INVALID")
    pert(["levels","6","reverse"],float("inf"),"INVALID")
    for which in ("6","12","24"):
        pert(["levels",which],{},"INVALID")

def recheck():
    def run(row):
        return assess("primary",{"C4":row,"C5":synthetic("C5")})[1]["C4"]
    # Offsets on a line: two acceptable distances can add to a failing one.
    for ref,expected in [(4e-12,"INVALID"),(3e-12,"INVALID"),
                         (math.nextafter(3e-12,0.),"PASS")]:
        row=synthetic("C4")
        row["levels"]["6"].update(first=2e-12,stages=2e-12,track=2e-12)
        row["faults"]["BS"].update(reference=ref,endpoint=ref-2e-12)
        result,details=run(row)
        insist("recheck",result==expected and (expected=="PASS" or
               ("BS ordinary endpoint","INVALID") in details),"BS versus intact reference")
    row=synthetic("C4")
    row["levels"]["6"].update(first=4e-12,stages=4e-12,track=4e-12)
    row["faults"]["BS"].update(reference=4e-12,endpoint=0.)
    insist("recheck",run(row)[0]=="FAIL","preserve failed clean bound")
    for n in ("6","12","24"):
        lo=math.nextafter(2e-11,0.)
        for start,peak,expected in [(3e-11,3e-11,"INVALID"),(2e-11,2e-11,"INVALID"),
                     (lo,lo,"PASS"),(0.,3e-11,"FAIL"),(lo,2e-11,"FAIL"),
                     (lo,0.,"INVALID"),(-1.,0.,"INVALID"),(math.nan,0.,"INVALID")]:
            row=synthetic("C4")
            row["levels"][n].update(gauge0=start,gauge=peak)
            result,details=run(row)
            insist("recheck",result==expected and (expected!="FAIL" or
                   (n+" gauge","FAIL") in details),(n,start,peak,expected))
        for path in [("pin",),("faults",),("receipts",),("levels",n,"snapshots"),
                     ("levels",n,"energy"),("levels",n,"b1"),("levels",n,"gauge0")]:
            row=synthetic("C4")
            row["levels"][n]["reverse"]=1e-7
            obj=row
            for key in path[:-1]:
                obj=obj[key]
            del obj[path[-1]]
            result,details=run(row)
            insist("retention",result=="INVALID" and (n+" reverse","FAIL") in details,path)
    row=synthetic("C4")
    row["levels"]["12"]["extra"]=0
    row["levels"]["12"]["energy"]=1e-2
    row["state_diff"]["extra"]=0
    row["state_diff"]["6"]=2e-4
    result,details=run(row)
    insist("retention",result=="INVALID" and all((s,"FAIL") in details for s in
           ("energy 6/12","energy 12/24","state 6/12")),"preserve ratios")

def coefficients():
    # Dimensionless scalars only. Total and sign reversal fail to identify either term.
    for u,v in [(1,1),(3,-1),(0.5,1.5),(1.5,0.5)]:
        insist("scalar",u+v==2 and -(u+v)-(u+v)==-4,"same endpoint and double reversal")
        insist("scalar",((u-1,v-1)==(0,0))==((u,v)==(1,1)),"individual increments")
        insist("scalar",((u-1,v-1)==(-0.5,0.5))==((u,v)==(0.5,1.5)),"split signature")
    # Identical candidate ratio and no reference rate, within a synthetic track tolerance.
    f=(4.4e-11,0.,-1.1e-11)
    r=(1.65e-11,)*3
    insist("scalar",max(abs(x-y) for x,y in zip(f,r)) < 3e-11,"hypothetical track")
    check=lambda a:rate(abs(a[0]-a[1]),abs(a[1]-a[2]))
    insist("scalar",check(f)=="PASS" and check(r)=="INCONCLUSIVE","rate sensitivity")

def cases():
    kinds=("PASS","FAIL","INCONCLUSIVE","INVALID")
    for phase,pair in [("primary",("C4","C5")),("design",("D4","D5"))]:
        a,b=pair
        for l,r in itertools.product(kinds,repeat=2):
            want=next(k for k in ("INVALID","FAIL","INCONCLUSIVE","PASS") if k in (l,r))
            actual,details=assess(phase,{a:synthetic(a,l), b:synthetic(b,r)})
            insist("matrix",actual==want and details[a][0]==l and details[b][0]==r,(phase,l,r))
        for missing in [{},None,{a:synthetic(a)},{b:synthetic(b)},
                        {a:synthetic(b),b:synthetic(a)}, {a:synthetic(a),b:synthetic(b),"extra":True}]:
            insist("structure",assess(phase,missing)[0]=="INVALID","case set")
        def drop(obj,path):
            for key,sub in obj.items():
                root=synthetic(a)
                dest=root
                for item in path:
                    dest=dest[item]
                del dest[key]
                insist("missing",assess(phase,{a:root,b:synthetic(b)})[0]=="INVALID",path+[key])
                if isinstance(sub,dict):
                    drop(sub,path+[key])
        drop(synthetic(a),[])
        for other in ("other",None,["bad"]):
            insist("structure",assess(other,{a:synthetic(a),b:synthetic(b)})[0]=="INVALID",other)
        bad=synthetic(a,"INCONCLUSIVE")
        bad["levels"]["12"]["reverse"]=1e-7
        out,report=assess(phase,{a:bad,b:synthetic(b)})
        insist("mixed",out=="FAIL" and len(report[a][1])==2,"rate floor and failed bound")
        bad["receipts"]["missing_level"]=False
        out,report=assess(phase,{a:bad,b:synthetic(b)})
        insist("mixed",out=="INVALID" and len(report[a][1])==3,"invalid plus failure and floor")
    cross={"D4":synthetic("D4"), "C5":synthetic("C5")}
    insist("structure",all(assess(p,cross)[0]=="INVALID" for p in ("design","primary")),"phase mixing")

if __name__=="__main__":
    fixtures()
    bounds()
    coefficients()
    recheck()
    cases()
    print("SYNTHETIC RULE TESTS AND BYTE CHECKS ONLY. No M12 run or measured verdict.")
    print("Checks:",count,"Total:",sum(count.values()))
