"""Damage private copies and require a named rejection before reproducing the sealed headline."""
from pathlib import Path
import tempfile,hashlib,copy,json,shutil,runpy,sys
assert not sys.flags.optimize
base=Path(__file__).resolve().parents[1]
v=runpy.run_path(str(base/'reproduce.py'))
src=base/'work/m12-primary'
tests=[]
with tempfile.TemporaryDirectory() as t:
    dst=Path(t)/'copy'
    shutil.copytree(src,dst)
    for name,file,expect in [('missing_C5','record/raw/candidate/C5/C_m24.npz','missing evidence'),
       ('changed_R16','record/raw/reference/C4/R16_m6.npz','hash mismatch'),
       ('damaged_BS','record/raw/candidate/C5/M_BS.npz','hash mismatch'),
       ('swapped_C4','record/raw/candidate/C4/C_m6.npz','hash mismatch'),
       ('changed_seal','record/reference.json','hash mismatch'),
       ('forged_verdict','analysis/verdict.json','hash mismatch'),
       ('changed_summary','analysis/C4_summary.json','hash mismatch'),
       ('missing_edit','analysis/C4_edits.jsonl','missing evidence'),
       ('modified_handoff','record/handoff.json','hash mismatch'),
       ('wrong_accepted_sha','OPENWAVE_COMMIT','registration'),
       ('modified_code_pin','CODE.sha256','hash mismatch'),
       ('edited_analysis','analysis/analysis.json','hash mismatch')]:
        p=dst/file;raw=p.read_bytes()
        if name.startswith('missing'):p.unlink()
        elif name.startswith('swapped'):p.write_bytes((dst/file.replace('/C4/','/C5/')).read_bytes())
        else:p.write_bytes(raw[:-1]+bytes([raw[-1]^1]))
        try:v['compute'](dst)
        except ValueError as ex:
            assert expect in str(ex),(name,ex)
            tests.append(dict(test=name,observed=str(ex),detected=True))
        else:raise ValueError('damage accepted '+name)
        p.write_bytes(raw)
    assert v['compute'](dst)==json.loads((base/'checks/headlines.json').read_bytes())
votes=[]
srcrow=json.loads((src/'analysis/C5_summary.json').read_text())
for name,target in [('track_equal','FAIL'),('inconclusive','INCONCLUSIVE'),('invalid_failed','INVALID'),
                    ('changed_control','INVALID'),('missed_eligibility','INVALID'),('unchanged','PASS')]:
    row=copy.deepcopy(srcrow)
    if name in ('track_equal','invalid_failed'):row['levels']['12']['track']=3e-11
    if name=='inconclusive':row['state_diff']={'6':4.5e-11,'12':1e-11}
    if name in ('invalid_failed','changed_control'):row['faults']['BS']['b2_gap']=1e-7
    if name=='missed_eligibility':row['eligibility']['gauss0']=2e-13
    answer=v['decide'](row)
    assert answer==target
    votes.append(dict(test=name,decision=answer))
for x,y,target in [(3.5,1.,'PASS'),(4.5,1.,'PASS'),(3.49,1.,'FAIL'),(4.51,1.,'FAIL'),
                    (4.5e-11,1e-11,'INCONCLUSIVE'),(4.51e-11,1e-11,'FAIL'),(0,0,'INCONCLUSIVE'),
                    (1e308,1e-10,'INVALID'),(-1.,1.,'INVALID')]:
    assert v['ratio'](x,y)==target
    votes.append(dict(x=x,y=y,decision=target))
print(json.dumps(dict(damaged_copies=tests,scalar_tests=votes,intact_reproduced=True,solver_runs=0),indent=2))
