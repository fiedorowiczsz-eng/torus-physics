"""Replay document-audit probes against the revised offline reader, on temporary copies.
No copying into the evidence tree. No archived trial program is ever executed.
"""
from pathlib import Path
import tempfile,hashlib,copy,json,shutil,runpy,sys
if not __debug__ or not sys.flags.isolated or not sys.flags.dont_write_bytecode:
    raise SystemExit('require -IB, assertions enabled')
base=Path(__file__).resolve().parents[1]
readers=('reproduce.py','check_record.py')
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
prior=json.loads((base/'notes/snapshot/reviewed_probes.json').read_text())
assert sha(base/'notes/snapshot/reviewed_reader.txt')==prior['reader_sha256'][readers[0]]
assert sha(base/'check_record.py')==prior['reader_sha256'][readers[1]]
with tempfile.TemporaryDirectory() as t:
    dst=Path(t)
    for name in ['work/source','work/m12-primary','admission','logs','research','checks']:
        shutil.copytree(base/name,dst/name)
    for f in readers:shutil.copyfile(base/f,dst/f)
    short,custody=[runpy.run_path(str(dst/r)) for r in readers]
    compute={readers[0]:lambda:short['compute'](dst/'work/m12-primary'),readers[1]:custody['results']}
    intact={name:fn() for name,fn in compute.items()}
    for name,k in zip(readers,('headlines','record')):
        assert intact[name]==json.loads((base/f'checks/{k}.json').read_text())
    sealed=custody['manifest'](custody['inventory'](dst))
    def edit(path,keys,value):
        d=json.loads(path.read_bytes()); z=d
        for key in keys[:-1]:z=z[key]
        z[keys[-1]]=value
        return json.dumps(d).encode()
    a='work/m12-primary/'
    receipt='research/data/m12_2_receipt.json'
    checks=[
        ('corrupt candidate data',a+'record/raw/candidate/C4/C_m12.npz',None),
        ('changed summary',a+'analysis/C5_summary.json',None),
        ('modified trial solver',a+'trial/solver/openwave/m12/m12.py',None),
        ('modified handoff log anchor','logs/independent-anchor.json',(['utc'],'2001-01-01T00:00:00+00:00')),
        ('modified preflight metadata',a+'record/preflight.json',None),
        ('modified source mirror','work/source/openwave/m12/m12.py',None),
        ('forged receipt command',receipt,(['jobs','candidate_C4','command'],'changed')),
        ('forged receipt summary count',receipt,(['summary','arrays'],473)),
        ('forged receipt launcher time',receipt,(['launchers','07_collect','start_utc'],'2001-01-01T00:00:00Z')),
        ('changed CSV count','research/data/m12_2_files.csv','csv'),
        ('intact baseline','',None)]
    results={}; refused=[]
    for label,filename,patch in checks:
        if filename:
            p=dst/filename; original=p.read_bytes()
            if patch=='csv':p.write_bytes(original.replace(b'21,39034',b'20,39034',1))
            elif patch:p.write_bytes(edit(p,*patch))
            else:p.write_bytes(original+b' ')
        actual=custody['manifest'](custody['inventory'](dst))
        if filename:
            assert actual!=sealed
            refused.append(label)
        else: assert actual==sealed
        row={}
        for name,run in compute.items():
            try:
                assert run()==intact[name]
                row[name]='accepted, output identical'
            except ValueError as ex:row[name]='rejected: '+str(ex)
        if filename:p.write_bytes(original)
        assert row==prior['results'][label],(label,row,prior['results'][label])
        results[label]=row
    assert len(refused)==10 and results==prior['results']
print(json.dumps(dict(scope='Author replay on temporary copies after adding the offline overflow guard. Original auditor record in notes/snapshot/reviewed_probes.json. No trial or source program executed.',
        reader_sha256={k:sha(base/k) for k in readers},results=results,with_separate_manifest_rejected=refused),indent=2))
