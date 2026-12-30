"""Verify the sealed M12.2 result set. Only offline inspection tools are executed."""
import collections, hashlib, json, os, re, subprocess, sys
from pathlib import Path
if not (__debug__ and sys.flags.isolated and sys.flags.dont_write_bytecode):
    raise SystemExit('Use python3 -IB verify.py with assertions enabled')
base=Path(__file__).resolve().parent
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def get(n): return json.loads((base/n).read_bytes())
def inspect():
    paths=sorted(base.rglob('*'))
    assert not any(p.is_symlink() for p in paths)
    records={p.relative_to(base).as_posix():sha(p) for p in paths if p.is_file() and p!=base/'SHA256SUMS'}
    inventory=''.join(v+'  '+k+'\n' for k,v in sorted(records.items()))
    assert inventory.encode()==(base/'SHA256SUMS').read_bytes(), 'invalid or incomplete inventory'
    return records
files=inspect()
assert files['logs/access.jsonl']=='2d0ca59d503652b680d337e893ccf384060fb12a3f287b643fd92d60d24914e7'
assert files['work/m12-primary/record/handoff.json']=='1f9bdaf18406224748071138f94a84106d29ced4ed63f31711ad8fc2b7fe7bf3'
assert files['work/m12-primary/analysis/analysis.json']=='0f5084bc8828a19b28b6d56c8eae047891a81915398985a019252c43091c518a'
for line in (base/'audit/second/SHA256SUMS').read_text().splitlines():
    d,p=line.split('  ')
    assert files['audit/second/'+p]==d
for f in ['README.md','audit/note/REVIEW.md','research/m12_2_method_note.md','notes/CHANGES.md','audit/second/REPORT.md']:
    p=base/f
    for link in re.findall(r'\]\(([^)]+)\)',p.read_text()):
        if '://' in link: continue
        target=(p.parent/link.split('#')[0]).resolve()
        assert base in target.parents and target.exists(), (p.name,link)
for index, expected in ((0,'be79fb5c3e8a50efbfe32e24114d0c7d10c02a3b3e78020713f53a55264a6cfa'),(2,'dd8104fb593f71dd479ac64789e7b976fa494bf575611e47d6fe8e30774a9741')):
    entry=get('admission/github.json')['conversation'][index]
    assert entry['body_scope']=='Verbatim excerpt' and entry['original_body_sha256']==expected
    assert entry['excerpt_sha256']==hashlib.sha256(entry['body'].encode()).hexdigest()
    if index==0:
        ref=get('admission/review861.json')
        assert ref['original_body_sha256']==expected and ref['body_sha256']==entry['excerpt_sha256']
assert files['notes/snapshot/prepublication_note.txt']==get('notes/snapshot/prepublication_check.json')['reviewed_sha256']['m12_2_method_note.md']
claims=get('audit/second/claims.json')['claims']
assert [x['id'] for x in claims]==['A%02d'%i for i in range(1,19)]
assert collections.Counter(x['disposition'] for x in claims)==dict(CONFIRMED=15,QUALIFIED=3)
reviewed=get('audit/note/checks.json')['reviewed_sha256']
for key,p in (('m12_2_method_note.md','notes/snapshot/reviewed_note.txt'),('reproduce.py','notes/snapshot/reviewed_reader.txt'),
              ('check_record.py','check_record.py'),('m12_2_receipt.json','research/data/m12_2_receipt.json'),
              ('m12_2_files.csv','research/data/m12_2_files.csv')):
    assert reviewed[key]==files[p]
assert files['checks/replay_probes.json']==files['audit/note/reader_probes.json']
assert files['research/m12_2_method_note.md']==get('checks/note_current.json')['reviewed_sha256']['m12_2_method_note.md']
assert get('notes/snapshot/reviewed_probes.json')['results']==get('checks/replay_probes.json')['results']
print('Inventory OK.',len(files),'files. Both assessment seals and 18 review dispositions located.',flush=True)
env=os.environ.copy()
for key in ('OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS','BLIS_NUM_THREADS','OMP_THREAD_LIMIT'):
    env[key]='1'
runs=[('check_record.py',['--json'],'checks/record.json'),('reproduce.py',['work/m12-primary'],'checks/headlines.json'),
      ('ops/test_reader.py',[],'checks/negative.json'),('ops/probes.py',[],'checks/replay_probes.json'),
      ('audit/note/verify.py',[],'checks/note_current.json'),('audit/second/derive.py',['.'],'audit/second/derived.json'),
      ('audit/second/compare.py',['.'],'audit/second/comparison.json')]
for script,args,out in runs:
    proc=subprocess.run([sys.executable,'-IB',script,*args],env=env,cwd=base,capture_output=True,timeout=240)
    if proc.returncode or proc.stderr:
        raise SystemExit(script+' failed '+proc.stderr[-900:].decode(errors='replace'))
    assert proc.stdout==(base/out).read_bytes(), 'different offline reduction '+script
    print(script,'matched',out,flush=True)
assert inspect()==files
print('VERIFIED · C4 PASS · C5 PASS · PAIR PASS · No trajectory run')
