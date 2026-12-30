from pathlib import Path
"""Static before-run review of patch application, observed paths and input rejection."""
import tempfile, subprocess, sys
root=Path(__file__).resolve().parents[1]
src=root/'trial'
sys.path.insert(0,str(src))
import locks as L
import build_variants
import ast
idx=build_variants.verify()
print("Rebuilt variants in memory, index size",len(idx))
def unidiff(source, patch):
 lines=patch.read_text().splitlines(keepends=True)
 assert lines[0].startswith('--- ') and lines[1].startswith('+++ ')
 out=[]
 pos=0
 for line in lines[2:]:
  if line.startswith('@@'):
   start=int(line.split()[1].lstrip('-').split(',')[0])-1
   assert start>=pos
   out+=source[pos:start];pos=start
  else:
   if line[0] in (' ','-'):
    assert source[pos]==line[1:];pos+=1
   if line[0] in (' ','+'):out.append(line[1:])
 out+=source[pos:]
 return out
base=(src/'solver/openwave/m12/m12.py').read_text().splitlines(keepends=True)
def ast_without_calls(blob):
 class T(ast.NodeTransformer):
  def visit_Expr(self,node):
   if isinstance(node.value,ast.Call) and getattr(node.value.func,'id','') in ('snapshot','magnetic'):return None
   return node
 return ast.dump(T().visit(ast.parse(''.join(blob))))
for arm in idx:
 v=src/'variants'
 original=(v/(arm+'.py')).read_text().splitlines(keepends=True) if arm!='clean' else base
 if arm!='clean':assert unidiff(base,v/(arm+'.diff'))==original
 t=(v/(arm+'_trace.py')).read_text().splitlines(keepends=True)
 assert unidiff(original,v/(arm+'_trace.diff'))==t
 assert [x for x in t if 'snapshot(' not in x and 'magnetic(' not in x]==original
 assert ast_without_calls(t)==ast_without_calls(original)
 assert sum('snapshot(' in x for x in t)==8 and sum('magnetic(' in x for x in t)==4
 print(arm,'OK')
print("All trace ASTs equal to source modulo observation-only calls.")
for path in src.rglob("*.py"):
 compile(path.read_bytes(),path.name,"exec")
print("Source files",len(L.files(src)))
for tag in L.SHAPES:print(L.input_proof(src/'inputs',tag))
for sub in ('candidate.py','taylor.py'):
 with tempfile.TemporaryDirectory() as td:
  test=subprocess.run([sys.executable,'-I','-B',str(src/sub),str(src/'inputs'),'UNRELEASED',str(Path(td)/'forbidden')],capture_output=True,timeout=20)
  assert test.returncode!=0 and not list(Path(td).iterdir())
  assert b'usage' in test.stderr.lower() and b'No such file' not in test.stderr
  print(sub,'blocked unknown tag, no files created')
print('Prepin checks OK, no evolution')

# Simulated interruption of the observer, with simple markers and no stepper.
import candidate, numpy as np
from run import job
from contextlib import redirect_stdout, redirect_stderr
import io
with tempfile.TemporaryDirectory() as td:
 dest=Path(td)
 candidate.checkpoint(dest,{"first":{"saved":1}})
 candidate.checkpoint(dest,{"first":{"saved":1},"second":{"saved":2}})
 placeholder=tuple(np.array([v],np.float64) for v in (1,2,3))
 candidate.preserve(dest,"synthetic",{"ordinary":np.array([6.])},dict(
    observations=[placeholder],names=["entry"],axes=[],event_lines=[(10,0)],
    magnetic_reads=[(1,"before",placeholder[-1])],last=placeholder),ValueError())
 assert set(L.read(dest/"execution.json"))=={"first","second"}
 assert L.read(dest/"synthetic.incomplete.json")["status"]=="INVALID"
 with np.load(dest/"synthetic.incomplete.npz",allow_pickle=False) as rec:
    assert rec["returned_E"][0]==3 and rec["observed_0_z"][0]==1
    assert rec["ordinary"][0]==6 and rec["B1_before"][0]==3
 # A failed dummy command must preserve the code, stdout and stderr separately.
 with redirect_stderr(io.StringIO()),redirect_stdout(io.StringIO()):
    try:
        job(dest,"synthetic",["-c","import sys;print('begin');print('err',file=sys.stderr);sys.exit(9)"])
    except RuntimeError as err:
        assert str(err)=="job synthetic failed"
    else:
        raise AssertionError("failing dummy job accepted")
 assert (dest/"jobs/synthetic.stdout").read_text()=="begin\n"
 assert (dest/"jobs/synthetic.stderr").read_text()=="err\n"
 assert L.read(dest/"jobs/synthetic.json")["exit_code"]==9
print("Synthetic loss-of-evidence probes passed. No evolution.")

# Distinguish the marker at step 1 from an unrelated last marker. These
# deliberately partial, one-entry arrays are not a physical trajectory.
import partial
tiny={k:np.arange(7,dtype=np.float64) for k in ("z","A","E")}
pair={k:v[:2].copy() for k,v in tiny.items()}
r=partial.metrics({6:{"C":tiny,"BS":pair},12:{},24:{}},None)
assert r["status"]=="INVALID" and r["available"]["BS.endpoint"]==0 and r["unassessable"]
print("Partial BS marker test checks step 1 against step 1.")
