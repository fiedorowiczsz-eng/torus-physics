"""M12.2 document audit. Run with python3 -IB audit/note/verify.py. Reads data only."""
import ast, csv, hashlib, json, math, re, shlex, sys, tarfile
from datetime import datetime
from pathlib import Path
import numpy as np

if not __debug__ or not sys.flags.isolated or not sys.flags.dont_write_bytecode:
    raise SystemExit("Require -IB and assertions")
assert sys.version_info[:3] == (3,12,16) and np.__version__ == '2.3.5'
root = Path(__file__).resolve().parents[2]
A, L, S, P, D = (root/p for p in ['admission','logs','work/source','work/m12-primary','research/data'])
R, V, T = P/'record', P/'analysis', P/'trial'
def read(p): return json.loads(p.read_bytes())
def sha(b): return hashlib.sha256(b).hexdigest()
def digest(p): return sha(p.read_bytes())
def inventory(folder, skip=''):
    paths = sorted(folder.rglob('*'))
    assert not any(p.is_symlink() for p in paths)
    return {p.relative_to(folder).as_posix():digest(p) for p in paths if p.is_file() and p.name != skip}
def iso(x):
    t = datetime.fromisoformat(x)
    assert t.utcoffset().total_seconds() == 0
    return t

note_path = root/'research/m12_2_method_note.md'
note, plan = note_path.read_text(), (A/'m12_2_task_details.md').read_text()
q, adm, verdict = read(D/'m12_2_receipt.json'), read(A/'acceptance.json'), read(V/'verdict.json')
logs = (L/'access.jsonl').read_bytes().splitlines(True)
log = list(map(json.loads,logs))
cases, levels = ('C4','C5'), ('6','12','24')
out = {'reviewed_sha256':{p.name:digest(p) for p in
       (note_path, D/'m12_2_receipt.json',D/'m12_2_files.csv',root/'reproduce.py',root/'check_record.py')}}
negative = []
def reject(name, fn, bad):
    try: fn(bad)
    except AssertionError: negative.append(name)
    else: raise ValueError('Undetected private edit '+name)

def anchors(text):
    hits = re.findall(r'\[([^\]]+)\]\([^)]*/blob/(\w+)/(openwave/[^)#]+)#L(\d+)(?:-L(\d+))?\)',text)
    for label, rev, path, lo, hi in hits:
        file = S/path
        assert rev == adm['solver'] and file.is_file()
        lines = file.read_text().splitlines()
        assert 1 <= int(lo) <= int(hi or lo) <= len(lines)
        if ' · ' in label:
            names, loc = label.split(' · ')
            assert loc == f'{file.name}:{lo}–{hi}'
            names = {'direct sums':'_density, _gauss, _energy, _observables','patches':'FAULTS, AFTER'}.get(names,names)
            block = '\n'.join(lines[int(lo)-1:int(hi)])
            for name in names.split(', '):
                assert re.search(r'(?m)^\s*(?:def )?'+name+r'(?:\(| =)',block),loc
    return len(hits)

def disclosure(text):
    assert (A/'disclosure.md').read_text().split('\n\n',1)[1].split('\n\nThe [registration tag]')[0] in text
    assert all(v in text for v in (adm['solver'],adm['plan_url'],adm['tag'],log[0]['approval'],log[10]['handoff']))
    assert all(iso(v).strftime('%H:%M:%S UTC') in text for v in [adm['merge_utc'],*(log[i]['utc'] for i in [8,10,11])])
    assert '30 December 2026' in text and '2.3.5' in text and '3.12.16' in text
    assert all(t in text for t in (r'4\times5\times6',r'5\times6\times7','T=0.15','P B X Y Z S Z Y X B P',
        '1/40,1/80,1/160','3.5', '4.5','C4 PASS','C5 PASS','aggregate PASS','(3,4,5)','(4,1,6)',
        r'2.50\times10^{-16}',r'3.47\times10^{-16}','(1,1)','(-1,-1)','(0.5,1.5)',
        '80 numeric','66 individual','40 storage','699 scalar','34 rule','45 saved','32/32','474 arrays','982,308',
        r'3.428825\times10^{-15}',r'4.345343\times10^{-15}',r'3.65671\times10^{-10}',r'E_y(0,4,2)',
        r'-1.426\times10^{-6}',r'5.21\times10^{-16}'))

def sources():
    assert digest(A/'m12_2_task_details.md') == adm['plan_sha256'] == log[1]['confirmed_identical_task']
    assert adm['solver'] == read(A/'tag23.json')['github_rest']['object']['sha'] == '34e981366ec986c23cc4b737028957258147e8a0'
    assert adm['solver'] in plan and adm['merge'] == (P/'OPENWAVE_COMMIT').read_text().strip() == q['base']
    assert adm['solver_sha256'] == digest(S/'openwave/m12/m12.py') == digest(T/'solver/openwave/m12/m12.py')
    assert adm['solver_sha256'] in plan and digest(A/'source.json') == log[2]['source_sha256']
    blobs = {k:(S/k).read_bytes() for k in inventory(S)}
    assert len(blobs)==29 and inventory(S) == read(A/'source.json')
    assert digest(root/'input/solver.tar') == log[2]['git_archive_sha256']
    with tarfile.open(root/'input/solver.tar') as tf:
        assert tf.pax_headers['comment'] == adm['solver']
        assert {m.name:tf.extractfile(m).read() for m in tf if m.isfile()} == blobs
    ids = {k:hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest() for k,b in blobs.items()}
    assert ids == {x.split()[3]:x.split()[2] for x in (A/'source-tree.txt').read_text().splitlines()}
    trial = inventory(T)
    assert len(trial)==57 and ''.join(f'{trial[k]}  {k}\n' for k in sorted(trial)) == (P/'CODE.sha256').read_text()
    pins = read(S/'openwave/m12_2/source_pins.json')
    assert pins == read(L/'04_inventory.stdout') and all(v in plan for v in pins.values())
    assert pins['primary'] == digest(P/'CODE.sha256') == adm['primary_pin'] == q['source_sha256']
    for k,b in blobs.items():
        if k.startswith('openwave/m12_2/src/'): assert b == (T/Path(k).name).read_bytes()
        if k.startswith('openwave/m12_2/protocol/'): assert b == (T/'protocol'/Path(k).name).read_bytes()
    table = blobs['openwave/m12_2/protocol/03_INPUTS.csv']
    header,*body = table.splitlines(True)
    driver = blobs['openwave/m12/replay.py']
    assert sha(table) in plan and len(body)==660
    for c in cases:
        b = header+b''.join(row for row in body if row.startswith(c.encode()+b','))
        old = 'D'+c[1]
        assert sha(b) in plan and b == (T/'inputs'/(c+'.csv')).read_bytes() == (T/'solver/openwave/m12'/(c+'.csv')).read_bytes()
        driver = driver.replace(old.encode(),c.encode()).replace(sha(blobs['openwave/m12/'+old+'.csv']).encode(),sha(b).encode())
    assert driver == (T/'solver/openwave/m12/replay.py').read_bytes()
    assert read(T/'variants/index.json') == read(R/'preflight.json')['variant_index']
    for k,v in read(T/'variants/index.json').items():
        clean = (T/'solver/openwave/m12/m12.py') if k=='clean' else T/'variants'/(k+'.py')
        traced = T/'variants'/(k+'_trace.py')
        assert digest(clean)==v['unobserved'] and digest(traced)==v['observed']
        assert [x for x in traced.read_text().splitlines() if not x.strip().startswith(('snapshot(','magnetic('))] == clean.read_text().splitlines()
    out.update(source_blobs=len(ids),trial_files=len(trial),note_anchors=anchors(note),plan_anchors=anchors(plan))
    assert out['note_anchors']>=25 and out['plan_anchors']==38
    for link in re.findall(r'\]\(([^)]+)\)',note):
        if '://' not in link: assert (note_path.parent/link.split('#')[0]).exists(),link

def transactions(q):
    account = {}
    for kind, folders in [('jobs',[R/'jobs',V/'jobs']), ('launchers',[L])]:
        for folder in folders:
            for p in sorted(folder.glob('*.json')):
                if p.stem.endswith('.start') or p.stem=='independent-anchor': continue
                m = read(p)
                start,end = (m[k if folder==L else k+'_utc'] for k in ('start','end'))
                assert 0 < m['seconds'] and iso(start) < iso(end) and m['exit_code']==0
                assert (folder/m['stderr']).stat().st_size==0
                if folder==L:
                    assert digest(p) == next(e['receipt_sha256'] for e in log if e['event']==p.stem+'_end')
                    for k in ('stderr','stdout'): assert digest(folder/m[k])==m[k+'_sha256']
                else:
                    assert not m['interrupted'] and (folder/m['stdout']).stat().st_size==m['stdout_bytes']
                    assert read(folder/(p.stem+'.start.json')).items() <= m.items()
                    parent = '07_collect' if folder==R/'jobs' else '09_assess'
                    outer = q['launchers'][parent]
                    assert iso(outer['start_utc']) < iso(start) < iso(end) < iso(outer['end_utc'])
                    text = (L/(parent+'.stdout')).read_text()
                    assert f'START {p.stem} {start}\n' in text and f"END {p.stem} {round(m['seconds'],3)} 0\n" in text
                account[p.stem] = dict(command=shlex.join(m['command']),exit=0,wall_s=m['seconds'],
                    metadata=str(p.relative_to(root)),log=str((folder/m['stdout']).relative_to(root)),
                    stderr=str((folder/m['stderr']).relative_to(root)),start_utc=start,end_utc=end,
                    cwd=m.get('cwd',str(P.relative_to(root))))
        assert account == q[kind],kind
        account.clear()
    ordered = list(q['jobs'].values())
    assert len(ordered)==10 and len(q['launchers'])==4
    assert all(iso(a['end_utc'])<iso(b['start_utc']) for a,b in zip(ordered,ordered[1:]))
    assert q['summary']['wall_total_s'] == math.fsum(j['wall_s'] for j in ordered)

def custody():
    history = read(A/'github.json')['conversation']
    for i, (name,key) in enumerate([('review861','review'),('reply861','comment')]):
        x = read(A/(name+'.json'))
        assert history[i]['body']==x[key]['body'] and x['body_sha256']==sha(history[i]['body'].encode())
        assert x['permalink'] in note
    assert history[2]['reviewState']=='APPROVED' and 'C4 and C5 stand unchanged' in history[2]['body']
    times = [iso(x['createdAt']) for x in history]+[iso(adm['merge_utc'])]+[iso(x['utc']) for x in log]
    assert len(log)==14 and all(i<j for i,j in zip(times,times[1:]))
    for i,x in enumerate(log): assert x['seq']==i and x['prior_log_sha256']==sha(b''.join(logs[:i]))
    assert sha(b''.join(logs))=='2d0ca59d503652b680d337e893ccf384060fb12a3f287b643fd92d60d24914e7'
    anchor, hand, result = read(L/'independent-anchor.json'),read(R/'handoff.json'),read(V/'analysis.json')
    assert anchor['access_log_sha256']==sha(b''.join(logs[:11]))
    assert anchor['handoff']==log[10]['handoff']==digest(R/'handoff.json')==q['handoff_sha256']==result['handoff_sha256']
    assert digest(V/'analysis.json')==log[-1]['analysis_sha256']==q['analysis_sha256']
    assert hand['seals']==log[10]['seals']==anchor['seals'] and hand['job_files']==inventory(R/'jobs')
    assert result['assets']==inventory(V,'analysis.json') and digest(R/'preflight.json')==hand['preflight_sha256']
    assert iso(hand['completed_utc']) < iso(log[10]['utc']) <= iso(anchor['utc']) < iso(log[11]['start'])
    for family,h in hand['seals'].items():
        f=R/(family+'.json')
        assert digest(f)==h and read(f)['assets']==inventory(R/'raw'/family)
        assert iso(q['jobs'][family+'_C5']['end_utc']) < iso(read(f)['created_utc']) < iso(hand['completed_utc'])
    assert iso(result['completed_utc']) < iso(log[-1]['utc']) < iso(q['written'])
    pre, env = read(R/'preflight.json'),read(A/'environment.json')
    assert digest(A/'environment.json')==log[1]['environment_sha256'] and digest(A/'acceptance.json')==log[1]['acceptance_sha256']
    assert q['task']=='M12.2' and q['package']==adm['solver'] and q['machine']=='laptop'
    assert all(env[k]==pre['environment'][k]==q['versions'][k] for k in ('python','numpy'))
    assert env['threads']==pre['environment']['library_threads'] and set(env['threads'].values())=={'1'}
    assert env['machine']=='x86_64' and env['byteorder']=='little' and set(env['libs'].values())=={'accelerate'}
    assert verdict['cases']==q['cases']=={k:['PASS',[]] for k in cases} and verdict['phase']==q['verdict']=='PASS'
    checks=(R/'jobs/decisions.stdout').read_text()
    assert sum(ast.literal_eval(checks.split('Checks: ')[1].split(' Total:')[0]).values())==699
    assert 'Total: 699' in checks and '34 / 34' in (R/'jobs/decision_mutations.stdout').read_text()
    assert all(sha((root/k).read_bytes())==v for k,v in read(Path(__file__).with_name('reader_probes.json'))['reader_sha256'].items())
    out.update(log_events=len(log),inner_jobs=len(q['jobs']),launchers=len(q['launchers']),anchor_utc=anchor['utc'])

def scalar(x):
    return complex(x['real'],x['imag']) if type(x)==dict else x
def leaf(m): return m['field']+'['+','.join(map(str,m['index']))+']'
def coverage():
    mapped, rows = {},[]
    for c in cases:
        e = read(V/('eigen_'+c+'.json'))
        assert e['summary']==q['per_case'][c] and e['quadrature_nodes']==8 and e['error_convention']==q['comparison']
        assert not e['issues'] and len(e['files'])==16
        for path,f in sorted(e['files'].items()):
            file = R/'raw'/path
            assert digest(file)==f['sha256'] and not f['missing_comparisons'] and not f['issues'] and f['status']=='compared'
            assert all(f['exact_checks'].values())
            with np.load(file,allow_pickle=False) as data:
                assert len(data.files)==len(f['fields']) and set(data.files)==set(f['fields'])
                nums,texts,zeros = 0,0,0
                for k,field in f['fields'].items():
                    x=data[k]
                    assert (list(x.shape),x.dtype.str,x.size)==(field['shape'],field['dtype'],field['elements'])
                    if x.dtype.kind=='U':
                        texts+=x.size
                        assert field['text_mismatches']==0
                        continue
                    assert np.isfinite(x).all()
                    nums+=x.size
                    zeros+=field['fresh_zeros']
                    assert field['nonzero_at_zero']==field['quotient_overflows']==0
                    for kind in ('max_absolute','max_relative'):
                        peak=field[kind]
                        saved,fresh = scalar(peak['saved']),scalar(peak['fresh'])
                        assert x[tuple(peak['index'])]==saved and peak['field']==k
                        dev=abs(saved-fresh)
                        if kind=='max_relative' and fresh: dev/=abs(fresh)
                        assert math.isclose(dev,peak['value'],rel_tol=1e-15,abs_tol=0)
                if 'trace_E' in data:
                    assert data['stages'].tolist()==['entry',*'PBXYZSZYXBP']
                    for k in ('z','A','E'): assert data['trace_'+k][-1].tobytes()==data[k][1].tobytes()
                if 'B_before' in data:
                    assert data['B_before'].tobytes()==data['trace_E'][[1,9]].tobytes()
                    assert data['B_after'].tobytes()==data['trace_E'][[2,10]].tobytes()
            a,b = f['max_absolute'],f['max_relative']
            for kind in ('max_absolute','max_relative'):
                assert f[kind]==max((t[kind] for t in f['fields'].values() if kind in t),key=lambda m:m['value'])
            n=len(f['fields'])
            mapped[path]=dict(leaves=nums+texts,arrays=n,numeric=nums,text=texts,zero_denominators=zeros,
                max_absolute=a['value'],absolute_leaf=leaf(a),max_rel_diff=b['value'],leaf=leaf(b),
                saved_at_relative=b['saved'],fresh_at_relative=b['fresh'],sha256=f['sha256'])
            rows.append(list(map(str,[path,n,nums+texts,nums,texts,a['value'],leaf(a),b['value'],leaf(b),f['sha256']])))
    assert mapped==q['comparator'] and set(mapped)=={str(p.relative_to(R/'raw')) for p in (R/'raw').rglob('*.npz')}
    assert rows==list(csv.reader((D/'m12_2_files.csv').read_text().splitlines()))[1:]
    totals={k:sum(v[k] for v in mapped.values()) for k in ('leaves','arrays','numeric','text')}
    assert q['summary']==dict(jobs=10,exit_nonzero=[],no_end_line=[],wall_total_s=q['summary']['wall_total_s'],
        files_compared=len(mapped),arrays=totals['arrays'],elements=totals['leaves'],missing=[])
    assert (len(mapped),totals['arrays'],totals['leaves'])==(32,474,982308)
    m=max(mapped,key=lambda k:mapped[k]['max_rel_diff'])
    top=mapped[m]
    assert m=='candidate/C5/C_m24.npz' and top['leaf']=='E[17,0,4,2,1]'
    assert format(top['max_rel_diff'],'.5e')=='3.65671e-10' and format(top['fresh_at_relative'],'.3e')=='-1.426e-06'
    assert format(abs(top['saved_at_relative']-top['fresh_at_relative']),'.2e')=='5.21e-16'
    assert [format(q['per_case'][c]['max_absolute']['value'],'.6e') for c in cases]==['3.428825e-15','4.345343e-15']
    out.update(npz=len(mapped),**totals,relative_peak_file=m,relative_peak=top['max_rel_diff'],relative_leaf=top['leaf'])

bounds = [3e-12]*4+[3e-11,3e-12,2e-11,2e-11,1e-11]
criteria = ['< '+f'{b:g}' for b in bounds]+['> 0','> 0','< 2e-13','> 1e-2']+['> 1e-3']*3+['> 1e-6']*3+[
    '< 3e-13','< 2e-11','< 1e-11','< 2e-11','> 1e-6','> 1e-7','> 1e-7','< 3e-12','< 3e-12',
    '> 1e-7','> 1e-7','> 1e-7','> 1e-8','> 1e-7','< 3e-11']
def rows_for(c):
    get=lambda name:read(V/(c+'_'+name+'.json'))
    s,d,w = map(get,['summary','diagnostics','witnesses'])
    assert len(s['receipts'])==22 and all(v is True for v in s['receipts'].values())
    tests=get('numeric_tests')['edits']
    assert tests==list(map(json.loads,(V/(c+'_edits.jsonl')).read_text().splitlines())) and len(tests)==40
    assert {(t['m'],t['stage_index']) for t in tests if 'stage_index' in t}=={(int(m),i) for m in levels for i in range(1,12)}
    assert all(t['demonstrated'] and all(x['before']['value']<x['limit']<=x['after']['value'] for x in t['metrics'].values()) for t in tests)
    checks=[v for group in get('storage_tests').values() for v in group.values()]
    assert len(checks)==20 and all(t['detected'] and t['expected']==t['observed'] for t in checks)
    records=[d['levels'][m] for m in levels]
    for m,lev in zip(levels,records):
        assert {k:v['value'] for k,v in lev['readouts'].items()} | {'snapshots':lev['ordinary']['counts']} == s['levels'][m]
        assert s['levels'][m]['snapshots']=={k:int(m)+1 for k in ['C','R12','R16','gauge']}
    high=lambda k:max(lev['readouts'][k]['value'] for lev in records)
    values=list(map(high,'first stages b1 b2 track reverse gauge gauss norm'.split()))
    pk=max((lev['readouts']['track'] for lev in records),key=lambda p:p['value'])
    assert (pk['m'],pk['n'],pk['xyz'],pk['component'])==(24,24,*{'C4':([3,4,5],'z0'),'C5':([4,1,6],'z1')}[c])
    el=d['eligibility']
    elig={k+'0':el['initial'][k] for k in 'HN'}
    elig.update({k:min(x['value'] for x in v) for k,v in el['applicable_peaks'].items()})
    elig.update({k:v['value'] for k,v in el['maxima'].items()})
    assert elig==s['eligibility']
    values += [elig[k] for k in 'H0 N0 gauss0 amplitude gauge_gradient flux force p_shift axis_kick matter_change reference_gap reference_gauss reference_norm'.split()]+[high('gauge0')]
    f=s['faults']
    coarse,controls=records[0],d['faults']
    for k in ('B','X','Y','Z','P','S2'):
        assert f[k]['gap']==controls[k]['specified_gap']['value']
        if k in 'BXYZ': assert f[k]['residual']==controls[k]['signed_test']['residual']['peak']['value']
    bs=controls['BS']
    for k in ('b1','b2'):
        assert f['BS'][k+'_gap']==bs['trace']['impulses'][k]['gap']['peak']['value']
        assert f['BS'][k+'_residual']==bs[k]['residual']['peak']['value']
    assert f['BS']['endpoint']==bs['against_clean']['peak']['value'] and f['BS']['reference']==bs['against_reference']['peak']['value']
    brief=read(root/'checks/record.json')['cases'][c]
    assert brief['eligibility']==elig and brief['faults']==f and brief['peak']['track']==pk
    out[c]=dict(track=pk['value'],xyz=pk['xyz'],component=pk['component'],coarse_B1_increment=coarse['trace']['impulses']['b1']['increment']['peak']['value'],
        coarse_BS2_increment=bs['trace']['impulses']['b2']['increment']['peak']['value'],BS2_error=f['BS']['b2_gap'],
        axis_gap_components=[controls[k]['specified_gap']['component'] for k in 'XYZ'],
        summary_has_endpoints='endpoints' in brief,numeric_probes=len(tests),storage_probes=len(checks))
    values += [f['B']['gap']]+[f['BS'][k] for k in ['b1_gap','b2_gap','endpoint','reference']]+[f[k]['gap'] for k in ('X','Y','Z','S2','P')]
    values += [max(v for x in f.values() for k,v in x.items() if k.endswith('residual'))]
    assert d['faults']['BS']['stage_test_rejects'] and d['faults']['BS']['ordinary_insensitivity']
    assert format(w['coarse_step_gauss']['B']['abs'],'.2e')=={'C4':'2.50e-16','C5':'3.47e-16'}[c]
    for arm,pair in {'B':[-1,-1],'BS':[.5,1.5],'C':[1,1]}.items():
        assert [round(v,1) for v in w['6']['magnetic'][arm]['normalized']]==pair
    ref=d['refinement']
    assert not ref['sensitive_to_implementation'] and not any(ref['decision_changed'].values())
    refinements=[]
    for arm in ['C','R12']:
        snapshots=[lev['ordinary']['snapshots'] for lev in records]
        E=[abs(l[-1]['states'][arm]['H']/l[0]['states'][arm]['H']-1) for l in snapshots]
        assert E==[ref[arm]['energy'][m]['value'] for m in levels]
        state=[ref[arm]['state_diff'][m]['peak']['value'] for m in levels[:2]]
        ratios=[]
        for key,x,y in [('energy_6_12',*E[:2]),('energy_12_24',*E[1:]),('state_6_12',*state)]:
            assert y>1e-11 and 3.5<=x/y<=4.5 and ref[arm]['pairs'][key]==dict(x=x,y=y,floor=1e-11,ratio=x/y,decision='PASS')
            ratios.append(x/y)
        refinements.append([c+' '+arm,*map(f7,E+state),*(format(v,'.8g') for v in ratios)])
    ends=[]
    for m,l in zip(levels,snapshots):
        gap=l[-1]['candidate_gap']['peak']['value']
        de=ref['C']['energy'][m]['value']-ref['R12']['energy'][m]['value']
        assert de==ref['endpoints'][m]['e_C_minus_e_R12'] and gap==ref['endpoints'][m]['candidate_gap']['peak']['value']
        ends.append([c,m,f7(gap),f7(de)])
    for val,bound in zip(values,criteria,strict=True):
        assert val<float(bound[2:]) if bound[0]=='<' else val>float(bound[2:])
    return list(map(f7,values)),refinements,ends

def f7(x): return format(x,'.7g')
def tables(text):
    rows=[[v.strip() for v in x.strip('|').split('|')] for x in text.splitlines() if x.startswith('| ')]
    numbers=[r for r in rows if len(r)==4 and (r[-1].startswith(('<','>')) or r[0] in cases)]
    results=[r for r in numbers if r[0] not in cases]
    assert [r[-1] for r in results]==criteria
    assert [r[1:3] for r in results]==[list(pair) for pair in zip(v4,v5,strict=True)]
    assert [r for r in rows if len(r)==9 and r[0][:2] in cases]==f4+f5
    assert [r for r in numbers if r[0] in cases]==e4+e5
    out.update(rounded_cells=2*len(results)+8*len(f4+f5)+2*len(e4+e5),bounds=len(criteria))

v4,f4,e4=rows_for('C4')
v5,f5,e5=rows_for('C5')
reject('removed first P disclosure',disclosure,note.replace('The first P was observed.',''))
reject('moved equation anchor',anchors,note.replace('#L17-L42','#L18-L42'))
reject('wrong displayed measurement',tables,note.replace(v4[0],'0',1))
reject('relaxed first limit',tables,note.replace('< 3e-12','< 3e-11',1))
reject('wrong endpoint sign',tables,note.replace(e4[0][-1],e4[0][-1].lstrip('-'),1))
for group,key,field in [('jobs','candidate_C4','command'),('launchers','07_collect','start_utc')]:
    altered=json.loads(json.dumps(q))
    altered[group][key][field]='2001-01-01T00:00:00Z'
    reject('tampered '+key+' '+field,transactions,altered)
disclosure(note)
sources()
transactions(q)
custody()
coverage()
tables(note)
print(json.dumps(dict(out,negative_copies_rejected=negative,scope='Offline record checks only. No trajectory executed.'),indent=2))
