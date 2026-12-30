"""M12.2 offline custody and evidence reader. No execution of archived solver or reader code.
Use at the root of this specific record. Optional SHA256SUMS covers the whole delivery.
"""
from pathlib import Path
import collections, sys, json, hashlib, csv, re, io, math, datetime

ROOT=Path(__file__).resolve().parent
P=ROOT/'work/m12-primary'
LOG=ROOT/'logs'
A=ROOT/'admission'
R=P/'record'; D=P/'analysis'
EXPECTED={'merge':'5e5c23d4d697e767cf010f5477dbec1f5c84fae6','head':'815a017bcbf42056bcbfe665ddf2dd59bcfac666',
   'original':'fa8156a285391345003bdddf9d02bd2019c90975','solver':'34e981366ec986c23cc4b737028957258147e8a0',
   'solver_sha256':'03e3c3e3960c145cf9680c9c591ec9220e4a1c80fbdaca44fb6fb20b048bd75b',
   'plan_sha256':'d79e2d72858bf2ad94103c10e50ce73a8cb65bc7e6cde942e82221747bf98e1b',
   'primary_pin':'5389b8af43bfd014cf79e4684c3630b62d93ecaf8551b9068ee8810278b35c3c'}
HAND='1f9bdaf18406224748071138f94a84106d29ced4ed63f31711ad8fc2b7fe7bf3'
REVIEW='0f5084bc8828a19b28b6d56c8eae047891a81915398985a019252c43091c518a'
CHAIN='2d0ca59d503652b680d337e893ccf384060fb12a3f287b643fd92d60d24914e7'
def require(ok,msg):
    if not ok:raise ValueError(msg)
def sha(b):return hashlib.sha256(b).hexdigest()
def digest(p):
    require(p.is_file() and not p.is_symlink(),'file '+p.name)
    return sha(p.read_bytes())
def unique(items):
    o=dict(items);require(len(o)==len(items),'duplicate key');return o
def read(p):return json.loads(p.read_bytes(),object_pairs_hook=unique,parse_constant=lambda k:require(False,k))
def iso(s):return datetime.datetime.fromisoformat(s.replace('Z','+00:00'))
def inventory(d,skip=()):
    files={}
    for p in sorted(d.rglob('*')):
        require(not p.is_symlink(),'symlink '+p.name)
        name=p.relative_to(d).as_posix()
        if p.is_file() and name not in skip:files[name]=digest(p)
    return files
def manifest(d):return ''.join(v+'  '+k+'\n' for k,v in sorted(d.items())).encode('utf-8')
def registration():
    a=read(A/'acceptance.json');reply=read(A/'reply861.json');gh=read(A/'github.json')
    require(all(a[k]==v for k,v in EXPECTED.items()),'registration')
    require(gh['state']=='merged' and gh['number']==861 and gh['head']==a['head'] and gh['base']=='main','merged')
    require(gh['conversation'][0]['reviewState']=='COMMENTED' and gh['conversation'][2]['reviewState']=='APPROVED'
      and gh['conversation'][2]['author']=='xrodz' and gh['conversation'][1]['body']==reply['comment']['body'],'reviews')
    require(sha(reply['comment']['body'].encode())=='8b656f7e3d64067ddab6be95d0238457d2fd94b668f8407ef984a8c3bb4579aa','reply')
    require(a['ref_checks']['public_tag']==a['solver']+'\trefs/tags/openwave-m12-2-registration'
      and a['ref_checks']['main']==a['merge']+'\trefs/heads/main' and a['approved_page_identical'],'refs')
    require(digest(A/'m12_2_task_details.md')==a['plan_sha256'] and (P/'OPENWAVE_COMMIT').read_text()==a['merge']+'\n','plan')
    require(digest(A/'disclosure.md')=='7a565b3bcb043cb639dbc36cd5fbfba866915ee9abd07bdee03643c3e44a4918'
        and 'M12.2 REGISTERED' in (A/'m12_roadmap.md').read_text(),'disclosure')
    b=b'';log=[]
    seq=['01_registration','02_verified','03_source','04_inventory_start','04_inventory_end','05_prepare_start',
         '05_prepare_end','06_staged','07_collect_start','07_collect_end','08_handoff_before_comparison',
         '09_assess_start','09_assess_end','10_preserved']
    anchor=read(LOG/'independent-anchor.json')
    for i,line in enumerate((LOG/'access.jsonl').read_bytes().splitlines(keepends=True)):
        x=json.loads(line,object_pairs_hook=unique)
        require(x['seq']==i and x['prior_log_sha256']==sha(b) and x['event']==seq[i],'log chain')
        require(iso(x['utc'])>iso(log[-1]['utc'] if i else a['merge_utc']),'time')
        b+=line;log.append(x)
        if i==10:require(sha(b)==anchor['access_log_sha256'] and x['handoff']==anchor['handoff']==HAND,'precomparison anchor')
    require(len(log)==14 and sha(b)==CHAIN and log[0]['first_P_seen'] and log[0]['preserved_cases']==['C4','C5'],'anchor')
    require(iso(log[10]['utc'])<=iso(anchor['utc'])<iso(log[11]['utc']),'anchor timing')
    require(digest(A/'acceptance.json')==log[1]['acceptance_sha256'] and digest(A/'environment.json')==log[1]['environment_sha256'],'precheck')
    require(digest(A/'source.json')==log[2]['source_sha256'],'source archive inventory')
    require(digest(P/'CODE.sha256')==a['primary_pin'] and manifest(inventory(P/'trial'))==(P/'CODE.sha256').read_bytes(),'trial')
    require(digest(P/'trial/solver/openwave/m12/m12.py')==a['solver_sha256'],'solver')
    for i in [3,5,8,11]:
        name=seq[i].removesuffix('_start');p=LOG/(name+'.json');j=read(p)
        require(digest(p)==log[i+1]['receipt_sha256'] and j['exit_code']==0 and j['seconds']>0,'launcher')
        require(all(digest(LOG/j[k])==j[k+'_sha256'] for k in ('stdout','stderr')),'launcher logs')
    return a,log,anchor

def authenticate():
    a,log,anchor=registration()
    require(digest(R/'handoff.json')==HAND and digest(D/'analysis.json')==REVIEW,'pinned handoff and review')
    h=read(R/'handoff.json');o=read(D/'analysis.json');v=read(D/'verdict.json')
    require(o['handoff_sha256']==v['handoff_sha256']==HAND and
            o['source_manifest_sha256']==h['source_manifest_sha256']==v['source_manifest_sha256']==a['primary_pin'],'common pins')
    require(o['assets']==inventory(D,('analysis.json',)) and h['job_files']==inventory(R/'jobs'),'analysis and upstream jobs')
    require(digest(R/'preflight.json')==h['preflight_sha256'] and anchor['seals']==h['seals'],'handoff body')
    pre=read(R/'preflight.json')
    require(pre['accepted_at']==a['merge'] and pre['phase']=='primary' and pre['source_files']==57 and pre['task_id']=='M12.2','preflight')
    require(v['rule_sha256']==digest(P/'trial/protocol/05_VERDICT.py')==pre['rules_sha256'],'rules')
    require(pre['environment']['python']=='3.12.16' and pre['environment']['numpy']=='2.3.5' and
            set(pre['environment']['library_threads'].values())=={'1'},'numerics')
    require(set(p.name for p in R.iterdir())=={'jobs','preflight.json','raw','candidate.json','reference.json','handoff.json'},'record')
    for family in ['candidate','reference']:
        f=R/(family+'.json');m=read(f)
        require(digest(f)==h['seals'][family] and m['assets']==inventory(R/'raw'/family),'sealed '+family)
        require(iso(m['created_utc'])<=iso(h['completed_utc'])<iso(anchor['utc']),'seal chronology')
        for c in ('C4','C5'):
            require(m['reports'][c]==read(R/'jobs'/(family+'_'+c+'.stdout')),'producer receipt')
            require(digest(P/'trial/inputs'/(c+'.csv'))==m['reports'][c]['input_sha256']==read(D/(c+'_summary.json'))['pin'],'input')
    q=read(ROOT/'research/data/m12_2_receipt.json')
    require(q['task']=='M12.2' and q['base']==a['merge'] and q['package']==a['solver'] and q['cases']==v['cases']
        and q['verdict']==v['phase'] and len(q['jobs'])==10 and len(q['launchers'])==4,'receipt')
    for k,j in q['jobs'].items():
        meta=read(ROOT/j['metadata'])
        require(meta['exit_code']==j['exit']==0 and not meta['interrupted'] and j['wall_s']==meta['seconds'] and
           (ROOT/j['stderr']).stat().st_size==0 and (ROOT/j['log']).stat().st_size==meta['stdout_bytes'],'receipt '+k)
        if k in ('reader','eigen_C4','eigen_C5'):require(iso(j['start_utc'])>iso(anchor['utc']),'late comparison')
    require('Total: 699' in (R/'jobs/decisions.stdout').read_text() and
        '34 / 34' in (R/'jobs/decision_mutations.stdout').read_text(),'scalar tests')
    return v,pre,q,log

def verify_case(tag,q):
    fetch=lambda kind:read(D/(tag+'_'+kind+'.json'))
    data=fetch('diagnostics');row=fetch('summary');e=read(D/('eigen_'+tag+'.json'))
    t=fetch('numeric_tests');st=fetch('storage_tests');w=fetch('witnesses');integrity=fetch('integrity')
    require(len(row['receipts'])==22 and all(x is True for x in row['receipts'].values()),'receipts')
    require([json.loads(r) for r in (D/(tag+'_edits.jsonl')).read_text().splitlines()]==t['edits'],'edit log')
    require(len(t['edits'])==40 and collections.Counter(a['receipt'] for a in t['edits'])==t['expected_counts'],'edit count')
    require(all(a['status']=='DEMONSTRATED' and a['demonstrated'] and a['other_arrays_unchanged'] and
       a['signed_change_verified'] and not a['unexpected_changes'] for a in t['edits']),'edit responses')
    require({(a['m'],a['stage_index']) for a in t['edits'] if 'stage_index' in a}==
        {(m,i) for m in (6,12,24) for i in range(1,12)},'stage challenge coverage')
    require(len(st['files'])==6 and len(st['structure'])==14 and all(y['detected'] for group in st.values() for y in group.values()),'integrity challenges')
    require(len(integrity)==16 and sum(x.get('trace_equal') is True for x in integrity.values())>=10,'trace equality')
    require(len(e['files'])==16 and e['summary']['arrays_compared']==237 and e['summary']['all_counts_match']
        and not e['issues'] and not e['observation_index']['missed_bounds'] and not e['observation_index']['unavailable'],'eigen')
    for name,r in e['files'].items():
        x=q['comparator'][name];rel=r['max_relative'];count=r['counts']
        require(x['leaves']==count['elements_compared']==count['elements_expected'] and x['max_rel_diff']==rel['value']
           and x['leaf']==rel['field']+'['+','.join(map(str,rel['index']))+']' and x['max_absolute']==r['max_absolute']['value'],'location')
        require(not r['missing_comparisons'] and not r['issues'] and r['sha256']==digest(R/'raw'/name)==x['sha256'],'eigen asset')
    require(not data['refinement']['sensitive_to_implementation'],'reference context')
    for m in ('6','12','24'):
        for k,r in data['levels'][m]['readouts'].items():require(row['levels'][m][k]==r['value'],'summary '+tag+' '+m+' '+k)
    peaks={k:max((data['levels'][m]['readouts'][k] for m in ('6','12','24')),key=lambda x:x['value']) for k in
       ('track','first','stages','b1','b2','reverse','gauge','gauge0','gauss','norm')}
    ref=data['refinement']
    ratios={k:{n:r['ratio'] for n,r in ref[k]['pairs'].items()} for k in ('C','R12')}
    require(all(3.5<=r<=4.5 for p in ratios.values() for r in p.values()),'refinement')
    return dict(verdict=q['cases'][tag][0],peak=peaks,eligibility=row['eligibility'],faults=row['faults'],
       energy_vs_resolution={k:[ref[k]['energy'][m]['value'] for m in ['6','12','24']] for k in ratios},
       state_difference={k:[ref[k]['state_diff'][m]['peak']['value'] for m in ['6','12']] for k in ratios},
       ratios=ratios,decision_changes=ref['decision_changed'],coarse_gauss=w['coarse_step_gauss'],
       work={k:v['normalized'] for k,v in w['6']['magnetic'].items()},diagnostic=e['summary'],
       trace_probes=33,reader_edits=len(t['edits']),integrity_probes=20)

def results():
    v,pre,q,log=authenticate()
    cases={c:verify_case(c,q) for c in ('C4','C5')}
    require(sum(o['leaves'] for o in q['comparator'].values())==982308 and len(q['comparator'])==32,'comparator')
    require(v['scope']=='primary' and v['phase']=='PASS' and v['cases']=={k:['PASS',[]] for k in cases},'recorded result')
    return dict(task='M12.2',phase=v['phase'],cases=cases,registered=EXPECTED,started_utc=log[8]['utc'],
        finished_utc=log[-1]['utc'],handoff=HAND,analysis=REVIEW,access_log_sha256=CHAIN,disclosed_first_P=True,
        collection_commands=1,assessment_commands=1,observations=982308,arrays=474,npz_files=32,missing=0,
        stage_reader_challenges=66,all_numeric_reader_challenges=80,storage_challenges=40,mutants=14,scalar_tests=699,rule_mutations=34,
        scope='Numerical evidence and chain of custody only. Independent review is recorded separately.')
if __name__=='__main__':
    out=results()
    if (ROOT/'SHA256SUMS').exists():
        require(manifest(inventory(ROOT,('SHA256SUMS',)))==(ROOT/'SHA256SUMS').read_bytes(),'delivery manifest')
    if (ROOT/'checks/record.json').exists():require(out==read(ROOT/'checks/record.json'),'result record')
    if sys.argv[1:]==['--json']:print(json.dumps(out,indent=2,sort_keys=True,allow_nan=False))
    else:print('REGISTRATION AND CUSTODY OK. C4 and C5 numerical record:',out['phase'],len(out['cases']),'cases,',out['arrays'],'arrays.')
