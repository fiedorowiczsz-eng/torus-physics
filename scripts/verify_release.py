#!/usr/bin/env python3
"""Offline verification of the graph, Lean source inventory, evidence and published files."""
from __future__ import annotations
import argparse
from datetime import date
from collections import Counter
import hashlib
from html import escape
from html.parser import HTMLParser
import json
import os
from pathlib import Path
import re
import subprocess
from urllib.parse import unquote, urljoin, urlsplit
from xml.etree import ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
SITE = "https://torusphysics.com/"
REPO = "https://github.com/fiedorowiczsz-eng/torus-physics"
BASE = "88cea4584567f2ce8b659b8b6ecd62e1978878d8"
VERSION = "2.6.0"
SPEC = "80e6231573f7f4ceab64896d3b6632e0df3a6e01737558ef469eb36825761a3f"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
# Hash canonical semantic content from the previous commit independently of the manifest.
OLD_ENTRIES = "001dddbba34852ac5b061647d461af1c9b89c4b1d46223a45c0e5d0e68f69b09"
OLD_NODES = "2e3d8922d52a192c6675233ed93a64248d1b04aefd0fe15e9b253f72736dbd14"
OLD_BINDINGS = "0c758fcfb5ca3104729c964d4540d515c7cd74a919c6350bc670d043cd6edf95"
MODULES = {
    "TorusPhysics.Branch3_EmergentPhysics.PrimordialReconstruction": (13,5),
    "TorusPhysics.Branch3_EmergentPhysics.PrimordialGeneration": (44,5),
    "TorusPhysics.Branch2_CarryCollision.PastenFibre": (6,4),
    "TorusPhysics.Branch2_CarryCollision.ConditionalComparisons": (16,7),
}
DUMP_PATH = "lean4/narzedzia/graf-aktualny-lean.json"
NODE_FIELDS = """id row col cols pas status autorska_klasa tytul_en tytul_pl podtytul_en
    podtytul_pl silnik_en silnik_pl intuicja_en intuicja_pl twierdzenia""".split()
EDGE_FIELDS = """id z do typ relacja bidirectional autorska_klasa etykieta_en etykieta_pl
    opis_en opis_pl intuicja_en intuicja_pl mech_en mech_pl twierdzenie plik linia
    axioms wypowiedz kod_dowodu""".split()

def require(ok, why):
    if not ok:
        raise ValueError(why)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def canonical(value):
    return hashlib.sha256(json.dumps(value,ensure_ascii=False,sort_keys=True,separators=(",",":")).encode()).hexdigest()

def read(path):
    return json.loads(path.read_bytes())

def safe(root, rel):
    path=root/rel
    require(not Path(rel).is_absolute() and ".." not in Path(rel).parts
            and root.resolve() in path.resolve().parents and path.is_file()
            and not path.is_symlink(), "Invalid file "+str(rel))
    return path

def manifest(root):
    text=(root/"MANIFEST_SHA256.txt").read_text()
    pairs=re.findall(r"^([0-9a-f]{64})  (.+)$",text,re.M)
    listed={n:h for h,n in pairs}
    require(listed and len(listed)==len(pairs) and VERSION in text.splitlines()[0],"Manifest header or duplicates")
    ignored={".git",".lake",".venv","__pycache__",".pytest_cache",".wrangler","node_modules",".ruff_cache"}
    if (root/".git").exists():
        files=set(subprocess.check_output(["git","-c","core.quotepath=false","ls-files","-z"],cwd=root).decode().split("\0"))-{""}
        # In a checkout, only the published inventory is authoritative.
    else:
        files=set()
        for parent,folders,names in os.walk(root):
            folders[:]=[d for d in folders if d not in ignored]
            for f in names:
                if f not in {".DS_Store"} and not f.endswith(".pyc"):
                    files.add((Path(parent)/f).relative_to(root).as_posix())
    expected=files-{"MANIFEST_SHA256.txt"}
    require(set(listed)==expected,"Manifest inventory "+repr(sorted(expected^set(listed))[:6]))
    for name,h in listed.items():
        path=safe(root,name)
        require(sha(path)==h,"Manifest mismatch "+name)
        require(path.suffix.lower() not in {".sqlite",".db",".zip",".bundle",".pem",".key"}
                and not any(p.startswith(".env") for p in path.parts),"Private artifact "+name)
        raw=path.read_bytes()
        require(not re.search(rb"/(?:Users|home)/[^\s/\"\']+/",raw)
                and b"file"+b":///" not in raw and b".t3/"+b"scratch/" not in raw,"Absolute private path "+name)
    tree="\n".join(f"{sha(p)}  {p.relative_to(root).as_posix()}" for d in ("TorusPhysics","LekcjaModulo")
                   for p in sorted((root/"lean4"/d).rglob("*.lean")))
    require("WAVE1_LEAN_SOURCE_TREE_SHA256="+hashlib.sha256(tree.encode()).hexdigest() in text,"Lean tree hash")
    hand=re.search(r"^WAVE2_FULL_BOOK_MANUSCRIPT_SHA256=([0-9a-f]{64})$",text,re.M)
    require(hand and hand[1] in (root/"README.md").read_text(),"Manuscript commitment")
    return len(listed)

def stable_graph(g):
    edges=g["krawedzie"]
    nodes=g["wezly"]
    labels=sorted([r[k] for k in ("id","z","do","typ","relacja","twierdzenie")] for r in edges)
    require(canonical(labels)==OLD_BINDINGS,"Original edge binding changed")
    require(canonical(sorted(x["id"] for x in nodes))==OLD_NODES,"Original node changed")
    row=next(k for k in edges if k["id"]=="E140")
    require(row["wypowiedz"].count("canonicalWedge")>=2,"E140 signature")
    for lang,marker in (("en","wedge"),("pl","klin")):
        for stem in ("etykieta","opis","intuicja","mech"):
            value=row[stem+"_"+lang].lower()
            require(marker in value and ("complex" in value or "zespol" in value),"E140 "+stem+" "+lang)
    for k in ("mech_en","mech_pl"):
        require("Ω ≠ 0" in row[k],"E140 positivity")
    return True

def dashboard(text,g,brief):
    def data(name):
        m=re.search(r'<script id="'+name+r'" type="application/json">(.*?)</script>',text,re.S)
        require(m,"Missing dashboard data "+name)
        return json.loads(m[1])
    payload=data("torusDataJson")
    for k in ("statystyki","release","pasy"):
        require(g[k]==payload[k],"Dashboard "+k)
    for key,fields in (("wezly",NODE_FIELDS),("krawedzie",EDGE_FIELDS)):
        require(payload[key]==[{k:r[k] for k in fields if k in r} for r in g[key]],"Dashboard "+key)
    require(data("torusAiMdJson").strip()==brief.strip(),"Stale embedded briefing")

def statistics(g,d):
    r=g["release"]
    st=g["statystyki"]
    require(r["version"]==VERSION and r["previous_commit"]==BASE,"Release identifier")
    require(len(d["moduly"])==st["liczba_modulow_lean"]==98,"Module count")
    require(len(d["moduly_zewnetrzne"])==st["liczba_modulow_zewnetrznych"]==4,"External modules")
    require(st["liczba_stalych_lean"]==len(d["twierdzenia"])==2890,"Authored declarations")
    require(st["liczba_twierdzen_lean"]==sum(t["rodzaj"]=="twierdzenie" for t in d["twierdzenia"])==2104,"Theorem count")
    require(st["liczba_wezlow"]==len(g["wezly"])==79 and len(g["krawedzie"])==st["liczba_krawedzi"]==158,"Graph counts")
    require(st["krawedzie_udowodnione_lean"]==len(g["krawedzie"]),"Proof coverage")
    require(st["rozklad_relacji"]==Counter(k["relacja"] for k in g["krawedzie"]),"Relation counts")
    require(r["branch_modules"]==sum(m.startswith("TorusPhysics.Branch") for m in d["moduly"]),"Branch count")

def verify_index(g,d,idx):
    entries=d["twierdzenia"]+d["zewnetrzne_twierdzenia"]
    by_name={q["nazwa"]:q for q in entries}
    require(len(by_name)==len(entries)==g["release"]["declarations"]==3049,"Declaration count")
    old={n:e for n,e in by_name.items() if e["modul"] not in MODULES}
    require(len(old)==2940 and canonical(old)==OLD_ENTRIES,"Previous Lean entries changed")
    lines={e["twierdzenie"]:e["linia"] for e in g["proof_catalog"]}
    require(idx["version"]==VERSION,"Index version")
    records=idx["declarations"]
    require([r["name"] for r in records]==sorted(by_name),"Index names")
    columns=("name","module","line","kind","type","axioms")
    require(g["declaration_index"]==[[r[k] for k in columns] for r in records],"MCP declaration index")
    for r in records:
        n=r["name"]
        q=by_name[n]
        start=q.get("linia_lean") or None
        deps=sorted((set(q["stale_wypowiedzi"]+q["stale_dowodu"])&by_name.keys())-{n})
        require(set(q["axioms"])<=ALLOWED,"Unknown axiom "+n)
        require(r==dict(name=n,module=q["modul"],line=lines.get(n,start),lean_range_start=start,
                        kind=q["rodzaj"],type=q["wypowiedz"],axioms=q["axioms"],dependencies=deps),
                "Stale declaration "+n)
    return {r["name"]:r for r in records}

def verify_row(row,entry,lines):
    name=row["twierdzenie"]
    require(name==entry["name"] and row["modul"]==entry["module"] and row["rodzaj"]==entry["kind"]
            and row["wypowiedz"]==entry["type"] and row["axioms"]==entry["axioms"]
            and row["dependencies"]==entry["dependencies"],"Catalogue type "+name)
    start=row["linia"]-1
    require(0<=start<len(lines) and 0<=start+1-entry["lean_range_start"]<=15 and start+1==entry["line"],"Catalogue line "+name)
    kind="(?:lemma|theorem)" if entry["kind"]=="twierdzenie" else "(?:def|abbrev)"
    require(re.match(r"^(?:noncomputable )?"+kind+" "+re.escape(name.split(".")[-1])+r"(?=\s|$)", lines[start]),
            "Catalogue declaration "+name)
    end=start+1
    while end<len(lines) and not re.match(r"^(?:[A-Za-z#@]|/[-*]|--)",lines[end]):
        end+=1
    text="\n".join(lines[start:end]).rstrip()
    require(row["kod_dowodu"]==text and (":=" in text or " where" in text),"Incomplete source "+name)

def catalogue(root,g,index):
    rows=g["proof_catalog"]
    names={q["twierdzenie"] for q in rows}
    require(names=={n for n,e in index.items() if e["module"] in MODULES} and len(rows)==len(names)==109,"Catalogue inventory")
    groups=Counter(q["group"] for q in rows if q["lead"])
    require(set(groups)=={q["group"] for q in rows} and set(groups.values())=={1} and
            len(groups)==g["release"]["catalog_groups"]==17,"Reading groups")
    require(Counter(q["rodzaj"] for q in rows)=={"twierdzenie":79,"definicja":30},"Catalogue composition")
    require((g["release"]["catalog_theorems"],g["release"]["catalog_definitions"])==(79,30),"Catalogue metadata")
    raw=(root/"docs/proof-catalog.html").read_text()
    nested=re.search(r'const index=(\[.*?\]);\n',raw)
    require(nested and json.loads(nested[1])==[[v["name"],v["module"],v["line"]] for v in index.values()],"Search index")
    article_links=set()
    for page in ("pcu-ii","comparisons","paper2-supplement"):
        source=(root/f"docs/papers/{page}.html").read_text()
        article_links.update(unquote(n) for n in re.findall(r'proof-catalog\.html#([^"]+)',source))
    files={}
    for mod,(count,part) in MODULES.items():
        require(count==sum(r["modul"]==mod and r["rodzaj"]=="twierdzenie" for r in rows),"Theorem roots "+mod)
        path="lean4/"+mod.replace(".","/")+".lean"
        files[path]=safe(root,path).read_text().splitlines()
        for umbrella in ("LekcjaModulo.lean","TorusPhysics.lean"):
            require("import "+mod in (root/"lean4"/umbrella).read_text().splitlines(),"Import "+mod)
        require("m == `"+mod+" ||" in (root/"lean4/narzedzia/SafeVerify.lean").read_text(),"Verifier scope "+mod)
        facade,=(root/"lean4/TorusPhysics").glob(f"Part{part}_*.lean")
        entry_lines=facade.read_text().splitlines()
        require("import "+mod in entry_lines,"English facade "+mod)
        for q in (r for r in rows if r["modul"]==mod):
            name=q["twierdzenie"]
            require("#check @_root_."+name in entry_lines,"Facade declaration "+name)
            require(q["plik"]==path,"Source path "+name)
            verify_row(q,index[name],files[path])
            require(raw.count('<details id="'+escape(name)+'">')==1 and escape(q["kod_dowodu"]) in raw
                    and escape(q["wypowiedz"]) in raw,"Missing HTML proof "+name)
            require(q["publication"].startswith(SITE+"papers/") and q["publication"] in raw,"Article "+name)
            if q["rodzaj"]=="twierdzenie":
                require(name in article_links,"Missing article proof link "+name)
    return len(rows)

def junit(path,expected):
    root=ET.parse(path).getroot()
    suites=list(root.iter("testsuite"))
    tests=list(root.iter("testcase"))
    require(len(tests)==sum(int(x.attrib["tests"]) for x in suites)>0,"JUnit count")
    for suite in suites:
        require(not any(int(suite.get(k,0)) for k in ("failures","errors","skipped")),"Failed JUnit suite")
    for case in tests:
        require(not any(case.find(k) is not None for k in ("failure","error","skipped")),"Failed JUnit test")
    actual=sorted(c.attrib["name"] for c in tests)
    require(actual==sorted(set(expected))==expected,"JUnit test inventory")
    return len(actual)

def evidence(root,g,index,report):
    folder=root/"research/verification"
    inputs=read(folder/"inputs.json")
    v=g["release"]["verification"]
    require(inputs["version"]==VERSION and inputs["nanoda_sha256"]==v["nanoda_reports_sha256"],"Evidence version")
    require(sha(root/DUMP_PATH)==v["lean_dump_sha256"],"Stale Lean dump")
    required={p.relative_to(root).as_posix() for d in ("TorusPhysics","LekcjaModulo","LanglandsFirstMainLemma","narzedzia")
              for p in (root/"lean4"/d).rglob("*.lean")}
    required.update(p.relative_to(root).as_posix() for p in (root/"lean4").glob("*.lean"))
    required.update(p.relative_to(root).as_posix() for p in (root/"torus_engine").rglob("*.py"))
    required.update([DUMP_PATH,"lean4/lean-toolchain","lean4/lakefile.toml","lean4/lake-manifest.json"])
    require(required==set(inputs["sources"]),"Incomplete source evidence")
    for name,value in inputs["sources"].items():
        require(sha(safe(root,name))==value,"Source report invalidated "+name)
    spec=root/"lean4/TorusPhysics/Spec.lean"
    require(sha(spec)==sha(root/"docs/Spec.lean")==SPEC==v["frozen_spec_sha256"]
            ==spec.with_suffix(".lean.sha256").read_text().split()[0],"Frozen specification")
    k=folder/"kernel.log"
    require(sha(k)==inputs["kernel_sha256"],"Kernel log changed")
    log=k.read_text()
    require("SUCCEEDED from scratch" in log and "0 sorryAx, 0 custom axioms" in log
            and "Verified 0 custom structure/class/inductive" in log,"Kernel replay")
    end=re.search(r"ALL (\d+) CALIBRATION TESTS, (\d+) ZERO-TRUST TARGETS \((\d+) replayed constants\) & (\d+) THEOREMS ACROSS (\d+) MODULES VERIFIED",log)
    a=re.search(r"Safeguard A .* Audited (\d+) public",log)
    keys=("calibrations","targets","safeverify_replayed_constants","safeverify_theorems","safeverify_modules")
    require(end and [int(n) for n in end.groups()]==[v[n] for n in keys] and a and int(a[1])==v["safeguard_a_theorems"],"Kernel counts")
    require(v["calibrations"]==log.count("[CAL]")==9 and v["targets"]==log.count("[OK]")==28,"Calibration and target inventory")
    for group in ("supplements","paper1"):
        p=folder/f"nanoda-{group}.json"
        data=read(p)
        mods=set(MODULES) if group=="supplements" else {"TorusPhysics.Branch1_CarryFree.SkolemSL2Z"}
        roots={m:sorted(n for n,t in index.items() if t["module"]==m and t["kind"]=="twierdzenie") for m in mods}
        require(sha(p)==inputs["nanoda_sha256"][group] and roots==data["roots"],"Nanoda roots "+group)
        require(data["lean_dump_sha256"]==v["lean_dump_sha256"] and set(data["allowed_axioms"])==ALLOWED,"Nanoda axioms or export")
        require(data["declarations"]==v["nanoda_checked_declarations"][group] and data["declarations"]>=sum(map(len,roots.values())),"Nanoda closure")
        require(data["source_sha256"]=={m:sha(root/"lean4"/(m.replace(".","/")+".lean")) for m in mods},"Nanoda sources")
        require(data["toolchain"]==(root/"lean4/lean-toolchain").read_text().strip() and data["export_bytes"]>0
                and all(re.fullmatch(r"[a-f0-9]{64}",value) for value in (data["export_sha256"],data["tools"]["leanexport"],data["tools"]["nanoda_bin"])),"Nanoda toolchain")
    n=len(inputs["tests"])
    require(n==len(set(inputs["tests"]))==g["statystyki"]["testy_silnik_modulo"] and v["numpy_tests"]==f"{n}/{n} PASS","Engine metadata")
    if report:
        junit(report,inputs["tests"])
    return n

class Document(HTMLParser):
    def __init__(self,text):
        super().__init__()
        self.ids=Counter()
        self.urls=[]
        self.code=[]
        self.script=False
        self.feed(text)
        self.close()

    def handle_starttag(self,tag,attrs):
        a=dict(attrs)
        if a.get("id"):
            self.ids[a["id"]]+=1
        for key in ("href","src"):
            if a.get(key):
                self.urls.append(a[key])
        self.script=(tag=="script" and not a.get("src") and a.get("type","") in ("","text/javascript","module"))

    def handle_endtag(self,tag):
        if tag=="script":
            self.script=False

    def handle_data(self,data):
        if self.script:
            self.code.append(data)

def digest_links(root,rel,text):
    """Check links in machine-readable web copies, including the long digest."""
    for link in set(re.findall(r"\]\(([^)\s]+)\)",text)):
        if link.startswith(REPO+"/blob/main/"):
            path=unquote(urlsplit(link[len(REPO+"/blob/main/"):]).path)
            safe(root,path)
        if link.startswith(REPO+"/tree/main/"):
            folder=unquote(urlsplit(link[len(REPO+"/tree/main/"):]).path)
            path=root/folder
            require(bool(folder) and not Path(folder).is_absolute() and ".." not in Path(folder).parts
                    and path.is_dir() and path.resolve()==path,"Invalid source folder "+folder)
        parsed=urlsplit(urljoin(SITE+rel,link))
        if parsed.hostname!="torusphysics.com":
            continue
        target=unquote(parsed.path).lstrip("/") or "index.html"
        if target in {"mcp","openapi.json"} or target.startswith("api/"):
            continue
        safe(root/"docs",target)

def pages(root):
    docs=root/"docs"
    urls=[x.text for x in ET.parse(docs/"sitemap.xml").findall(".//{*}loc")]
    fixed="""/
        papers/paper0_primordial_creation_unit.pdf
        paper.html
        papers/paper1_unimodular_skolem_lean4.pdf
        papers/paper1.html
        papers/paper2_local_lifts_vs_pasten_derivatives_lean4.pdf
        papers/paper2.html
        papers/paper3_quantum_gravity_unified_action_lean4.pdf
        papers/paper3.html
        papers/PAPER0_PRIMORDIAL_CREATION_UNIT.md
        TORUS_PHYSICS_AI_BRIEFING.md
        llms.txt
        llms-full.txt
        README.md
        DISCOVERY_THESIS.md
        TRANSITIONS.md
        LEAN_MODULES.md
        PROOF_PROTOCOL.md
        QUANTUM_GRAVITY.md
        Spec.lean
        PROOF_GRAPH.md
        proof_graph_ssot.json
        AGENTS.md
        CLAUDE.md
        proof-catalog.html
        declaration-index.json
        ring.html
        RELEASE.md
        papers/pcu-ii.html
        papers/pcu-ii-pl.html
        papers/pcu-ii.pdf
        papers/PCU_II.md
        papers/paper2-supplement.html
        papers/paper2-supplement.pdf
        papers/PAPER2_SUPPLEMENT.md
        papers/comparisons.html
        papers/COMPARISONS.md""".split()
    fixed=["" if r=="/" else r for r in fixed]
    require(len(urls)==len(set(urls)) and {SITE+r for r in fixed}<=set(urls),"Sitemap inventory")
    for url in urls:
        require(url.startswith(SITE),"Off-site sitemap entry")
        safe(docs,url[len(SITE):] or "index.html")
    files={p.relative_to(docs).as_posix():Document(p.read_text()) for p in docs.rglob("*.html")}
    for path in [*docs.rglob("*.md"),docs/"llms.txt",docs/"llms-full.txt"]:
        digest_links(root,path.relative_to(docs).as_posix(),path.read_text())
    for rel,doc in files.items():
        require(all(count==1 for count in doc.ids.values()),"Duplicate ID "+rel+" "+str([k for k,v in doc.ids.items() if v>1][:4]))
        if doc.code:
            sub=subprocess.run(["node","--check","-"],input="\n".join(doc.code),text=True,capture_output=True)
            require(sub.returncode==0,"JavaScript "+rel+" "+sub.stderr[:140])
        for url in doc.urls:
            if url.startswith(REPO+"/blob/main/"):
                path=unquote(urlsplit(url[len(REPO+"/blob/main/"):]).path)
                safe(root,path)
            if not url or url=="#":
                continue
            resolved=urlsplit(urljoin(SITE+rel,url))
            if resolved.hostname!="torusphysics.com":
                continue
            target=unquote(resolved.path).lstrip("/") or "index.html"
            if target in {"mcp","openapi.json"}:
                continue
            safe(docs,target)
            if resolved.fragment and target in files:
                anchor=unquote(resolved.fragment)
                require(files[target].ids[anchor]==1,"Missing anchor "+rel+" → "+target+"#"+anchor)
    return len(urls)

def publications(root,g,n):
    text=(root/"RELEASE.md").read_text()
    require(text==(root/"docs/RELEASE.md").read_text() and g["release"]["previous_commit"] in text,"Revision history")
    for name,h in (("paper2_local_lifts_vs_pasten_derivatives_lean4.pdf","b533092a24f371188c34375f4429b6ed237f102f21252a160f7c6ac45113bc4b"),
                   ("paper3_quantum_gravity_unified_action_lean4.pdf","e3426a6b4609b61f7ac291caac58289113d29e70a9d33206bf38d6268e890773")):
        require(sha(root/"papers"/name)==h,"Archived paper changed "+name)
    for p in (root/"papers").iterdir():
        if p.suffix in (".pdf",".tex",".svg"):
            require(p.read_bytes()==(root/"docs/papers"/p.name).read_bytes(),"Mirror "+p.name)
        if p.suffix==".pdf":
            require(p.read_bytes().startswith(b"%PDF-") and sha(p) in text,"PDF release hash "+p.name)
    require(len(list((root/"papers").glob("*.pdf")))==6,"Paper inventory")
    for f in ("pcu-dial.svg","pcu-geometry.svg"):
        ET.parse(root/"docs/papers"/f)
    for file in ("README.md","docs/README.md","DISCOVERY_THESIS.md","docs/DISCOVERY_THESIS.md",
                 "docs/llms.txt","docs/llms-full.txt","docs/index.html","docs/paper.html","TORUS_PHYSICS_AI_BRIEFING.md"):
        t=(root/file).read_text()
        require(f"{n}/{n}" in t and "E140" in t and "pcu-ii" in t
                and f"{g['release']['verification']['safeverify_theorems']:,}" in t,"Stale metrics or navigation "+file)
        require(not re.search(r"\b(?:31\s*/\s*31|54\s*/\s*54|2,?781 (?:constants|declarations)|94 \+ 4 Lean)\b",t),"Stale claim "+file)
    for f in ("docs/paper.html","papers/PAPER0_PRIMORDIAL_CREATION_UNIT.md","papers/paper0_primordial_creation_unit_foundational_theory.tex"):
        t=(root/f).read_text()
        require("E65" in t and "E140" in t and "full complex" in t and "ring" in t and "5d4d3d1" in t,"Correction or ring section "+f)
    brief=(root/"TORUS_PHYSICS_AI_BRIEFING.md").read_text()
    require(brief==(root/"docs/TORUS_PHYSICS_AI_BRIEFING.md").read_text() and "admitted Torus Physics for testing as TorPhy (M12)" in brief
            and "31 criteria were still untested" in brief and "M12.1 passed" in brief
            and "discussioncomment-20433628" in brief and "m12_1_method_note.md" in brief and "M12 is an application" not in brief,"OpenWave status")
    dashboard_html=(root/"docs/index.html").read_text()
    require("No platform score" in dashboard_html and "Zero-Fit" not in dashboard_html and
            "M12.1 zaliczone" in dashboard_html and "M12.1 passed" in dashboard_html
            and "31 bez oceny" in dashboard_html and "m12 applicant" not in dashboard_html.lower() and
            "Kandydat M12" not in dashboard_html and "MODELS.md#torphy-m12" in dashboard_html and
            "Torus Physics v2.5" not in dashboard_html and
            re.search(r'nr: 16, [^\n]*?m5: "🚧"[^\n]*?Deuteron',dashboard_html),"M12 or M5 mapping")
    dashboard(dashboard_html,g,brief)
    citation = (root/"CITATION.cff").read_text()
    issued = re.search(r'^date-released: "([0-9-]+)"$',citation,re.M)
    require('version: "'+VERSION+'"' in citation and not re.search(r'^year:',citation,re.M)
            and issued and date.fromisoformat(issued[1]) >= date.fromisoformat(g['release']['revision_date']),
            "Citation version or release date")
    return pages(root)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--junit",type=Path,help="Successful JUnit report of the current NumPy suite")
    args=parser.parse_args()
    g=read(ROOT/"proof_graph/proof_graph_ssot.json")
    require((ROOT/"proof_graph/proof_graph_ssot.json").read_bytes()==(ROOT/"docs/proof_graph_ssot.json").read_bytes(),"Graph mirror")
    d=read(ROOT/DUMP_PATH)
    stable_graph(g)
    statistics(g,d)
    index=verify_index(g,d,read(ROOT/"docs/declaration-index.json"))
    size=catalogue(ROOT,g,index)
    n=evidence(ROOT,g,index,args.junit)
    count=publications(ROOT,g,n)
    artifacts=manifest(ROOT)
    print(f"Release {VERSION}. {len(index)} declarations, {size} new entries, {count} sitemap URLs, {artifacts} file hashes.")
    print("Current JUnit report verified." if args.junit else "Static evidence only. Use ./verify.sh --fast to rerun engine tests.")

if __name__=="__main__":
    main()
