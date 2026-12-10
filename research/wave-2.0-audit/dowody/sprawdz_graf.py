"""Rejestr powiązań dla przypiętego wydania. Użycie: python3 sprawdz_graf.py REPO [KATALOG_KSIAZKI]."""
import collections
import hashlib
import json
import re
import sys
from pathlib import Path

root = Path(sys.argv[1]).resolve()
graph = json.loads((root / "proof_graph/proof_graph_ssot.json").read_text())
dump = json.loads((root / "lean4/narzedzia/graf-aktualny-lean.json").read_text())
entries = {r["nazwa"]: r for k in ("twierdzenia", "zewnetrzne_twierdzenia") for r in dump[k]}
nodes = {n["id"]: n for n in graph["wezly"]}
edges = graph["krawedzie"]
out = Path(__file__).resolve().parent
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def from_proof(name):
    seen = set()
    todo = list(entries[name]["stale_dowodu"])
    while todo:
        n = todo.pop()
        if n not in seen and n in entries:
            seen.add(n)
            todo.extend(entries[n]["stale_dowodu"])
            todo.extend(entries[n]["stale_wypowiedzi"])
    return seen

ledger = []
for e in edges:
    record = entries[e["twierdzenie"]]
    src = root / e["plik"]
    source_text = src.read_text().splitlines()
    clip = re.findall(r"^\s*(\d+) \| ?(.*)$", e["kod_dowodu"], re.M)
    bad_lines = [int(n) for n, s in clip if int(n) > len(source_text) or source_text[int(n)-1].rstrip() != s.rstrip()]
    starts = set(nodes[e["z"]]["twierdzenia"])
    cited = e["twierdzenie"]
    ledger.append(dict(id=e["id"], start=e["z"], end=e["do"], label=e["etykieta_pl"], type=record["wypowiedz"],
        theorem=cited, module=record["modul"], file=e["plik"], line=e["linia"], kind=record["rodzaj"],
        axioms=record["axioms"], source_declarations=sorted(starts),
        statement_constants=record["stale_wypowiedzi"], proof_constants=record["stale_dowodu"],
        match_type=record["wypowiedz"] == e["wypowiedz"], match_axioms=set(record["axioms"]) == set(e["axioms"]),
        match_module=e["plik"] == 'lean4/' + record['modul'].replace('.', '/') + '.lean',
        match_line=e["linia"] == record["linia_lean"], snippet_differences=bad_lines,
        source_same=cited in starts, source_used=sorted(starts & from_proof(cited)),
        class_in_graph=e["typ"]))
(out/"krawedzie-129.json").write_text(json.dumps(ledger, ensure_ascii=False, indent=2)+'\n')
print("node/edge ids",len(nodes),len({e['id'] for e in edges}),"different witnesses",len({e['theorem'] for e in ledger}))
print("node status", dict(collections.Counter(n['status_code'] for n in nodes.values())))
print("types",dict(collections.Counter(e["class_in_graph"] for e in ledger)))
for key in ("match_type","match_axioms","match_module","match_line","snippet_differences","source_same","source_used"):
    print(key,sum(bool(e[key]) for e in ledger))
print("same or source reachable",sum(bool(e["source_same"] or e["source_used"]) for e in ledger))
print("source samples", [(e['id'],e['source_used']) for e in ledger if e['source_used']][:4])
print("public core types", dict(collections.Counter(e["rodzaj"] for e in dump["twierdzenia"])))
print("external types", dict(collections.Counter(e["rodzaj"] for e in dump["zewnetrzne_twierdzenia"])))
print("declared counts",graph['statystyki'])
print("graph source and docs mirror identical",sha(root/'docs/proof_graph_ssot.json')==sha(root/'proof_graph/proof_graph_ssot.json'))
manifest=(root/'MANIFEST_SHA256.txt').read_text()
files=re.findall(r'^([0-9a-f]{64})  (\S+)$',manifest,re.M)
print("file hashes",sum(sha(root/p)==h for h,p in files),"/",len(files))
tree='\n'.join(f'{sha(p)}  {p.relative_to(root)}' for d in ['TorusPhysics','LekcjaModulo'] for p in sorted((root/'lean4'/d).rglob('*.lean')))
print("tree digest",hashlib.sha256(tree.encode()).hexdigest(),"matches",hashlib.sha256(tree.encode()).hexdigest() in manifest)
if len(sys.argv)>2:
    book=Path(sys.argv[2])
    print("book hash",sha(book/'wydanie-przyczynowe/LEKCJA_MODULO_WYDANIE_PRZYCZYNOWE.md'),"matches",sha(book/'wydanie-przyczynowe/LEKCJA_MODULO_WYDANIE_PRZYCZYNOWE.md') in manifest)
    private=json.loads((book/'wydanie-przyczynowe/GRAF_POKRYC_I_WYNIKAN_LEAN.json').read_text())
    for name in ['id','z','do','typ','twierdzenie','wypowiedz','etykieta_pl']:
        priv={e['id']:e[name] for e in private['krawedzie']}
        print("private-public",name,sum(priv.get(e['id'])==e[name] for e in edges),"/",len(edges))

forward = {name: set() for name in nodes}
backward = {name: set() for name in nodes}
for edge in edges:
    source, target = edge["z"], edge["do"]
    forward[source].add(target)
    backward[target].add(source)

def reachable(start, adjacency):
    seen = {start}
    todo = [start]
    while todo:
        for target in adjacency[todo.pop()]:
            if target not in seen:
                seen.add(target)
                todo.append(target)
    return seen

components = {frozenset(reachable(n, forward) & reachable(n, backward)) for n in nodes}
print("SCC sizes", sorted(map(len, components), reverse=True))
print("graph roots", sorted(n for n,v in backward.items() if not v))
print("reachable from akt_modulo", len(reachable("akt_modulo", forward)))
