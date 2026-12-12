#!/usr/bin/env python3
"""Negative controls. Modify only in-memory copies or temporary JUnit files."""
from pathlib import Path
import tempfile
import unittest
import verify_release as audit

class ReleaseGuards(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.g=audit.read(audit.ROOT/"proof_graph/proof_graph_ssot.json")
        cls.d=audit.read(audit.ROOT/audit.DUMP_PATH)
        cls.idx=audit.read(audit.ROOT/"docs/declaration-index.json")
        cls.by_name={r["name"]:r for r in cls.idx["declarations"]}

    def changed(self,key,index,field,value):
        g=self.g.copy()
        g[key]=self.g[key].copy()
        g[key][index]={**g[key][index],field:value}
        return g

    def test_graph_edits(self):
        for field in ("z","do","typ","twierdzenie","relacja","id"):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError,"edge"):
                audit.stable_graph(self.changed("krawedzie",0,field,"invalid"))
        with self.assertRaisesRegex(ValueError,"node"):
            audit.stable_graph(self.changed("wezly",0,"id","E141"))

    def test_misleading_wedge_labels(self):
        i=next(i for i,k in enumerate(self.g["krawedzie"]) if k["id"]=="E140")
        for field in ("etykieta_en","opis_pl","mech_en","intuicja_pl"):
            with self.subTest(field=field),self.assertRaisesRegex(ValueError,"E140"):
                audit.stable_graph(self.changed("krawedzie",i,field,"Scalar interval"))

    def test_declaration_loss(self):
        with self.assertRaisesRegex(ValueError,"inventory"):
            audit.catalogue(audit.ROOT,{**self.g,"proof_catalog":self.g["proof_catalog"][1:]},self.by_name)
        with self.assertRaisesRegex(ValueError,"Index names"):
            audit.verify_index(self.g,self.d,{**self.idx,"declarations":self.idx["declarations"][:-1]})
        with self.assertRaisesRegex(ValueError,"MCP"):
            audit.verify_index({**self.g,"declaration_index":self.g["declaration_index"][:-1]},self.d,self.idx)

    def test_fake_or_partial_proof(self):
        for kind in ("twierdzenie","definicja"):
            row=next(q for q in self.g["proof_catalog"] if q["rodzaj"]==kind)
            entry=self.by_name[row["twierdzenie"]]
            lines=(audit.ROOT/row["plik"]).read_text().splitlines()
            for field,value in (("axioms",["bogus"]),("linia",row["linia"]+1),
                ("wypowiedz","False"),("kod_dowodu",row["kod_dowodu"][:-3]),
                ("dependencies",["bogus"]),("rodzaj","invalid")):
                with self.subTest(kind=kind,field=field),self.assertRaises(ValueError):
                    audit.verify_row({**row,field:value},entry,lines)

    def test_stale_data(self):
        with self.assertRaisesRegex(ValueError,"count"):
            audit.statistics({**self.g,"statystyki":{**self.g["statystyki"],"liczba_krawedzi":1}},self.d)
        with self.assertRaisesRegex(ValueError,"Dashboard"):
            audit.dashboard((audit.ROOT/"docs/index.html").read_text(),
                            self.changed("krawedzie",0,"opis_en","stale"),"")
        with self.assertRaisesRegex(ValueError,"briefing"):
            audit.dashboard((audit.ROOT/"docs/index.html").read_text(),self.g,"stale")

    def test_junit(self):
        with tempfile.TemporaryDirectory() as work:
            p=Path(work)/"in.xml"
            p.write_text('<testsuite tests="1"><testcase name="a"/></testsuite>')
            self.assertEqual(audit.junit(p,["a"]),1)
            for tag in ("failure","error","skipped"):
                p.write_text(f'<testsuite tests="1"><testcase name="a"><{tag}/></testcase></testsuite>')
                with self.subTest(tag=tag),self.assertRaises(ValueError):audit.junit(p,["a"])
            p.write_text('<testsuite tests="2"><testcase name="a"/><testcase name="a"/></testsuite>')
            with self.assertRaises(ValueError):audit.junit(p,["a","b"])
            p.write_text('<testsuite tests="2"><testcase name="a"/></testsuite>')
            with self.assertRaises(ValueError):audit.junit(p,["a"])

    def test_web_digest(self):
        for link in ("cloudflare_mcp/README.md",audit.REPO+"/blob/main/lean4/unknown.lean"):
            with self.subTest(link=link),self.assertRaises(ValueError):
                audit.digest_links(audit.ROOT,"llms-full.txt","[source]("+link+")")
        audit.digest_links(audit.ROOT,"llms-full.txt","[source]("+audit.REPO+"/blob/main/cloudflare_mcp/README.md)")

    def test_unsafe_path(self):
        with tempfile.TemporaryDirectory() as work:
            root=Path(work)/"release"
            root.mkdir()
            (root.parent/"sibling").write_text("outside")
            (root/"alias").symlink_to(root.parent/"sibling")
            for name in ("../sibling","alias","missing"):
                with self.subTest(name=name),self.assertRaises(ValueError):audit.safe(root,name)

if __name__=="__main__":
    unittest.main()
