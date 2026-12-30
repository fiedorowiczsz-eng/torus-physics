"""Materialize the seven individual faults and their observation-only copies."""
from pathlib import Path
import difflib
import hashlib
import json
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE / "solver/openwave/m12/m12.py"
BASE = "03e3c3e3960c145cf9680c9c591ec9220e4a1c80fbdaca44fb6fb20b048bd75b"

# One replacement for each affected source line, referenced to the original file.
FAULTS = {
    "B": {118: "        E = E - kick", 128: "        E -= kick"},
    "BS": {118: "        E = E + 0.5 * kick", 128: "        E += 1.5 * kick"},
    **{axis: {123: (f"                if d == {d}:\n"
                    "                    E[d] += self.q * Q\n"
                    "                else:\n"
                    "                    E[d] -= self.q * Q")}
       for d, axis in enumerate("XYZ")},
    "S2": {124: "        z = np.concatenate((z[..., :1] * np.exp(-1j * self.lam * h * density(z))[..., None], z[..., 1:]), axis=-1)"},
    "P": {129: "        pass  # trailing P omitted"},
}
AFTER = {
    115: '        snapshot("entry", None, z, A, E)',
    116: '        snapshot("P", None, z, A, E)',
    117: '        magnetic(1, "before", E)',
    118: '        magnetic(1, "after", E)\n        snapshot("B", None, z, A, E)',
    123: '            snapshot("XYZ"[d], d, z, A, E)',
    124: '        snapshot("S", None, z, A, E)',
    127: '            snapshot("XYZ"[d], d, z, A, E)\n        magnetic(2, "before", E)',
    128: '        magnetic(2, "after", E)\n        snapshot("B", None, z, A, E)',
    129: '        snapshot("P", None, z, A, E)',
}


def digest(b):
    return hashlib.sha256(b).hexdigest()


def generate(core=CORE):
    data = core.read_bytes()
    if digest(data) != BASE:
        raise ValueError("unexpected source")
    original = data.decode("utf8").splitlines()
    def source(fault, trace):
        lines, hits = [], {}
        changes = FAULTS.get(fault, {})
        for i, line in enumerate(original, 1):
            if i in changes:
                # The selected forward-axis assignment is below the if, on its own line.
                number = len(lines) + (2 if i == 123 else 1)
                hits[number] = "XYZ".index(fault) if i == 123 else None
            lines.extend(changes.get(i, line).split("\n"))
            if trace and i in AFTER:
                lines.extend(AFTER[i].split("\n"))
        blob = ("\n".join(lines)+"\n").encode()
        compile(blob, "variant.py", "exec")
        return blob, hits
    def patch(a, b, name_a, name_b):
        return b"".join(difflib.diff_bytes(difflib.unified_diff, a.splitlines(True),
                         b.splitlines(True), name_a.encode(), name_b.encode(), n=2))
    files, evidence = {}, {}
    for fault in ("clean", *FAULTS):
        base, _ = source(fault, False)
        base_name = "m12.py" if fault == "clean" else fault+".py"
        if fault == "clean":
            if base != data:
                raise ValueError("clean bytes changed")
        else:
            files[base_name] = base
            files[fault+".diff"] = patch(data, base, "m12.py", base_name)
        trace, hits = source(fault, True)
        name = fault+"_trace.py"
        files[name] = trace
        files[fault+"_trace.diff"] = patch(base, trace, base_name, name)
        evidence[fault] = {"unobserved":digest(base), "observed":digest(trace),
                           "changed_lines_in_trace":hits, "original_lines":sorted(FAULTS.get(fault, {}))}
    files["index.json"] = (json.dumps(evidence, indent=2, sort_keys=True)+"\n").encode()
    return files


def verify():
    dest = HERE/"variants"
    expected = generate()
    if dest.is_symlink() or {p.name for p in dest.iterdir()} != set(expected):
        raise ValueError("variant file set")
    for name, blob in expected.items():
        p = dest/name
        if p.is_symlink() or p.read_bytes() != blob:
            raise ValueError("changed variant "+name)
    return json.loads(expected["index.json"])


if __name__ == "__main__":
    if sys.argv[1:] == ["build"]:
        out = HERE/"variants"
        out.mkdir()
        for filename, blob in generate().items():
            (out/filename).write_bytes(blob)
    elif sys.argv[1:] != ["check"]:
        raise SystemExit("use build (new directory) or check")
    print(json.dumps(verify(), sort_keys=True))
