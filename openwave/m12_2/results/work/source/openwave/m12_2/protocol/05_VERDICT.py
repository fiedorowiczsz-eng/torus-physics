"""M12 draft, sections 5-7. Pure reduction of typed summaries, never a raw-data reader.

The external reader must verify pins, all individual arrays and mutation receipts.
No inputs here can certify an empirical result. The test file supplies only examples.
"""
import math

PINS = {
    "D4": "42bfb0dfc7c2639faaeca67393e47abe28336d05daa9dcd9d3ab3dc096807c12",
    "D5": "830d64fd5d4227bbf427182887c22ee7d22064bdc6ac901b65ae6aea56035378",
    "C4": "205640e07ba63f5b1bd620ea95e92f6ef896e8dffef85aeefaadee27f972c49a",
    "C5": "51153b2ffc977a7685977a6cece2dd1fa63e9277827d4a9547482c53b38b9296",
}
PHASE = {"design": ("D4", "D5"), "primary": ("C4", "C5")}
PRIORITY = ("PASS", "INCONCLUSIVE", "FAIL", "INVALID")
LOW = dict(H0=0., N0=0., amplitude=1e-2, gauge_gradient=1e-3, flux=1e-3,
           force=1e-3, p_shift=1e-6, axis_kick=1e-6, matter_change=1e-6)
HIGH = dict(gauss0=2e-13, reference_gap=3e-13, reference_gauss=2e-11, reference_norm=1e-11)
LIMITS = dict(first=3e-12, stages=3e-12, b1=3e-12, b2=3e-12, track=3e-11,
              reverse=3e-12, gauge=2e-11, gauss=2e-11, norm=1e-11)
SPLIT_MIN = dict(b1_gap=1e-7, b2_gap=1e-7)
SPLIT_MAX = dict(b1_residual=3e-11, b2_residual=3e-11, endpoint=3e-12)
ARMS = dict(B=1e-6, X=1e-7, Y=1e-7, Z=1e-7, S2=1e-8, P=1e-7)
RECEIPTS = ("source_and_inputs", "schedule_and_arrays", "precision",
            "fault_injection_traces", "deleted_reference", "edited_input",
            "swapped_case", "missing_level", "early_link", "late_link",
            "return_link", "gauge_link", "matter_scale", "interior_link", "reference_16",
            "b1_trace_edit", "b2_trace_edit", "other_stage_edits", "trace_coverage", "trace_identity",
            "refinement_comparison", "scalar_challenges")
FLOOR = 1e-11

def worse(labels):
    return max(labels, key=PRIORITY.index, default="INVALID")

def exact_keys(obj, names):
    return type(obj) is dict and obj.keys() == set(names)

def magnitude(v):
    return type(v) in (float, int) and 0 <= v <= 1.7976931348623157e308 and math.isfinite(v)

def rate(x, y):
    """The three ordered refinement checks use unrounded binary64 values."""
    if not magnitude(x) or not magnitude(y):
        return "INVALID"
    if y <= FLOOR:
        return "INCONCLUSIVE" if x <= 4.5*FLOOR else "FAIL"
    return "PASS" if 3.5 <= float(x)/float(y) <= 4.5 else "FAIL"

def case(tag, row):
    findings = []
    def note(which, label):
        if label != "PASS":
            findings.append((which, label))
    def invalid(which):
        note(which, "INVALID")
    def record(obj, names, context):
        # A schema defect never hides a usable finding from the same record.
        if not exact_keys(obj, names):
            invalid(context)
        return obj if type(obj) is dict else {}
    row = record(row, ["pin","eligibility","receipts","faults","levels","state_diff"], "case schema")
    if row.get("pin") != PINS[tag]:
        invalid("pin")
    rec = record(row.get("receipts"), RECEIPTS, "receipt schema")
    for key in RECEIPTS:
        if rec.get(key) is not True:
            invalid(key)
    qual = record(row.get("eligibility"), set(LOW) | set(HIGH), "eligibility schema")
    for k in (*LOW, *HIGH):
        v = qual.get(k)
        if not magnitude(v) or (k in LOW and v <= LOW[k]) or (k in HIGH and v >= HIGH[k]):
            invalid(k)
    faults = record(row.get("faults"), set(ARMS) | {"BS"}, "mutation schema")
    bs = record(faults.get("BS"), set(SPLIT_MIN) | set(SPLIT_MAX) | {"reference"}, "arm BS")
    for k in (*SPLIT_MIN, *SPLIT_MAX):
        v = bs.get(k)
        if not magnitude(v) or (k in SPLIT_MIN and v <= SPLIT_MIN[k]) or (
                k in SPLIT_MAX and v >= SPLIT_MAX[k]):
            invalid("BS "+k)
    if not magnitude(bs.get("reference")):
        invalid("BS reference")
    for k, lim in ARMS.items():
        signed = k in ("B","X","Y","Z")
        item = record(faults.get(k), ("gap","residual") if signed else ("gap",), "arm "+k)
        if not magnitude(item.get("gap")) or item["gap"] <= lim:
            invalid("gap "+k)
        if signed and (not magnitude(item.get("residual")) or item["residual"] >= 3e-11):
            invalid("signed "+k)
    levels = record(row.get("levels"), ("6","12","24"), "level set")
    energy = {}
    for n in ("6","12","24"):
        m = record(levels.get(n), set(LIMITS) | {"snapshots","energy","gauge0"}, "level "+n)
        counts = m.get("snapshots")
        if not exact_keys(counts, ("C","R12","R16","gauge")) or not all(
                type(v) is int and v == int(n)+1 for v in counts.values()):
            invalid("snapshots "+n)
        if not magnitude(m.get("gauge0")) or m["gauge0"] >= 2e-11:
            invalid("gauge start "+n)
        if (magnitude(m.get("gauge0")) and magnitude(m.get("gauge"))
                and m["gauge0"] > m["gauge"]):
            invalid("impossible gauge maximum "+n)
        for k, limit in LIMITS.items():
            if not magnitude(m.get(k)):
                invalid(n+" "+k)
            elif m[k] >= limit:
                if k != "gauge" or (magnitude(m.get("gauge0")) and m["gauge0"] < 2e-11):
                    note(n+" "+k, "FAIL")
        if magnitude(m.get("first")) and magnitude(m.get("track")) and m["first"] > m["track"]:
            invalid("impossible maximum "+n)
        if magnitude(m.get("first")) and magnitude(m.get("stages")) and m["first"] > m["stages"]:
            invalid("impossible trace maximum "+n)
        if (n == "6" and magnitude(m.get("first")) and m["first"] < LIMITS["first"]
                and magnitude(bs.get("reference")) and bs["reference"] >= LIMITS["first"]):
            invalid("BS ordinary endpoint")
        energy[n] = m.get("energy")
    for x,y in [("6","12"),("12","24")]:
        note("energy "+x+"/"+y, rate(energy.get(x),energy.get(y)))
    state = record(row.get("state_diff"), ("6","12"), "state difference schema")
    note("state 6/12", rate(state.get("6"),state.get("12")))
    return worse(["PASS"]+[f[1] for f in findings]), findings

def assess(phase, rows):
    """Conditional plan decision. Missing/extra cases invalidate the pair."""
    if type(phase) is not str or phase not in PHASE or type(rows) is not dict:
        return "INVALID", {"record": ("INVALID", [("phase or schema", "INVALID")])}
    decisions = {t:case(t, rows.get(t)) for t in PHASE[phase]}
    if not exact_keys(rows, PHASE[phase]):
        decisions["coverage"] = ("INVALID", [("case set", "INVALID")])
    return worse(v[0] for v in decisions.values()), decisions

if __name__ == "__main__":
    raise SystemExit("Library only. Use 06_TEST_DECISIONS.py for synthetic rule tests.")
