"""Record the FFT candidate, unobserved mutants and their separate traces."""
from pathlib import Path
import hashlib
import json
import runpy
import sys
import os

for key in ("VECLIB_MAXIMUM_THREADS", "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS",
            "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np

HERE = Path(__file__).resolve().parent
VAR = HERE/"variants"
DRIVER = HERE/"solver/openwave/m12/replay.py"
api = runpy.run_path(str(DRIVER))
require, export, initial = (api[k] for k in ("require", "export", "initial"))
fields, levels = api["FIELDS"], api["LEVELS"]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def independent_copy(state):
    return tuple(a.copy(order="C") for a in state)


def identical(x, y):
    return x.dtype == y.dtype and x.shape == y.shape and x.tobytes("C") == y.tobytes("C")


def observed(fault, pin, start, h, first, rescue):
    # All observations are made on a separate copy. Store only deep copies.
    observations, axes, names, magnetic_reads, events = [], [], [], [], []
    rescue.update(observations=observations, event_lines=events, names=names,
                  axes=axes, magnetic_reads=magnetic_reads)
    def snapshot(stage, axis, z, A, E):
        names.append(stage)
        if axis is not None:
            axes.append(axis)
        observations.append(export((z, A, E)))

    def magnetic(index, when, E):
        magnetic_reads.append((index, when, np.moveaxis(E, 0, -1).copy(order="C")))

    path = VAR/(fault+"_trace.py")
    require(sha(path) == pin["observed"], "trace pin")
    model = runpy.run_path(str(path), init_globals=dict(
        snapshot=snapshot, magnetic=magnetic))["Model"]()
    step_code = model.step.__code__
    expected = {int(k):v for k, v in pin["changed_lines_in_trace"].items()}

    # Count the actual executed mutated statements, not all calls to axis_flow.
    def observer(frame, event, arg):
        if frame.f_code is not step_code:
            return None
        if event == "line" and frame.f_lineno in expected:
            idx = frame.f_lineno
            d = frame.f_locals["d"] if expected[idx] is not None else None
            events.append((idx, d))
        return observer

    require(sys.gettrace() is None, "unexpected tracing environment")
    try:
        if expected:
            sys.settrace(observer)
        last = model.step(*independent_copy(start), h, omit_first_x=False)
    finally:
        sys.settrace(None)
    rescue["last"] = export(last)
    require(events == sorted(expected.items()), "fault coverage "+fault)
    require(names == ["entry", *"PBXYZSZYXBP"] and axes == [0,1,2,2,1,0], "trace schedule")
    require([(i,t) for i,t,_ in magnetic_reads] == [(1,"before"),(1,"after"),
                                                     (2,"before"),(2,"after")], "B reads")
    for (_, _, e), stage in zip(magnetic_reads, (1,2,9,10), strict=True):
        require(identical(e, observations[stage][2]), "B trace copy")
    for k in range(3):
        require(identical(observations[0][k], export(start)[k])
                and identical(export(last)[k], first[k])
                and identical(observations[-1][k], first[k]), "trace equality "+fault)
    record = {"trace_"+key:np.stack(seq) for key, seq in zip(fields,zip(*observations),strict=True)}
    record.update(stages=np.array(names), axes=np.array(axes, dtype=np.int64),
                  B_before=np.stack([e for _,t,e in magnetic_reads if t == "before"]),
                  B_after=np.stack([e for _,t,e in magnetic_reads if t == "after"]))
    return record, {"arm":fault, "h":h, "observed_lines_and_axes":events,
                    "stages":names, "axes":axes, "source":pin["unobserved"],
                    "trace_source":pin["observed"],
                    "endpoint_sha256":{k:hashlib.sha256(v.tobytes("C")).hexdigest()
                                       for k,v in zip(fields,first,strict=True)}}


def ordinary(model, start, chi, m):
    z,A,E = independent_copy(start)
    gauge = (z * np.exp(0.5j * chi)[...,None],
             A + np.stack([np.roll(chi,-1,d)-chi for d in range(3)]), E.copy())
    arrays = api["forward"](model, start, m)
    arrays.update({"gauge_"+k:v for k,v in api["forward"](model, gauge, m).items()})
    first = (arrays["z"][1].copy(), *[np.moveaxis(arrays[k][1], -1, 0).copy() for k in ("A","E")])
    reverse = model.step(*first, -levels[m], omit_first_x=False)
    arrays.update({"return_"+k:v for k,v in zip(fields,export(reverse),strict=True)})
    return dict(arrays, chi=chi)


def mutant(fault, pin, start, h):
    path = VAR/(fault+".py")
    require(sha(path) == pin["unobserved"], "fault pin")
    model = runpy.run_path(str(path))["Model"]()
    first = model.step(*independent_copy(start), h, omit_first_x=False)
    arrays = {k:np.stack(pair) for k,pair in zip(fields,zip(export(start),export(first)),strict=True)}
    return dict(arrays, fault=np.array(fault))


def checkpoint(out, events):
    # Atomic replacement only inside the fresh output directory created by this invocation.
    tmp = out/"execution.pending"
    with tmp.open("x") as f:
        json.dump(events,f,indent=2,sort_keys=True,allow_nan=False)
        f.write("\n")
        f.flush()
        os.fsync(f.fileno())
    tmp.replace(out/"execution.json")


def preserve(out, name, ordinary_arrays, rescue, exc):
    """Retain incomplete runs as evidence only, never under a valid archive name."""
    fields_out = dict(ordinary_arrays)
    for i,obs in enumerate(rescue.get("observations",[])):
        for f,value in zip(fields,obs,strict=True):
            fields_out[f"observed_{i}_{f}"] = value
    for i,when,e in rescue.get("magnetic_reads",[]):
        fields_out[f"B{i}_{when}"] = e
    for f,value in zip(fields,rescue.get("last",())):
        fields_out["returned_"+f] = value
    with (out/(name+".incomplete.json")).open("x") as f:
        json.dump(dict(status="INVALID",error=type(exc).__name__,arm_file=name,
                       stages=rescue.get("names",[]),axes=rescue.get("axes",[]),
                       observed_lines=rescue.get("event_lines",[]),
                       keys=sorted(fields_out)),f,sort_keys=True,indent=2)
    if fields_out:
        with (out/(name+".incomplete.npz")).open("xb") as f:
            np.savez(f,allow_pickle=False,**fields_out)


def main(folder, tag, out):
    require(tag in api["CASES"] and sys.flags.isolated and sys.flags.dont_write_bytecode, "usage")
    np.seterr(all="raise")
    model = api["preflight"]()
    index = runpy.run_path(str(HERE/"build_variants.py"))["verify"]()
    out.mkdir()
    events = {}
    jobs = [("clean", m, f"C_m{m}.npz") for m in levels]
    jobs += [(f, 6, "M_"+f+".npz") for f in ("B","BS","X","Y","Z","S2","P")]
    for fault, m, name in jobs:
        arrays, rescue = {}, {}
        try:
            h = levels[m]
            start,chi,rho_bar = initial(folder,tag)
            arrays = (ordinary(model,start,chi,m) if fault == "clean"
                      else mutant(fault,index[fault],start,h))
            first = tuple(arrays[k][1] for k in fields)
            trace, events[name] = observed(fault, index[fault], start, h, first, rescue)
            arrays.update(trace, h=np.array(h), tag=np.array(tag), rho_bar=np.array(rho_bar),
                          n=np.arange(len(arrays["z"]),dtype=np.int64))
            for k, a in arrays.items():
                require(not a.dtype.hasobject and a.flags.c_contiguous, "unsafe storage "+k)
                if a.dtype.kind in "fc":
                    require(np.isfinite(a).all(), "nonfinite "+k)
            with (out/name).open("xb") as f:
                np.savez(f,allow_pickle=False,**arrays)
            events[name]["sha256"] = sha(out/name)
            checkpoint(out,events)
        except BaseException as exc:
            preserve(out,name,arrays,rescue,exc)
            raise
    print(json.dumps({"tag":tag, "source_sha256":sha(Path(__file__)),
                      "input_sha256":sha(folder/(tag+".csv")), "core_sha256":api["CORE"],
                      "output_sha256":{p.name:sha(p) for p in sorted(out.iterdir())}},
                     sort_keys=True))


if __name__ == "__main__":
    if len(sys.argv) != 4:
        raise SystemExit("python -I -B candidate.py INPUTS_DIR TAG OUTPUT_DIR")
    main(Path(sys.argv[1]), sys.argv[2], Path(sys.argv[3]))
