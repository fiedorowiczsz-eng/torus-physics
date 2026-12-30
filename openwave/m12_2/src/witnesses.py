"""Supplementary signed diagnostics on already stored stages. No extra evolution or verdict gates."""
from math import fsum
import numpy as np


def peak(a):
    flat = np.abs(a)
    k = int(np.argmax(flat))
    return {"abs":float(flat.flat[k]),"index":[int(i) for i in np.unravel_index(k,a.shape)],
            "signed":float(a.flat[k])}


def ring_sum(a,d):
    v = np.moveaxis(a,d,-1)
    out = np.empty(v.shape[:-1])
    for r in np.ndindex(out.shape):
        out[r] = fsum(v[r])
    return out


def signed_current(z,A,d):
    edge = np.conj(z)*np.exp(-0.5j*A[...,d,None])*np.roll(z,-1,axis=d)
    return edge.imag[...,0]+edge.imag[...,1]


def density(z):
    return (z.real**2+z.imag**2).sum(axis=-1)


def gauss(arr):
    E = arr["E"][-1]
    div = sum(E[...,d]-np.roll(E[...,d],1,axis=d) for d in range(3))
    return peak(div-0.5*(density(arr["z"][-1])-arr["rho_bar"]))


def plaquettes(A):
    for i,j in ((0,1),(1,2),(0,2)):
        yield A[...,i]+np.roll(A[...,j],-1,i)-np.roll(A[...,i],-1,j)-A[...,j]


def analyze(data):
    report = {}
    for m,row in data.items():
        ref = row["R12"]
        tau = float(ref["h"])/2
        qrows = []
        for i,k in enumerate((3,4,5,7,8,9)):
            d = int(ref["axes"][i])
            before, after = ref["trace_z"][k-1:k+1]
            A = ref["trace_A"][k-1]
            Q = ref["Q"][i]
            j0 = signed_current(before,A,d)
            j1 = signed_current(after,A,d)
            e0,e1 = row["C"]["trace_E"][k-1:k+1,...,d]
            computed = 2*(e0-e1)
            qrows.append(dict(
                stage=k,axis=d,lines=Q.size//Q.shape[d],
                reference_Q_peak=peak(Q),candidate_Q_from_E_minus_reference=peak(computed-Q),
                continuity_residual=peak(density(after)-density(before)+Q-np.roll(Q,1,d)),
                reference_line_integral_minus_initial=peak(ring_sum(Q,d)-tau*ring_sum(j0,d)),
                reference_end_minus_start_line_current=peak(ring_sum(j1,d)-ring_sum(j0,d)),
                candidate_minus_reference_circulation=peak(ring_sum(computed-Q,d))))
        btest = {}
        for arm in (("C","R12","B","BS") if m==6 else ("C","R12")):
            arr = row[arm]
            A = arr["trace_A"][1]
            positive = tau*fsum(float(x)*float(x) for F in plaquettes(A) for x in F.flat)
            increments = [arr["trace_E"][k]-arr["trace_E"][k-1] for k in (2,10)]
            lhs = [fsum((A*inc).flat) for inc in increments]
            btest[arm] = dict(dot_A_delta_E=lhs,tau_sum_F_squared=positive,
                              normalized=[float(x/positive) if positive else None for x in lhs],
                              residual=[float(x-positive) for x in lhs])
        report[str(m)] = dict(circulation=qrows,magnetic=btest)
    report["coarse_step_gauss"] = {}
    for arm,a in data[6].items():
        cut = {k:a[k][:2] for k in ("z","A","E")}
        cut["rho_bar"] = a["rho_bar"]
        report["coarse_step_gauss"][arm] = gauss(cut)
    return report
