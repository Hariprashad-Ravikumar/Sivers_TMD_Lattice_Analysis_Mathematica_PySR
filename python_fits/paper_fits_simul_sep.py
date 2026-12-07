#!/opt/homebrew/anaconda3/bin/python
"""Simultaneous fits (Re A2B, Im A2B, Re A12B, P_L=-2) of separable models with eta-dependent c, built on the same
definition as ansatz_simultaneousFit_python/ExpPb_*/simultaneous_fit_*.py (Table V): lsqfit, Gaussian priors on every
parameter, shared f, full jackknife covariance (Ns-1)/Ns D D^T over all 2903 columns, one fit per jackknife column,
|b|>=3a, 6<=eta<=10, Im rows with b_L=0 removed.

Model per amplitude (x = |b_L P_L|, |b| = sqrt(bL^2+bT^2)):
  Re  : a exp(-f eta) L(x,eta) T(b)
  Im  : a bL P_L exp(-f eta) L T      (odd in b_L)
  A12 : -a exp(-f eta) L T
  L = exp(-c g(eta) x);  g = 1-k1/eta ('lin'), 1-k1/sqrt(eta) ('sqrt'), 1-k1/eta-k2/eta^2 ('quad'), 1 ('const')
  T = exp(-d|b|) (family EE) or (1+d b^2)^(-j) (family EP)
Variants:  A = eta-dependent g for Re A2B only (Im, A12B constant c, as in Table V);  B = same g shape for all three.
Usage: paper_fits_simul_sep.py fit --model EE_lin_A [--nsamp N] [--workers 8]
       paper_fits_simul_sep.py summary
Model names: <EE|EP>_<lin|sqrt|quad|const>_<A|B>;  EE_quad_A at the Table V priors is the baseline check (0.956(75))."""
import sys, os, argparse, time, warnings
os.environ["OMP_NUM_THREADS"] = "1"; os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np, h5py, gvar as gv, lsqfit
from multiprocessing import Pool
warnings.filterwarnings("ignore")

BASE = "/Users/hariprashadravikumar/Lattice_QCD_TMD_PhD/sivers_TMD_PhD_project/save_h5_A12B_A2B/"
OUT = "/Users/hariprashadravikumar/Lattice_QCD_TMD_PhD/sivers_TMD_PhD_project/python_fits/paper_out/PL2/"
PL, BMIN, ETA0, ETA1 = -2, 3, 6, 10
AMPS = ("re", "im", "reA12B")

def load(path, rm0=False):
    with h5py.File(path, "r") as f: raw = f["Dataset1"][:]
    kin, s = raw[:, :3], raw[:, 3:]
    bm = np.hypot(kin[:, 1], kin[:, 2])
    m = (kin[:, 0] >= ETA0) & (kin[:, 0] <= ETA1) & (bm >= BMIN)
    if rm0: m &= kin[:, 1] != 0
    return kin[m], s[m]

def parse(name):
    fam, g, var = name.split("_"); return fam, g, var

def shapes(g, var):
    return {"re": g, "im": g if var == "B" else "const", "reA12B": g if var == "B" else "const"}

def gfun(shape, k1, k2, eta):
    if shape == "const": return 1.0
    if shape == "lin": return 1 - k1/eta
    if shape == "sqrt": return 1 - k1/np.sqrt(eta)
    if shape == "quad": return 1 - k1/eta - k2/eta**2

def make_fcn(name):
    fam, g, var = parse(name); sh = shapes(g, var)
    def fcn(x, p):
        out = {}
        for key, sgn, odd in (("re", 1, False), ("im", 1, True), ("reA12B", -1, False)):
            eta = x["eta_" + key]
            k1 = p["k1_" + key] if sh[key] != "const" else 0
            k2 = p["k2_" + key] if sh[key] == "quad" else 0
            cc = p["c_" + key] * gfun(sh[key], k1, k2, eta) * x["x_" + key]
            if fam == "EE":
                val = gv.exp(-(p["f"] * eta + cc + p["d_" + key] * x["b_" + key]))
            else:
                val = gv.exp(-(p["f"] * eta + cc)) / (1 + p["d_" + key] * x["b_" + key]**2) ** p["j_" + key]
            if odd: val = val * x["bLPL_" + key]
            out[{"re": "Re", "im": "Im", "reA12B": "ReA12B"}[key]] = sgn * (p["a_" + key] if key == "reA12B" else p["a_" + key]) * val
        return out
    return fcn

def make_prior(name):
    fam, g, var = parse(name); sh = shapes(g, var)
    # shared structure follows the Table V scripts (EE: ExpPb_Expb; EP: ExpPb_PowerLawb)
    P = {"f": gv.gvar(0.473, 0.2)}
    if fam == "EE":
        P.update({"a_re": gv.gvar(5.28, 1.0), "c_re": gv.gvar(0.51, 0.2), "d_re": gv.gvar(0.580, 0.2),
                  "a_im": gv.gvar(0.26, 0.2), "c_im": gv.gvar(0.3, 0.2), "d_im": gv.gvar(0.2, 0.2),
                  "a_reA12B": gv.gvar(0.6, 0.2), "c_reA12B": gv.gvar(0.02, 0.2), "d_reA12B": gv.gvar(0.02, 0.2)})
        k_re = {"quad": (11.60, 2.0, -32.4, 4.0)}
    else:
        P.update({"a_re": gv.gvar(3.53, 1.0), "c_re": gv.gvar(0.49, 0.2), "d_re": gv.gvar(0.096, 0.05), "j_re": gv.gvar(2.06, 0.5),
                  "a_im": gv.gvar(0.26, 0.2), "c_im": gv.gvar(0.3, 0.2), "d_im": gv.gvar(0.2, 0.1), "j_im": gv.gvar(1.0, 0.5),
                  "a_reA12B": gv.gvar(0.6, 0.2), "c_reA12B": gv.gvar(0.02, 0.2), "d_reA12B": gv.gvar(0.02, 0.1), "j_reA12B": gv.gvar(2.0, 0.5)})
        k_re = {"quad": (11.79, 2.0, -33.0, 4.0)}
    if sh["re"] == "quad":
        m1, s1, m2, s2 = k_re["quad"]; P["k1_re"] = gv.gvar(m1, s1); P["k2_re"] = gv.gvar(m2, s2)
    elif sh["re"] == "lin":
        P["k1_re"] = gv.gvar(6.0, 3.0); P["c_re"] = gv.gvar(0.12, 0.2)
    elif sh["re"] == "sqrt":
        P["k1_re"] = gv.gvar(2.5, 1.5); P["c_re"] = gv.gvar(0.24, 0.2)
    for key in ("im", "reA12B"):
        if sh[key] == "lin": P["k1_" + key] = gv.gvar(6.0, 3.0)
        if sh[key] == "sqrt": P["k1_" + key] = gv.gvar(2.5, 1.5)
        if sh[key] == "quad": P["k1_" + key] = gv.gvar(6.0, 3.0); P["k2_" + key] = gv.gvar(0.0, 10.0)
    return P

G = {}
def init(x, J, cov, prior, name):
    G.update(x=x, J=J, cov=cov, prior=prior, fcn=make_fcn(name))

def work(i):
    x, J, cov, prior = G["x"], G["J"], G["cov"], G["prior"]
    n1, n2 = len(x["eta_re"]), len(x["eta_im"])
    y = gv.gvar(J[:, i], cov)
    yd = {"Re": y[:n1], "Im": y[n1:n1+n2], "ReA12B": y[n1+n2:]}
    fit = lsqfit.nonlinear_fit(data=(x, yd), prior=prior, fcn=G["fcn"], tol=(1e-8, 1e-8, 1e-8), debug=False)
    pm = {k: float(fit.pmean[k]) for k in prior}
    chi2_prior = sum(((pm[k] - prior[k].mean) / prior[k].sdev) ** 2 for k in prior)
    return pm, fit.chi2, fit.dof, chi2_prior, fit.stopping_criterion

def setup(name):
    kre, jre = load(BASE + f"ReA2B_PL{PL}_jackknife_data.h5")
    kim, jim = load(BASE + f"ImA2B_PL{PL}_jackknife_data.h5", rm0=True)
    k12, j12 = load(BASE + f"ReA12B_PL{PL}_jackknife_data.h5")
    J = np.vstack([jre, jim, j12]); Ns = J.shape[1]
    D = J - J.mean(1, keepdims=True); cov = (Ns - 1) / Ns * D @ D.T
    x = {}
    for key, k in (("re", kre), ("im", kim), ("reA12B", k12)):
        x["eta_" + key] = k[:, 0]; x["bLPL_" + key] = k[:, 1] * PL; x["x_" + key] = np.abs(k[:, 1] * PL)
        x["b_" + key] = np.hypot(k[:, 1], k[:, 2])
    return x, J, cov, len(jre), len(jim), len(j12)

def jk(v):
    v = np.asarray(v); n = len(v); return v.mean(), np.sqrt((n - 1) / n * np.sum((v - v.mean()) ** 2))

def report(name, res, prior, ndata):
    pm = {k: np.array([r[0][k] for r in res]) for k in prior}
    chi2 = np.array([r[1] for r in res]); dof = np.array([r[2] for r in res]); cp = np.array([r[3] for r in res])
    r_tv = chi2 / dof; r_dat = (chi2 - cp) / (ndata - len(prior))
    np.savez(OUT + f"simul_{name}.npz", names=list(prior), vals=np.array([pm[k] for k in prior]), chi2=chi2, dof=dof,
             chi2_prior=cp, ndata=ndata, npar=len(prior), crit=np.array([r[4] for r in res]))
    print(f"{name}: N={len(res)} dof(lsqfit)={dof[0]} ndata={ndata}")
    print(f"chi2/dof (Table V convention) = {jk(r_tv)[0]:.3f}({jk(r_tv)[1]*1000:.0f}e-3)")
    print(f"chi2_data/(rows-npar)         = {jk(r_dat)[0]:.3f}({jk(r_dat)[1]*1000:.0f}e-3);  <prior chi2> = {cp.mean():.2f}")
    for k in prior:
        m, e = jk(pm[k]); print(f"  {k:>10} = {m:.4g} +- {e:.2g}   (prior {prior[k]})")

def cmd_merge(a):
    import pickle
    name = a.model; x, J, cov, n1, n2, n3 = setup(name); prior = make_prior(name); res = []
    for c in a.chunks.split(","):
        res += pickle.load(open(OUT + f"simul_{name}_{c}.pkl", "rb"))
    report(name, res, prior, n1 + n2 + n3)

def cmd_fit(a):
    name = a.model; x, J, cov, n1, n2, n3 = setup(name); prior = make_prior(name)
    ns = J.shape[1] if a.nsamp <= 0 else a.nsamp
    lo, hi = a.start, (ns if a.stop <= 0 else min(a.stop, ns))
    print(f"{name}: rows Re {n1}, Im {n2}, A12B {n3}; npar {len(prior)}; samples {ns}", flush=True)
    t = time.time()
    with Pool(a.workers, initializer=init, initargs=(x, J, cov, prior, name), maxtasksperchild=50) as pool:
        res = pool.map(work, range(lo, hi), chunksize=8)
    if a.stop > 0 or a.start > 0:
        import pickle; pickle.dump(res, open(OUT + f"simul_{name}_{lo}_{hi}.pkl", "wb")); print("chunk saved", lo, hi); return
    pm = {k: np.array([r[0][k] for r in res]) for k in prior}
    chi2 = np.array([r[1] for r in res]); dof = np.array([r[2] for r in res]); cp = np.array([r[3] for r in res])
    ndata = n1 + n2 + n3
    chi2_data = chi2 - cp
    r_tv = chi2 / dof                          # Table V convention (priors count as data and parameters)
    r_dat = chi2_data / (ndata - len(prior))   # data-only chi2 over (rows - params)
    np.savez(OUT + f"simul_{name}.npz", names=list(prior), vals=np.array([pm[k] for k in prior]), chi2=chi2, dof=dof,
             chi2_prior=cp, ndata=ndata, npar=len(prior), crit=np.array([r[4] for r in res]))
    print(f"time {time.time()-t:.0f}s  dof(lsqfit)={dof[0]}  ndata={ndata}")
    print(f"chi2/dof (Table V convention) = {jk(r_tv)[0]:.3f}({jk(r_tv)[1]*1000:.0f}e-3)")
    print(f"chi2_data/(rows-npar)         = {jk(r_dat)[0]:.3f}({jk(r_dat)[1]*1000:.0f}e-3);  <prior chi2> = {cp.mean():.2f}")
    for k in prior:
        m, e = jk(pm[k]); print(f"  {k:>10} = {m:.4g} +- {e:.2g}   (prior {prior[k]})")

if __name__ == "__main__":
    ap = argparse.ArgumentParser(); sp = ap.add_subparsers(dest="cmd")
    f = sp.add_parser("fit"); f.add_argument("--model", required=True); f.add_argument("--nsamp", type=int, default=0)
    f.add_argument("--workers", type=int, default=8); f.add_argument("--start", type=int, default=0); f.add_argument("--stop", type=int, default=0)
    m = sp.add_parser("merge"); m.add_argument("--model", required=True); m.add_argument("--chunks", required=True)
    a = ap.parse_args()
    if a.cmd == "fit": cmd_fit(a)
    if a.cmd == "merge": cmd_merge(a)
