#!/opt/homebrew/anaconda3/bin/python
"""Simultaneous fits (Re A2B, Im A2B, Re A12B, P_L=-2) of the COUPLED POWER LAW with eta-dependent c, same data/covariance/cuts/chi2 convention as
paper_fits_simul_sep.py (Table V rows) and the same model and c>d reparametrization as the producer notebook
save_h5_A12B_A2B/SimultaniousFit/SimultaneousFit_A12bA2B.ipynb (cell 4, which wrote FitParams_SimulFit_..._PL-2.h5).

Per amplitude (bL, bT lattice units, b_mag^2 = bL^2+bT^2):
  Re  : a exp(-f eta) / {1 + [d + c g(eta)] bL^2 + d bT^2}^j
  Im  : a bL exp(-f eta) / {same}^j            (odd in bL; NOTE bL, not bL*P_L)
  A12B: -a exp(-f eta) / {same}^j
  c = d + exp(log_delta_c)  (c>d by construction; physical c is saved);  g = 1-k1/eta ('lin'), 1-k1/sqrt(eta) ('sqrt'),
  1-k1/eta-k2/eta^2 ('quad'), 1 ('const').  Variant A: g in Re A2B only (Im, A12B use g=1);  B: same g shape in all three.
Priors: exactly those of the notebook (cell 4) for every form: Gaussian, width 0.05 on f, k1_re, k2_re and a, d, j of every amplitude, width 2 on log_delta_c;
centres f=0.5; Re a=4.01,d=0.094,j=2.06; Im a=0.26,d=0.2,j=1; A12B a=0.6,d=0.02,j=2; log_delta_c -2.95,-2.30,-4.0; quad k1=12.27,k2=-36.2.
Only k1 of lin/sqrt has no notebook value: it is set by match_k (least-squares match of g to the chosen quad g over eta=6..10). Variant B: Im A2B and
Re A12B use the same k centres and widths as Re A2B.
Usage: paper_fits_simul_cp.py fit --model CP_quad_A [--start i --stop j] [--workers 8] [--nsamp N]
       paper_fits_simul_cp.py merge --model CP_quad_A --chunks 0_1000,1000_2000,2000_2903"""
import sys, os, argparse, time, warnings, json, pickle
os.environ["OMP_NUM_THREADS"] = "1"; os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np, gvar as gv, lsqfit
from multiprocessing import Pool
warnings.filterwarnings("ignore")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import paper_fits_simul_sep as S

OUT = S.OUT; KEYS = ("re", "im", "reA12B"); NAMES = {"re": "Re", "im": "Im", "reA12B": "ReA12B"}
LOGC = {"re": (-2.95, 2.0), "im": (-2.30, 2.0), "reA12B": (-4.0, 2.0)}

def sfx():
    """output-name suffix: none for P_L=-2 (existing files), _PL3 / _PL4 ... otherwise"""
    return "" if S.PL == -2 else f"_PL{abs(S.PL)}"

def parse(name):
    fam, g, var = name.split("_"); assert fam == "CP"; return g, var

def shapes(g, var):
    return {"re": g, "im": g if var == "B" else "const", "reA12B": g if var == "B" else "const"}

def gfun(shape, k1, k2, eta):
    if shape == "const": return 1.0
    if shape == "lin": return 1 - k1 / eta
    if shape == "sqrt": return 1 - k1 / np.sqrt(eta)
    if shape == "quad": return 1 - k1 / eta - k2 / eta ** 2

def make_fcn(name):
    g, var = parse(name); sh = shapes(g, var)
    def fcn(x, p):
        out = {}
        for key, sgn, odd in (("re", 1, False), ("im", 1, True), ("reA12B", -1, False)):
            eta, bL, bT = x["eta_" + key], x["bL_" + key], x["bT_" + key]
            k1 = p["k1_" + key] if sh[key] != "const" else 0
            k2 = p["k2_" + key] if sh[key] == "quad" else 0
            d = p["d_" + key]; c = d + gv.exp(p["log_delta_c_" + key])
            den = (1 + (d + c * gfun(sh[key], k1, k2, eta)) * bL ** 2 + d * bT ** 2) ** p["j_" + key]
            val = p["a_" + key] * gv.exp(-p["f"] * eta) / den
            out[NAMES[key]] = sgn * (val * bL if odd else val)
        return out
    return fcn

def match_k(shape, k1=12.27, k2=-36.2, etas=(6, 7, 8, 9, 10)):
    """k1 of 'lin' or 'sqrt' by least squares so that g_shape(eta) best reproduces the chosen g_quad(eta)=1-12.27/eta+36.2/eta^2 over the fitted eta=6..10
    (c is the same on both sides: the notebook centre c=d+exp(log_delta_c)); closed form of min_k1 sum_eta (g_shape - g_quad)^2."""
    e = np.array(etas, float); gq = 1 - k1 / e - k2 / e ** 2
    u = 1 / e if shape == "lin" else 1 / np.sqrt(e)
    return float(-np.sum((gq - 1) * u) / np.sum(u * u))

def nb_prior(name):
    """notebook centres (producer notebook cell 4, the final fit of the paper) and widths for every form; only k1 of lin/sqrt has no notebook value:
    it is set by match_k.  Variant B: Im A2B and Re A12B get the same k centres and widths as Re A2B."""
    g, var = parse(name); sh = shapes(g, var); W = 0.05
    P = {"f": gv.gvar(0.5, W),
         "a_re": gv.gvar(4.01, W), "d_re": gv.gvar(0.094, W), "j_re": gv.gvar(2.06, W),
         "a_im": gv.gvar(0.26, W), "d_im": gv.gvar(0.2, W), "j_im": gv.gvar(1.0, W),
         "a_reA12B": gv.gvar(0.6, W), "d_reA12B": gv.gvar(0.02, W), "j_reA12B": gv.gvar(2.0, W)}
    for k in KEYS: P["log_delta_c_" + k] = gv.gvar(*LOGC[k])
    for k in KEYS:
        if sh[k] == "quad": P["k1_" + k] = gv.gvar(12.27, W); P["k2_" + k] = gv.gvar(-36.2, W)
        if sh[k] in ("lin", "sqrt"): P["k1_" + k] = gv.gvar(match_k(sh[k]), W)
    return P

def get_prior(name, kind="nb"):
    assert kind == "nb"; return nb_prior(name)

def setup(name):
    kre, jre = S.load(S.BASE + f"ReA2B_PL{S.PL}_jackknife_data.h5")
    kim, jim = S.load(S.BASE + f"ImA2B_PL{S.PL}_jackknife_data.h5", rm0=True)
    k12, j12 = S.load(S.BASE + f"ReA12B_PL{S.PL}_jackknife_data.h5")
    J = np.vstack([jre, jim, j12]); Ns = J.shape[1]
    D = J - J.mean(1, keepdims=True); cov = (Ns - 1) / Ns * D @ D.T
    x = {}
    for key, k in (("re", kre), ("im", kim), ("reA12B", k12)):
        x["eta_" + key] = k[:, 0]; x["bL_" + key] = k[:, 1]; x["bT_" + key] = k[:, 2]
    return x, J, cov, len(jre), len(jim), len(j12)

def split(y, n1, n2):
    return {"Re": y[:n1], "Im": y[n1:n1 + n2], "ReA12B": y[n1 + n2:]}

def phys(pm, name):
    """add physical c = d + exp(log_delta_c) to a dict of parameter means"""
    out = dict(pm)
    for k in KEYS: out["c_" + k] = pm["d_" + k] + np.exp(pm["log_delta_c_" + k])
    return out

G = {}
def init(x, J, cov, prior, name, n1, n2, p0):
    G.update(x=x, J=J, cov=cov, prior=prior, fcn=make_fcn(name), n1=n1, n2=n2, p0=p0, name=name)

def work(i):
    y = split(gv.gvar(G["J"][:, i], G["cov"]), G["n1"], G["n2"])
    fit = lsqfit.nonlinear_fit(data=(G["x"], y), prior=G["prior"], fcn=G["fcn"], p0=G["p0"], tol=(1e-8, 1e-8, 1e-8), debug=False)
    pm = {k: float(fit.pmean[k]) for k in G["prior"]}
    cp = sum(((pm[k] - G["prior"][k].mean) / G["prior"][k].sdev) ** 2 for k in G["prior"])
    return pm, fit.chi2, fit.dof, cp, fit.stopping_criterion

def central(name, prior):
    """one fit to the mean data (no jackknife); used for stage 1 and as warm start p0"""
    x, J, cov, n1, n2, n3 = setup(name)
    y = split(gv.gvar(J.mean(1), cov), n1, n2)
    best = None
    for tr in range(3):                       # restarts from perturbed prior means, keep lowest chi2
        rng = np.random.default_rng(tr)
        p0 = {k: v.mean + (0 if tr == 0 else 0.3 * v.sdev * rng.standard_normal()) for k, v in prior.items()}
        fit = lsqfit.nonlinear_fit(data=(x, y), prior=prior, fcn=make_fcn(name), p0=p0, tol=(1e-10, 1e-10, 1e-10), debug=False)
        if best is None or fit.chi2 < best.chi2: best = fit
    return best

def summarize(name, kind, res, prior, ndata):
    ks = list(prior); pm = {k: np.array([r[0][k] for r in res]) for k in ks}
    pp = phys({k: pm[k] for k in ks}, name)
    chi2 = np.array([r[1] for r in res]); dof = np.array([r[2] for r in res]); cp = np.array([r[3] for r in res])
    allk = list(pp)
    np.savez(OUT + f"simul_{name}_{kind}{sfx()}.npz", names=allk, vals=np.array([pp[k] for k in allk]), chi2=chi2, dof=dof,
             chi2_prior=cp, ndata=ndata, npar=len(prior), crit=np.array([r[4] for r in res]))
    r_tv = chi2 / dof; r_dat = (chi2 - cp) / (ndata - len(prior))
    print(f"{name} [{kind}]: N={len(res)} dof(lsqfit)={dof[0]} ndata={ndata}")
    print(f"chi2/dof (Table V convention) = {S.jk(r_tv)[0]:.3f}({S.jk(r_tv)[1]*1000:.0f}e-3)")
    print(f"chi2_data/(rows-npar)         = {S.jk(r_dat)[0]:.3f}({S.jk(r_dat)[1]*1000:.0f}e-3);  <prior chi2> = {cp.mean():.2f}")
    print(f"stopping criterion: {np.bincount([int(r[4]) for r in res])}")
    for k in allk:
        m, e = S.jk(pp[k]); print(f"  {k:>16} = {m:.4g} +- {e:.2g}")
    for k in KEYS:
        m, e = S.jk(pp["c_" + k] - pp["d_" + k]); print(f"  c-d {k:>8} = {m:.4g} +- {e:.2g}")

def cmd_fit(a):
    name = a.model; x, J, cov, n1, n2, n3 = setup(name); prior = get_prior(name, a.prior)
    c0 = central(name, prior); p0 = {k: float(c0.pmean[k]) for k in prior}
    ns = J.shape[1] if a.nsamp <= 0 else a.nsamp
    lo, hi = a.start, (ns if a.stop <= 0 else min(a.stop, ns))
    print(f"{name}[{a.prior}]: rows Re {n1}, Im {n2}, A12B {n3}; npar {len(prior)}; samples {lo}..{hi}; central chi2 {c0.chi2:.2f}", flush=True)
    t = time.time()
    with Pool(a.workers, initializer=init, initargs=(x, J, cov, prior, name, n1, n2, p0), maxtasksperchild=50) as pool:
        res = pool.map(work, range(lo, hi), chunksize=8)
    print(f"time {time.time()-t:.0f}s", flush=True)
    if a.stop > 0 or a.start > 0:
        pickle.dump(res, open(OUT + f"simul_{name}_{a.prior}{sfx()}_{lo}_{hi}.pkl", "wb")); print("chunk saved", lo, hi); return
    summarize(name, a.prior, res, prior, n1 + n2 + n3)

def cmd_merge(a):
    name = a.model; x, J, cov, n1, n2, n3 = setup(name); prior = get_prior(name, a.prior); res = []
    for c in a.chunks.split(","): res += pickle.load(open(OUT + f"simul_{name}_{a.prior}{sfx()}_{c}.pkl", "rb"))
    summarize(name, a.prior, res, prior, n1 + n2 + n3)

if __name__ == "__main__":
    ap = argparse.ArgumentParser(); ap.add_argument("--pl", type=int, default=2, help="1..4 -> P_L=-1..-4"); sp = ap.add_subparsers(dest="cmd")
    f = sp.add_parser("fit"); f.add_argument("--model", required=True); f.add_argument("--prior", default="nb", choices=["nb"])
    f.add_argument("--nsamp", type=int, default=0); f.add_argument("--workers", type=int, default=8)
    f.add_argument("--start", type=int, default=0); f.add_argument("--stop", type=int, default=0)
    m = sp.add_parser("merge"); m.add_argument("--model", required=True); m.add_argument("--prior", default="nb", choices=["nb"]); m.add_argument("--chunks", required=True)
    a = ap.parse_args(); S.PL = -a.pl
    {"fit": cmd_fit, "merge": cmd_merge}[a.cmd](a)
