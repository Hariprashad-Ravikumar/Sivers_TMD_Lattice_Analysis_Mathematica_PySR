#!/opt/homebrew/anaconda3/bin/python
"""Refit, from the correct minimum, fits that had converged to false minima at P_L=-2 (same data, cuts, priors, covariance, jackknife):
 - single-amplitude Re A2B c(eta) forms P4, P5, W1 (paper_fits.py models; c in b_L^2 convention),
 - simultaneous Gaussian-in-P.b models GaussianPb_Expb, GaussianPb_PowerLawb (ansatz_simultaneousFit_python scripts; same priors,
   the best of several starting points on the mean data, instead of starting at the prior a_im=+0.26 where Im has the wrong sign).
Outputs paper_out/PL2/refit_<name>.npz; nothing else is overwritten."""
import os, sys, time, warnings
os.environ.update(OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", VECLIB_MAXIMUM_THREADS="1")
sys.dont_write_bytecode = True
import numpy as np, gvar as gv, lsqfit, multiprocessing as mp
import paper_fits as pf
warnings.filterwarnings("ignore")
ROOT = pf.ROOT; OUT = pf.outdir(2)
G = {}

def one_re(i):
    r = pf.lsq_fit(G["fcn"], G["S"][:, i], G["cov"], G["p0"])
    return [r["pmean"][k] for k in G["nm"]], r["chi2"] / r["dof"], bool(r["stop"])

def one_sim(i):
    gv.switch_gvar()
    try:
        y = gv.gvar(G["S"][:, i], G["cov"]); n1, n2 = G["n"]
        yd = {"Re": y[:n1], "Im": y[n1:n1 + n2], "ReA12B": y[n1 + n2:]}
        f = lsqfit.nonlinear_fit(data=(G["x"], yd), prior={k: gv.gvar(*v) for k, v in G["prior"].items()}, fcn=G["fcn"], p0=G["p0"], tol=(1e-8,) * 3)
        return [float(f.pmean[k]) for k in G["nm"]], float(f.chi2 / f.dof), bool(f.stopping_criterion)
    finally:
        gv.restore_gvar()

def run(name, worker):
    Ns = G["S"].shape[1]; res = []; t0 = time.time()
    with mp.get_context("fork").Pool(6) as pool:
        for r in pool.imap(worker, range(Ns), chunksize=10):
            res.append(r)
            if len(res) % 500 == 0: print(f"  {name}: {len(res)}/{Ns} {time.time() - t0:.0f}s", flush=True)
    P = np.array([r[0] for r in res]); chi = np.array([r[1] for r in res]); pm, pe = pf.jackknife(P); cm, ce = pf.jackknife(chi)
    print(f"{name} N={Ns} noconv={sum(not r[2] for r in res)} chi2/dof={pf.fmt_err(cm, ce)} chi2/dof range {chi.min():.3f}-{chi.max():.3f}")
    for k, m, e in zip(G["nm"], pm, pe):
        print(f"    {k:10s} {pf.fmt_err(m, e)}" + (f"   c/4 {pf.fmt_err(m / 4, e / 4)}" if k == "c" else ""), flush=True)
    np.savez(f"{OUT}/refit_{name}.npz", names=np.array(G["nm"]), samples=P, chi=chi)

if __name__ == "__main__":
    kin, S, cov = pf.load_amp("ReA2B", 2); n, l, t = kin.T
    starts = {"P4": dict(a=2.46, c=0.10029, d=0.064454, f=0.4833, k1=3.425, j=2.519),
              "P5": dict(a=2.4766, c=0.90242, d=0.066527, f=0.4821, k1=13.704, k2=-7.1168, nu=0.28584, j=2.4847),
              "W1": dict(a=2.4694, c=0.069757, d=0.064595, f=0.48381, k1=2.3984, k2=2.1224, j=2.5174)}
    for key, p0 in starts.items():
        m = pf.MODELS[key]; nm = m["names"]
        G.clear(); G.update(S=S, cov=cov, nm=nm, p0={k: p0[k] for k in nm}, fcn=lambda x, p, m=m, nm=nm: m["f"]({k: p[k] for k in nm}, n, l, t, -2))
        run(key, one_re)

    for model in ("GaussianPb_Expb", "GaussianPb_PowerLawb"):
        path = f"{ROOT}/ansatz_simultaneousFit_python/{model}/simultaneous_fit_{model}.py"
        ns = {"__name__": "ansatz"}; exec(compile(open(path).read(), path, "exec"), ns)
        cap = {}
        class Grab:
            def __init__(s, n, initializer, initargs, **k): cap["a"] = initargs
            def __enter__(s): return s
            def __exit__(s, *a): pass
            def map(s, f, it): raise StopIteration
        ns["Pool"] = Grab
        try: ns["FitSimultaneousA2B"](-2, 3, 6, 10)
        except StopIteration: pass
        x, J, C, prior = cap["a"]; nm = list(prior); fcn = ns["fcn"]
        n1, n2 = len(x["eta_re"]), len(x["eta_im"])
        y = gv.gvar(J.mean(1), C); yd = {"Re": y[:n1], "Im": y[n1:n1 + n2], "ReA12B": y[n1 + n2:]}
        base = {k: float(v.mean) for k, v in prior.items()}; rng = np.random.default_rng(3); best = None; tries = []
        tries.append(dict(base, a_im=-0.2, c_im=0.001))
        for it in range(40):
            q = {k: v * np.exp(rng.normal(0, 0.4)) for k, v in base.items()}
            q.update(a_im=rng.choice([-1, 1]) * rng.uniform(0.05, 0.4), c_im=rng.choice([0.0005, 0.01, 0.1, 0.4]), c_reA12B=rng.choice([0.0005, 0.02, 0.2]), c_re=rng.choice([0.01, 0.1, 0.4]))
            tries.append(q)
        for q in tries:
            try: f = lsqfit.nonlinear_fit(data=(x, yd), prior=prior, fcn=fcn, p0=q, tol=(1e-8,) * 3)
            except Exception: continue
            v = f.chi2 / f.dof
            if np.isfinite(v) and (best is None or v < best[0]): best = (v, {k: float(f.pmean[k]) for k in nm})
        print(model, "best mean-data chi2/dof", round(best[0], 4), {k: round(v, 5) for k, v in best[1].items()}, flush=True)
        G.clear(); G.update(S=J, cov=C, x=x, n=(n1, n2), nm=nm, fcn=fcn, p0=best[1], prior={k: (float(v.mean), float(v.sdev)) for k, v in prior.items()})
        del y, yd
        run(model, one_sim)
