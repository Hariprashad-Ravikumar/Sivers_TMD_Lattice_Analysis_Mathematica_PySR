#!/opt/homebrew/anaconda3/bin/python
"""Fourier transform to x of the separable simultaneous fits (paper_fits_simul_sep.py) at P_L=-2 and FIXED b^2 = 9 a^2,
transform variable lambda = b.P, normalization int dlambda/(2 pi) (paper definition; same as producer-notebook evaluators in paper_figs/paper_ft.py).
At fixed |b|=3a: EE -> A exp(-gamma|lam|) with A=a e^{-3d}; EP -> A=a (1+9d)^{-j}; gamma = c g(eta); Im has the odd factor lam, A12B the sign -.
Closed forms: re = A g/(pi(g^2+x^2)), im = A 2 g x/(pi(g^2+x^2)^2), a12 = -A g/(pi(g^2+x^2)); f1=2(re-im), f1T=-2 a12, <k_y>=MASS f1T/f1 (jackknife m_N hbar c/a, as the paper figures).
An amplitude with gamma<=0 in any jackknife column has no convergent transform -> NaN.  Usage: paper_ft_simul_sep.py [eta: inf|10]"""
import sys, numpy as np, h5py
ROOT = "/Users/hariprashadravikumar/Lattice_QCD_TMD_PhD/sivers_TMD_PhD_project/"
OUT = ROOT + "python_fits/paper_out/PL2/"
with h5py.File(ROOT + "save_h5_A12B_A2B/TMD_fit/h5data/MassN_Jackknife.h5") as f: MASS = f["PL_-1"][:] * (197.32698e-3 / 0.11403)
B2 = 9.0; KEYS = ("re", "im", "reA12B")
MODELS = [f"{f}_{s}_{v}" for f in ("EE", "EP") for s, v in (("quad", "A"), ("lin", "A"), ("sqrt", "A"), ("lin", "B"), ("sqrt", "B"))]

def jk(a, axis=-1):
    n = a.shape[axis]; m = a.mean(axis); return m, np.sqrt((n - 1) / n * ((a - np.expand_dims(m, axis)) ** 2).sum(axis))

def load(name):
    z = np.load(OUT + f"simul_{name}.npz", allow_pickle=True); return {str(k): z["vals"][i] for i, k in enumerate(z["names"])}

def gam_A(name, P, key, eta):
    fam, shp, var = name.split("_"); s = shp if (key == "re" or var == "B") else "const"
    g = 1.0
    if s != "const" and eta is not None:
        g = {"lin": lambda: 1 - P["k1_" + key] / eta, "sqrt": lambda: 1 - P["k1_" + key] / np.sqrt(eta),
             "quad": lambda: 1 - P["k1_" + key] / eta - P["k2_" + key] / eta ** 2}[s]()
    A = P["a_" + key] * (np.exp(-P["d_" + key] * np.sqrt(B2)) if fam == "EE" else (1 + P["d_" + key] * B2) ** (-P["j_" + key]))
    return P["c_" + key] * g * np.ones_like(P["f"]), A

def transform(name, x, eta, P=None):
    P = P or load(name); x = np.asarray(x, float)[:, None]; nan = np.full((x.shape[0], len(P["f"])), np.nan); out = {}
    for key in KEYS:
        g, A = gam_A(name, P, key, eta)
        if not (g > 0).all(): out[key] = nan; continue
        L = lambda: A[None, :] * g[None, :] / (np.pi * (g[None, :] ** 2 + x ** 2))
        out[key] = L() if key == "re" else (A[None, :] * 2 * g[None, :] * x / (np.pi * (g[None, :] ** 2 + x ** 2) ** 2) if key == "im" else -L())
    f1 = 2 * (out["re"] - out["im"]); f1T = -2 * out["reA12B"]
    return out["re"], out["im"], f1, f1T, MASS[None, :] * f1T / f1

def tail_f1(name, eta, P=None):
    """fraction of int f1 dx outside [-1,1] (closed forms, requires re and im defined)"""
    P = P or load(name); gr, Ar = gam_A(name, P, "re", eta); gi, Ai = gam_A(name, P, "im", eta)
    if not ((gr > 0).all() and (gi > 0).all()): return np.full(len(gr), np.nan)
    tot = 2 * Ar; inn = 2 * Ar * 2 * np.arctan(1 / gr) / np.pi - 0 * Ai   # Im is odd: integrates to zero over [-1,1] and [-inf,inf]
    return 1 - inn / tot

if __name__ == "__main__":
    for tag, eta in (("inf", None), ("10", 10.0)):
        print(f"\n===== eta = {tag}; P_L=-2, b^2=9 fixed (n/a = transform undefined: gamma<=0 in some column)")
        for m in MODELS:
            P = load(m); r = transform(m, [0.2, 0.6], eta, P); t = tail_f1(m, eta, P)
            def s(v, i): 
                a, e = jk(v[i]); return "n/a" if not np.isfinite(a) else f"{a:.3f}({e:.3f})"
            tm, te = jk(t)
            print(f"{m:10s} <k_y>(0.2)={s(r[4],0):>14s} (0.6)={s(r[4],1):>14s}  f1(0.6)={s(r[2],1):>14s}  f1 tail(|x|>1)={'n/a' if not np.isfinite(tm) else f'{tm:.3f}({te:.3f})'}")
