#!/opt/homebrew/anaconda3/bin/python
"""Fourier transform and the antiquark criterion for the coupled-power-law global fits of paper_fits_simul_cp.py (P_L=-2, b^2=9 a^2, eta->infinity i.e. g=1).
Evaluators are paper_figs/paper_ft.py:evaluators (the producer-notebook Bessel evaluators, unchanged) fed with the physical parameters of the fit
(c = d + exp(log_delta_c) of every jackknife column).  Numbers as paper_criteria_numbers.py: grid linspace(-40,40,8001), f1=2(re-im), f1T=-2 a12,
antiquark fraction = int_{x<=-0.2} f1 / int f1, shift = m_N int f1T / int f1, m_N = jackknife MassN['PL_-1'] hbar c / a.
Usage: paper_ft_simul_cp.py [name_prior ...]   (default: every simul_CP_*.npz)"""
import sys, os, glob, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "paper_figs")); import paper_ft as pf
OUT = "/Users/hariprashadravikumar/Lattice_QCD_TMD_PhD/sivers_TMD_PhD_project/python_fits/paper_out/PL2/"
PL = 2
_tz = getattr(np, "trapezoid", None) or np.trapz
def jk(a):
    a = np.asarray(a); n = a.shape[-1]; m = a.mean(-1); return m, np.sqrt((n - 1) / n * ((a - m[..., None]) ** 2).sum(-1))
def load(tag):
    z = np.load(OUT + f"simul_{tag}.npz", allow_pickle=True); return {str(k): z["vals"][i] for i, k in enumerate(z["names"])}, z
def curves(tag, x):
    P, z = load(tag); ev = pf.evaluators(P, 9.0, -PL); re, im, a12 = ev(x[:, None]); return re, im, a12, z
def numbers(tag):
    x = np.linspace(-40, 40, 8001); x[np.abs(x) < 1e-9] = 1e-12
    re, im, a12, z = curves(tag, x); mt = pf.massterm(); f1 = 2 * (re - im); f1T = -2 * a12
    I = lambda f, m: _tz(f[m], x[m], axis=0)
    tot = I(f1, np.ones_like(x, bool)); anti = I(f1, x <= -0.2 + 1e-9)
    return dict(chi2=z["chi2"] / z["dof"], anti=anti / tot, shift=mt * I(f1T, np.ones_like(x, bool)) / tot, tot=tot)
if __name__ == "__main__":
    tags = sys.argv[1:] or [os.path.basename(f)[6:-4] for f in sorted(glob.glob(OUT + "simul_CP_*.npz"))]
    for t in tags:
        n = numbers(t); f = lambda v: "%.4f(%.4f)" % jk(v)
        print(f"{t:18s} chi2/dof={'%.3f(%.0fe-3)' % (jk(n['chi2'])[0], jk(n['chi2'])[1]*1000)}  antiquark={f(n['anti'])}  shift={'%.3f(%.3f)' % jk(n['shift'])} GeV  int f1={'%.3f(%.3f)' % jk(n['tot'])}")
