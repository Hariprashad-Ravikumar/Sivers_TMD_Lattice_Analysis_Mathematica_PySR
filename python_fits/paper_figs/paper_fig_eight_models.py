#!/opt/homebrew/anaconda3/bin/python
"""Deck pages 62-64: two rows, top = coupled power law (14)-(19), bottom = separable (11), (12) with (19) repeated. P_L=-2, b^2=9a^2, eta->infinity.
Coupled: paper_ft.evaluators on simul_CP_*_nb.npz; separable: paper_ft_simul_sep.transform on simul_EP_{lin,sqrt}_B.npz. Nothing refitted.
Letters in file names of the coupled fits are SWAPPED w.r.t. the deck (deck A = file _B)."""
import sys, os
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE, os.path.dirname(HERE)]
import numpy as np, matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
from scipy.integrate import quad
import paper_ft as pf, paper_style as ps, paper_ft_simul_sep as S
DECK = sys.argv[1]; mt = pf.massterm(); tz = getattr(np, "trapezoid", None) or np.trapz; O = ps.OKABE
def cp(f):
    z = np.load(S.OUT + f"simul_CP_{f}_nb.npz", allow_pickle=True); return {str(k): z["vals"][i] for i, k in enumerate(z["names"])}
def coupled(f):
    ev = pf.evaluators(cp(f), 9.0, -2)
    def c(x):
        re, im, a12 = ev(x[:, None]); f1 = 2 * (re - im); f1T = -2 * a12; return re, im, f1, f1T, mt * f1T / f1
    return c
sep = lambda m: (lambda x: S.transform(m, x, None))
TOP = [(14, "A linear", coupled("lin_B"), O["blue"], "-"), (15, "A square root", coupled("sqrt_B"), O["orange"], "-"), (16, "A quadratic", coupled("quad_B"), O["green"], "-"),
       (17, "B linear", coupled("lin_A"), O["vermillion"], "--"), (18, "B square root", coupled("sqrt_A"), O["pink"], "--"), (19, "B quadratic", coupled("quad_A"), "black", "-")]
BOT = [(11, "sep. linear", sep("EP_lin_B"), O["blue"], "-"), (12, "sep. square root", sep("EP_sqrt_B"), O["vermillion"], "-"), TOP[-1]]

# checks for the separable fits: closed forms vs numerical integral (jackknife means); r; first Mellin moment (all x)
for num, m in ((11, "EP_lin_B"), (12, "EP_sqrt_B")):
    P = S.load(m); mp = {k: np.array([v.mean()]) for k, v in P.items()}; worst = 0
    g = {k: S.gam_A(m, mp, k, None) for k in S.KEYS}; G = lambda k: g[k][0].item(); A = lambda k: g[k][1].item()
    for xv in (0.1, 0.3, 0.9):
        I = lambda f, w: quad(f, 0, np.inf, weight=w, wvar=xv, limlst=200)[0] / np.pi
        num_ = (I(lambda X: A("re") * np.exp(-G("re") * X), "cos"), I(lambda X: A("im") * X * np.exp(-G("im") * X), "sin"), -I(lambda X: A("reA12B") * np.exp(-G("reA12B") * X), "cos"))
        r_, i_, f1_, f1T_, _ = S.transform(m, [xv], None, P=mp)
        for u, v in zip((r_, i_, -f1T_ / 2), num_): worst = max(worst, abs(u.item() / v - 1))
    ints = []
    for lo, hi in ((-1, 0), (0, 1)):
        gr = np.linspace(lo, hi, 4001); gr[-1 if lo else 0] = -1e-12 if lo else 1e-12; ints.append(tz(S.transform(m, gr, None)[2], gr, axis=0))
    shift = S.MASS * S.gam_A(m, P, "reA12B", None)[1] / S.gam_A(m, P, "re", None)[1]
    print(f"({num}) numeric diff {worst:.1e}  r={pf.jackknife(ints[0]/ints[1])[0]:.3f}({pf.jackknife(ints[0]/ints[1])[1]:.3f})  moment {pf.jackknife(shift)[0]:.3f}({pf.jackknife(shift)[1]:.3f})", flush=True)

xf = np.linspace(-1, 1, 800); xp = np.linspace(0, 1, 201); xp[0] = 1e-12
cache = {n: (c(xf), c(xp)) for n, _, c, _, _ in TOP + BOT}
ps.apply()
def figure(name, idx, labels, pos=False):
    x = xp if pos else xf
    fig, axs = plt.subplots(2, 2, figsize=(11, 5.3), sharex=True)
    for row, models in enumerate((TOP, BOT)):
        for col, (i, yl) in enumerate(zip(idx, labels)):
            ax = axs[row, col]; w = x if (pos and col == 1) else np.ones_like(x)
            for num, lab, _, c, l in models:
                m, e = pf.jackknife(cache[num][1 if pos else 0][i]); base = num == 19
                ax.fill_between(x, w * (m - e), w * (m + e), color=c, alpha=0.30 if base else 0.14, lw=0, zorder=2 if base else 1)
                ax.plot(x, w * m, color=c, ls=l, lw=1.9 if base else 1.2, label=f"({num}) {lab}", zorder=4 if base else 3)
            ax.set_ylabel(yl, fontsize=11); ax.set_xlim(x[0] if not pos else 0, 1); ax.tick_params(labelsize=9)
            if pos: ax.set_ylim(bottom=0)
            if row == 1: ax.set_xlabel("$x$", fontsize=11)
    fig.tight_layout(rect=(0, 0, 0.83, 1))
    for row in (0, 1):
        h, l = axs[row, 0].get_legend_handles_labels(); p = axs[row, 1].get_position()
        fig.legend(h, l, loc="center left", bbox_to_anchor=(0.832, (p.y0 + p.y1) / 2), fontsize=9.5, frameon=False,
                   title="coupled" if row == 0 else "separable + (19)", title_fontsize=10)
    fig.savefig(f"{DECK}/{name}.pdf"); plt.close(fig)
figure("eight_ReIm", (0, 1), (r"$\tilde A^{[x]\mathrm{Re}}_{2B}$", r"$\tilde A^{[x]\mathrm{Im}}_{2B}$"))
figure("eight_f1_f1T", (2, 3), (r"$\tilde f_1^{(0)}(x)$", r"$\tilde f_{1T}^{\perp(1)}(x)$"))
figure("eight_sivers", (4, 4), (r"$\langle k_y\rangle_{TU}$ (GeV)", r"$x\,\langle k_y\rangle_{TU}$ (GeV)"), pos=True)
print("written", flush=True)
