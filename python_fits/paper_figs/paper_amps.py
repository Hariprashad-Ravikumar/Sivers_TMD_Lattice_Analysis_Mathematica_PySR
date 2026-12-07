#!/opt/homebrew/anaconda3/bin/python
"""Amplitude data panels (one PDF each): 3D (eta, b_L, A coloured by b_T, as in the thesis) and the eta=8 slice (A vs b_L coloured by b_T).
Data and jackknife as in Plot_Amps.py (jackknife over all samples). Usage: paper_amps.py [--pl 1 2 3 4] [--amps ReA2B ...]"""
import os, sys, argparse
import numpy as np, h5py
import matplotlib.pyplot as plt
from matplotlib import cm, colors as mc
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import paper_style as ps

FS = 10     # all text in the amplitude panels is 10 pt, the size of the body text of the paper
ROOT = "/Users/hariprashadravikumar/Lattice_QCD_TMD_PhD/sivers_TMD_PhD_project"
H5 = f"{ROOT}/save_h5_A12B_A2B"
OUT = f"{ROOT}/python_fits/paper_figs/out/amps"
AMPL = {"ReA2B": r"$\tilde A^{\mathrm{Re}}_{2B}$", "ImA2B": r"$\tilde A^{\mathrm{Im}}_{2B}$", "ReA12B": r"$\tilde A^{\mathrm{Re}}_{12B}$", "ImA12B": r"$\tilde A^{\mathrm{Im}}_{12B}$"}
# every P_L uses the same figure: rows = (ReA2B, ImA2B, ReA12B), columns = (3D, eta=8 slice) -> (a)..(f).
# ImA12B: P_L=-2 has its own one-column figure (3D (a) over eta=8 (b)); P_L=-1,-3,-4 share one figure,
# rows = P_L (-1, -3, -4), columns = (3D, eta=8) -> (a)..(f).
def tag(amp, pl, kind):
    k = 0 if kind == "3d" else 1
    if amp == "ImA12B":
        row = 0 if pl == 2 else [1, 3, 4].index(pl)
    else:
        row = ["ReA2B", "ImA2B", "ReA12B"].index(amp)
    return "(" + "abcdef"[2 * row + k] + ")"


def load(amp, pl):
    d = np.array(h5py.File(f"{H5}/{amp}_PL-{pl}_jackknife_data.h5", "r")["Dataset1"])
    eta, bL, bT, S = d[:, 0], d[:, 1], d[:, 2], d[:, 3:]
    n = S.shape[1]; m = S.mean(1); e = np.sqrt((n - 1) / n * ((S - m[:, None]) ** 2).sum(1))
    return dict(eta=eta, bL=bL, bT=bT, mean=m, err=e)


def cbar_bt(fig, bts, rect):
    cols = [ps.BT_COLORS[int(b)] for b in bts]            # one fixed colour per signed b_T
    cm_ = mc.ListedColormap(cols)
    norm = mc.BoundaryNorm(np.append(bts, bts[-1] + 1) - 0.5, cm_.N)
    cax = fig.add_axes(rect)
    cb = fig.colorbar(cm.ScalarMappable(norm=norm, cmap=cm_), cax=cax, ticks=bts)     # a tick on every b_T so the blocks can be counted
    cb.ax.set_title(r"$b_T/a$", fontsize=FS, pad=3); cb.ax.tick_params(labelsize=FS, length=2, pad=1.5)
    return {b: cols[i] for i, b in enumerate(bts)}


def panel3d(amp, pl):
    D = load(amp, pl); fig = plt.figure(figsize=(ps.W, ps.H)); ps.apply()
    bts = np.unique(D["bT"]); ax = fig.add_axes([-0.04, 0.0, 0.80, 1.0], projection="3d")
    cmap = cbar_bt(fig, bts, [0.90, 0.20, 0.028, 0.56])
    for b in bts:
        m = D["bT"] == b
        ax.scatter(D["eta"][m], D["bL"][m], D["mean"][m], color=cmap[b], s=9, edgecolors="k", linewidths=0.2, depthshade=False)
        for x_, y_, z_, e_ in zip(D["eta"][m], D["bL"][m], D["mean"][m], D["err"][m]):
            ax.plot([x_, x_], [y_, y_], [z_ - e_, z_ + e_], color=cmap[b], lw=0.6, alpha=0.6)
    ax.set_xlabel(r"$\eta|v|/a$", fontsize=FS, labelpad=-2); ax.set_ylabel(r"$b_L/a$", fontsize=FS, labelpad=-2)
    ax.set_zlabel(AMPL[amp], fontsize=FS, labelpad=-6)
    ax.tick_params(labelsize=FS, pad=-3); ax.view_init(elev=20, azim=-50)
    ax.set_box_aspect((1, 1.05, 0.8), zoom=1.0)
    fig.text(0.015, 0.975, tag(amp, pl, "3d"), va="top", ha="left", fontsize=FS, fontweight="bold")
    ps.save(fig, f"{OUT}/amp3d_{amp}_PL{pl}.pdf")


def panel2d(amp, pl, eta=8):
    D = load(amp, pl); fig, ax = ps.new_panel(); ax.set_position([0.185, 0.175, 0.64, 0.70]); fig.text(0.015, 0.975, tag(amp, pl, "2d"), va="top", ha="left", fontsize=FS, fontweight="bold")
    sel = np.isclose(D["eta"], eta); bts = np.unique(D["bT"][sel])
    cmap = cbar_bt(fig, bts, [0.875, 0.175, 0.03, 0.70])
    for b in bts:
        m = sel & (D["bT"] == b)
        ax.errorbar(D["bL"][m], D["mean"][m], D["err"][m], fmt="o", color=cmap[b], ms=3.2, mec="k", mew=0.2, elinewidth=0.8, capsize=1.5)
    ax.set_xlabel(r"$b_L/a$", fontsize=FS); ax.set_ylabel(AMPL[amp], fontsize=FS); ax.tick_params(labelsize=FS)
    ps.save(fig, f"{OUT}/amp2d_eta{eta}_{amp}_PL{pl}.pdf")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(); ap.add_argument("--pl", type=int, nargs="*", default=[1, 2, 3, 4]); ap.add_argument("--amps", nargs="*", default=list(AMPL)); a = ap.parse_args()
    os.makedirs(OUT, exist_ok=True)
    for pl in a.pl:
        for amp in a.amps:
            panel3d(amp, pl); panel2d(amp, pl)
        print("PL", pl, "done")
