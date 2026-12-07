#!/opt/homebrew/anaconda3/bin/python
"""
paper_fits_sep9.py -- all nine separable fits of Re A2B with c constant in eta (longitudinal profile in b_L P_L times transverse profile in |b|):

  longitudinal  E  exp(-c |b_L P_L|)          G  exp(-c (b_L P_L)^2)        P  (1 + c (b_L P_L)^2)^(-j)
  transverse    E  exp(-d |b|)                G  exp(-d b^2)                P  (1 + d b^2)^(-j)      (|b| = sqrt(b_L^2 + b_T^2), b^2 = b_L^2 + b_T^2)
  model = a exp(-f eta) * longitudinal * transverse; when both profiles are power laws the longitudinal exponent is j and the transverse one jT.

EE, PE and EP (key = longitudinal + transverse letter) are the constant-c fits of paper_fits_separable.py (files sep_EE0.npz, sep_PE0.npz, sep_EP0.npz) and are not refitted;
the other six (GE, GG, GP, EG, PG, PP) are fitted here with the same procedure (paper_fits.py / paper_fits_separable.py: lsqfit, svdcut 1e-12, no priors, covariance
(Ns-1)/Ns D D^T over all 2903 jackknife columns, rows with |b| >= 3a and 6 <= eta <= 10, dof = rows - parameters, one fit per jackknife column; a model is
reported as failed if any sample fails).

  python paper_fits_sep9.py fit    --pl 2 [--models GE,GG,...] [--workers 4] [--nsamp N] [--force]
  python paper_fits_sep9.py tables --pl 2
"""
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_v] = "1"
import argparse, sys, time, warnings
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import paper_fits as PF
import paper_fits_separable as SEP

LONG = dict(E=r"$e^{-c|b_LP_L|}$", G=r"$e^{-c(b_LP_L)^2}$", P=r"$[1+c(b_LP_L)^2]^{-j}$")
TRANS = dict(E=r"$e^{-d|\vect b|}$", G=r"$e^{-d\,b^2}$", P=r"$(1+d\,b^2)^{-j_T}$")
ALL9 = [l + t for l in "EGP" for t in "EGP"]
NEW6 = [k for k in ALL9 if k not in ("EE", "PE", "EP")]
CACHED = dict(EE="EE0", PE="PE0", EP="EP0")     # constant-c files of paper_fits_separable.py
ORDER = ["a", "c", "d", "f", "j", "jT"]


def model_names(key):
    l, t = key
    names = ["a", "c", "d", "f"]
    if l == "P":
        names.append("j")
    if t == "P":
        names.append("jT" if l == "P" else "j")
    return [x for x in ORDER if x in names]


def model_fn(key):
    l, t = key
    jl = "j"
    jt = "jT" if l == "P" else "j"

    def f(P, n, bl, bt, PL):
        x = bl * PL
        b2 = bl ** 2 + bt ** 2
        out = P["a"] * np.exp(-P["f"] * n)
        if l == "E":
            out = out * np.exp(-P["c"] * np.abs(x))
        elif l == "G":
            out = out * np.exp(-P["c"] * x ** 2)
        else:
            base = 1 + P["c"] * x ** 2
            if np.any(base <= 0):
                return np.full(len(bl), np.nan)
            out = out * base ** (-P[jl])
        if t == "E":
            out = out * np.exp(-P["d"] * np.sqrt(b2))
        elif t == "G":
            out = out * np.exp(-P["d"] * b2)
        else:
            base = 1 + P["d"] * b2
            if np.any(base <= 0):
                return np.full(len(bl), np.nan)
            out = out * base ** (-P[jt])
        return out
    return f


BASE = dict(a=3.0, f=0.45, j=2.0, jT=2.0)
CBASE = dict(E=0.1, G=0.005, P=0.1)     # starting c per longitudinal profile
DBASE = dict(E=0.3, G=0.03, P=0.08)     # starting d per transverse profile


def starts(key, nstart=120, seed=1):
    """base point, log-normal scatter around it, and wide log-uniform draws of c, d and the exponents (flat valleys of the Gaussian and power-law models)"""
    l, t = key
    names = model_names(key)
    base = dict(BASE, c=CBASE[l], d=DBASE[t])
    rng = np.random.default_rng(seed)
    out = [np.array([base[k] for k in names], float)]
    for i in range(nstart - 1):
        v = []
        for k in names:
            x = base[k] * np.exp(rng.normal(0, 0.6)) * (1 if rng.random() < 0.8 else -1)
            if i % 2:
                if k == "c":
                    x = 10 ** rng.uniform(-4, 1)
                if k == "d":
                    x = 10 ** rng.uniform(-3, 0)
                if k in ("j", "jT"):
                    x = 10 ** rng.uniform(-2, 0.8)
            v.append(x)
        out.append(np.array(v, float))
    return out


def fit_samples(key, pl, nsamp=None):
    warnings.filterwarnings("ignore")
    kin, S, cov = PF.load_amp("ReA2B", pl)
    names = model_names(key)
    f = model_fn(key)
    n, bl, bt = kin.T
    PL = -pl
    W = PF._whiten(cov)
    fn_vec = lambda p: f(dict(zip(names, p)), n, bl, bt, PL)
    fcn = lambda x, p: f({k: p[k] for k in names}, n, bl, bt, PL)
    best = PF.best_start(fn_vec, S[:, 0], W, starts(key))
    if best is None:
        return dict(key=key, ok=False, reason="no start converged")
    best = SEP.polish(fn_vec, S[:, 0], W, best)
    cur = {k: float(v) for k, v in zip(names, best.x)}
    Ns = S.shape[1] if nsamp is None else nsamp
    P, chi, dofs, failed, noconv = [], [], [], [], []
    for i in range(Ns):
        try:
            fit = SEP.lsq_fit_tight(fcn, S[:, i], cov, cur)
            if not np.all(np.isfinite(list(fit["pmean"].values()))) or not np.isfinite(fit["chi2"]):
                raise FloatingPointError("non-finite fit")
            P.append([fit["pmean"][k] for k in names]); chi.append(fit["chi2"] / fit["dof"]); dofs.append(fit["dof"])
            if not fit["stop"]:
                noconv.append(i)
        except Exception:
            failed.append(i)
    if failed or not P:
        return dict(key=key, ok=False, reason=f"{len(failed)} failed samples, first {failed[:5]}", fails=len(failed))
    P, chi = np.array(P), np.array(chi)
    pm, pe = PF.jackknife(P); cm, ce = PF.jackknife(chi)
    return dict(key=key, ok=True, names=names, pmean=pm, perr=pe, chi2=cm, chi2err=ce, dof=int(dofs[0]), nsamp=len(P), fails=0, noconv=len(noconv),
                chi2max=float(chi.max()), chi2med=float(np.median(chi)), start_cost=float(best.cost) * 2)


def _task(args):
    key, pl, nsamp = args
    t0 = time.time()
    r = fit_samples(key, pl, nsamp)
    r["secs"] = time.time() - t0
    return r


def run_pool(tasks, workers):
    import multiprocessing as mp
    ctx = mp.get_context("spawn")
    with ctx.Pool(workers, initializer=PF._init, maxtasksperchild=1) as pool:
        for r in pool.imap_unordered(_task, tasks, chunksize=1):
            yield r


def cmd_fit(a):
    keys = a.models.split(",") if a.models else NEW6
    od = PF.outdir(a.pl)
    todo = [k for k in keys if a.force or not os.path.exists(f"{od}/sep9_{k}.npz")]
    print(f"[sep9 fit] PL={-a.pl}: {len(todo)} models to run ({len(keys) - len(todo)} cached), workers={a.workers}", flush=True)
    for r in run_pool([(k, a.pl, a.nsamp) for k in todo], a.workers):
        if not r["ok"]:
            print(f"  {r['key']}: FAILED ({r.get('reason')})", flush=True)
            continue
        tmp = f"{od}/.tmp_sep9_{r['key']}.npz"
        np.savez(tmp, **r)
        os.replace(tmp, f"{od}/sep9_{r['key']}.npz")
        print(f"  {r['key']:3s} chi2/dof={r['chi2']:.3f}({r['chi2err']:.3f}) dof={r['dof']} samples={r['nsamp']} noconv={r['noconv']} "
              f"max/median chi2={r['chi2max']:.2f}/{r['chi2med']:.2f} {r['secs']:.0f}s", flush=True)


def load(od, key):
    fn = f"{od}/sep_{CACHED[key]}.npz" if key in CACHED else f"{od}/sep9_{key}.npz"
    return np.load(fn, allow_pickle=True) if os.path.exists(fn) else None


def cmd_tables(a):
    od = PF.outdir(a.pl)
    pls = f"P_L={-a.pl}"
    cols = ["a", "c", "d", "f", "j", "jT"]
    pname = dict(a="a", c="c", d="d", f="f", j="j", jT="j_T")
    L = [r"\begin{table*}",
         rf"\caption{{Separable fits of $\tAmp_{{2B}}^{{\text{{Re}}}}(b_L,b_T,\eta)$ at ${pls}$ ($|\vect b|\ge3a$, $6\le\eta\le10$) with $c$ constant in $\eta$, to $a\,e^{{-f\eta}}$ times a longitudinal profile in $b_LP_L$ times a transverse profile in $|\vect b|=\sqrt{{b^2}}$, $b^2=b_L^2+b_T^2$. "
         r"The Gaussian longitudinal profile has $c$ multiplying $(b_LP_L)^2$, so its $c$ cannot be compared directly with the $c$ of the exponential profile, which multiplies $|b_LP_L|$. "
         r"When both profiles are power laws the exponents are $j$ (longitudinal) and $j_T$ (transverse). "
         r"The $\chi^2/\mathrm{dof}$ is the correlated value, given as the jackknife mean (error).}",
         r"\label{tab:sep9_PL2}", r"\small", r"\begin{ruledtabular}",
         r"\begin{tabular}{l@{\hspace{4pt}}l" + r"@{\hspace{4pt}}c" * (len(cols) + 1) + "}",
         r"Longitudinal & Transverse & " + " & ".join(f"${pname[c]}$" for c in cols) + r" & $\chi^2/\mathrm{dof}$ \\", r"\hline"]
    for key in ALL9:
        z = load(od, key)
        lt, tt = LONG[key[0]], TRANS[key[1]]
        if z is None:
            L.append(f"{lt} & {tt} & " + " & ".join("---" for _ in cols) + r" & not run \\")
            continue
        nm = list(z["names"])
        cells = [(f"${PF.fmt_err(z['pmean'][nm.index(c)], z['perr'][nm.index(c)])}$" if c in nm else "") for c in cols]
        L.append(f"{lt} & {tt} & " + " & ".join(cells) + f" & ${PF.fmt_err(float(z['chi2']), float(z['chi2err']))}$ \\\\")
    L += [r"\end{tabular}", r"\end{ruledtabular}", r"\end{table*}"]
    open(f"{od}/table_sep9_PL{a.pl}.tex", "w").write("\n".join(L) + "\n")
    print(f"[sep9 tables] written to {od}/table_sep9_PL{a.pl}.tex", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["fit", "tables"])
    ap.add_argument("--pl", type=int, required=True)
    ap.add_argument("--models", default="")
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--nsamp", type=int, default=None)
    ap.add_argument("--force", action="store_true")
    a = ap.parse_args()
    {"fit": cmd_fit, "tables": cmd_tables}[a.cmd](a)


if __name__ == "__main__":
    main()
