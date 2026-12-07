#!/opt/homebrew/anaconda3/bin/python
"""Antiquark-to-quark ratio r = int_{-1}^{0} f1 / int_{0}^{1} f1 and the difference (0,1)-(-1,0) of the coupled-power-law global fits at P_L=-2, b^2=9, eta->infinity (4001 points per half). Reads paper_out/PL2/simul_CP_<form>_nb.npz."""
import sys; sys.path.insert(0,'/Users/hariprashadravikumar/Lattice_QCD_TMD_PhD/sivers_TMD_PhD_project/python_fits')
import numpy as np, paper_ft_simul_cp as T
pf=T.pf; jk=T.jk; tz=T._tz
xp=np.linspace(0,1,4001); xp[0]=1e-12; xn=-xp[::-1]
def f1(P,x):
    re,im,a12=pf.evaluators(P,9.0,-2)(x[:,None]); return 2*(re-im), 2*re, 2*im
print("%-9s %-14s %-14s %-14s %-14s %-14s"%("form","int[0,1] f1","int[-1,0] f1","diff (0,1)-(-1,0)","[-1,0]/[0,1]","chi2/dof"))
for t in ["quad_A","lin_A","sqrt_A","const_A","lin_B","sqrt_B","quad_B"]:
    P,z=T.load(f"CP_{t}_nb")
    a,re_p,im_p=f1(P,xp); b,re_n,im_n=f1(P,xn)
    A=tz(a,xp,axis=0); B=tz(b,xn,axis=0)
    fm=lambda v:"%.3f(%.3f)"%jk(v)
    print("%-9s %-14s %-14s %-14s %-14s %-14s"%(t,fm(A),fm(B),fm(A-B),fm(B/A),"%.3f"%jk(z['chi2']/z['dof'])[0]))
    if t=="quad_A": print("   check: int_0^1 2Re = %s, int_-1^0 2Re = %s, diff of f1 = -4 int_0^1 Im: %s"%(fm(tz(re_p,xp,axis=0)),fm(tz(re_n,xn,axis=0)),fm(-2*tz(im_p,xp,axis=0)*2)))
