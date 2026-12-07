#!/opt/homebrew/anaconda3/bin/python
"""Same ratio r for the final model (saved h5 fits of the paper) at P_L=-1..-4."""
import sys; sys.path.insert(0,'/Users/hariprashadravikumar/Lattice_QCD_TMD_PhD/sivers_TMD_PhD_project/python_fits'); sys.path.insert(0,'/Users/hariprashadravikumar/Lattice_QCD_TMD_PhD/sivers_TMD_PhD_project/python_fits/paper_figs')
import numpy as np, paper_ft as pf
tz=getattr(np,"trapezoid",None) or np.trapz
def jk(a): a=np.asarray(a); n=len(a); m=a.mean(); return m,np.sqrt((n-1)/n*((a-m)**2).sum())
xp=np.linspace(0,1,4001); xp[0]=1e-12; xn=-xp[::-1]
for pl in (1,2,3,4):
    P=pf.params(pl); ev=pf.evaluators(P,9.0,-pl)
    f=lambda x:(lambda r:2*(r[0]-r[1]))(ev(x[:,None]))
    A=tz(f(xp),xp,axis=0); B=tz(f(xn),xn,axis=0)
    print("P_L=-%d  int[0,1]=%.3f(%.3f)  int[-1,0]=%.3f(%.3f)  diff=%.3f(%.3f)  ratio[-1,0]/[0,1]=%.3f(%.3f)"%(pl,*jk(A),*jk(B),*jk(A-B),*jk(B/A)))
