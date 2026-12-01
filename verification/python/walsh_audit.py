import hashlib
from collections import defaultdict
from pathlib import Path
import networkx as nx
import numpy as np
from exact_graph8 import decode,signature
P=1000000009
I=430477711
# use a deterministic square root of -1 in this field (computed once).
if I*I%P!=P-1:
 import sympy
 I=int(sympy.sqrt_mod(-1,P))
assert I*I%P==P-1
T=2

def wht(x):
 x=x.copy();h=1
 while h<len(x):
  a=x.reshape(-1,2*h);l=a[:,:h].copy();r=a[:,h:].copy();a[:,:h]=(l+r)%P;a[:,h:]=(l-r)%P;h*=2
 return x

def sig(g):
 n=len(g);m=g.number_of_edges();x=np.arange(1<<n,dtype=np.int64);cut=np.zeros_like(x)
 for u,v in g.edges():cut+=((x>>u)^(x>>v))&1
 f=np.array([pow((1+I*T)%P,m-k,P)*pow((1-I*T)%P,k,P)%P for k in range(m+1)],dtype=np.int64)
 a=wht(f[cut]);b=wht(f[m-cut]);norm=pow((pow(2,2*n,P)*pow(1+T*T,m,P))%P,-1,P)
 pr=(a*b%P)*norm%P
 w=np.array([int(k).bit_count() for k in x]);return tuple(tuple(sorted(pr[w==k].tolist())) for k in range(n+1))

if __name__=='__main__':
 from verify_iqp import G,H
 assert sig(nx.Graph(G))==sig(nx.Graph(H))
 for n in range(1,9):
  graphs=(decode(int(c)) for c in Path(__file__).with_name('graph8codes_all.txt').read_text().splitlines()) if n==8 else (g for g in nx.graph_atlas_g() if len(g)==n)
  seen=defaultdict(list);exact_hits=0;mod_hits=0;count=0
  for g in graphs:
   count+=1;k=hashlib.sha256(repr(sig(g)).encode()).digest()
   for h in seen[k]:
    if sig(h)!=sig(g):continue
    mod_hits+=1
    if signature(h)==signature(g):
     exact_hits+=1;print('EXACT HIT',list(h.edges()),list(g.edges()),flush=True)
   seen[k].append(g)
  print(n,count,'modular candidate pairs',mod_hits,'exact hits',exact_hits,flush=True)
