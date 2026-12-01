import hashlib
from collections import defaultdict
import networkx as nx
import numpy as np
# All coefficient operations are exact int64: l1 norm of all subset counts is 2^m,
# and the l1 bound on quadratic products is 2^(2m) <= 2^56 for n<=8.
def signature(g):
 n=len(g);m=g.number_of_edges();N=1<<n
 assert 2*m<=62
 a=np.zeros((N,m+1),dtype=np.int64);a[0,0]=1;ix=np.arange(N)
 for u,v in g.edges():a[:,1:]+=a[ix^(1<<u)^(1<<v),:-1]
 ev=a[:,::2]*((-1)**np.arange((m+2)//2));od=a[:,1::2]*((-1)**np.arange((m+1)//2));q=np.zeros((N,m+1),dtype=np.int64)
 for i in range(ev.shape[1]):q[:,i:i+ev.shape[1]]+=ev[:,i,None]*ev
 for i in range(od.shape[1]):q[:,i+1:i+1+od.shape[1]]+=od[:,i,None]*od
 # Full sorted polynomial coefficient vectors, grouped by output weight.
 rows=np.column_stack((np.array([i.bit_count() for i in range(N)]),q));rows=rows[np.lexsort(rows.T[::-1])]
 return (m,rows.astype('<i8').tobytes())
def decode(code):
 g=nx.empty_graph(8)
 for j in range(1,8):
  for i in range(j):
   if code>>(j*(j-1)//2+i)&1:g.add_edge(i,j)
 return g
if __name__=='__main__':
 seen=defaultdict(list);hits=0
 from pathlib import Path
 for code in map(int,Path(__file__).with_name('graph8codes.txt').read_text().splitlines()):
  g=decode(code);m,s=signature(g);key=(m,hashlib.sha256(s).digest())
  for old in seen[key]:
   h=decode(old)
   if signature(h)==(m,s):
    assert not nx.is_isomorphic(g,h);hits+=1;print('COLLISION',old,code,list(h.edges()),list(g.edges()),flush=True)
  seen[key].append(code)
 print('connected n=8',sum(map(len,seen.values())),'collision pairs',hits,flush=True)
