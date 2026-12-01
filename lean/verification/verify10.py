"""Exact, independent verification of the minimal counterexample candidate."""
from collections import Counter, defaultdict
from itertools import combinations
CODES=(33571109601344,34105332858944)
def decode(c,n=10):
 return [(i,j) for j in range(1,n) for i in range(j) if c>>(j*(j-1)//2+i)&1]
def signature(edges,n=10):
 m=len(edges); a=[[0]*(m+1) for _ in range(1<<n)]
 for s in range(1<<m):
  x=0
  for j,(u,v) in enumerate(edges):
   if s>>j&1:x^=(1<<u)|(1<<v)
  a[x][s.bit_count()]+=1
 sig=Counter()
 for x,row in enumerate(a):
  q=[0]*(m+1)
  for j in range(m+1):
   for k in range(m+1):
    if (j+k)%2==0:q[(j+k)//2]+=row[j]*row[k]*(-1)**(((j-k)//2)%2)
  sig[(x.bit_count(),tuple(q))]+=1
 return sig
if __name__=='__main__':
 import networkx as nx
 e,f=map(decode,CODES);g,h=nx.Graph(e),nx.Graph(f);assert not nx.is_isomorphic(g,h)
 p,q=signature(e),signature(f)
 print('G',e,'H',f,sep='\n');print('nonisomorphic:',not nx.is_isomorphic(g,h));print('exact polynomial signatures equal:',p==q);print('distinct signature rows:',len(p),len(q));print('differing rows:',len(p-q),len(q-p));
 if p==q:
  print('PASS: all-angle collision');print('degree-5 to degree-4 distance',*[nx.shortest_path_length(z,next(i for i,d in z.degree() if d==5),next(i for i,d in z.degree() if d==4)) for z in (g,h)]);print('triangle vertex degree profiles',*[sorted(tuple(sorted(z.degree(i) for i in t)) for t in combinations(z.nodes(),3) if all(z.has_edge(i,j) for i,j in combinations(t,2))) for z in (g,h)])
 else:
  print('FAIL: modular collision only')

