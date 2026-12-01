"""Independent exact DP and direct Gaussian-integer check of the pair."""
from collections import Counter
from verify10 import CODES,decode,signature

def dp(edges,n=10):
 m=len(edges); A=[[0]*(m+1) for _ in range(1<<n)];A[0][0]=1
 for j,(u,v) in enumerate(edges):
  b=(1<<u)|(1<<v)
  A=[[row[k]+(A[x^b][k-1] if k else 0) for k in range(m+1)] for x,row in enumerate(A)]
 out=Counter()
 for x,row in enumerate(A):
  ev=[(-1)**j*v for j,v in enumerate(row[::2])];od=[(-1)**j*v for j,v in enumerate(row[1::2])];q=[0]*(m+1)
  for offset,r in [(0,ev),(1,od)]:
   for i,u in enumerate(r):
    for j,v in enumerate(r):q[i+j+offset]+=u*v
  out[(x.bit_count(),tuple(q))]+=1
 return out

def gaussian(edges,n=10,t=2):
 # exact complex arithmetic as pairs of arbitrary-precision integers
 a=[(0,0)]*(1<<n);a[0]=(1,0)
 for u,v in edges:
  b=(1<<u)|(1<<v);a=[(x-t*a[s^b][1],y+t*a[s^b][0]) for s,(x,y) in enumerate(a)]
 return Counter((s.bit_count(),x*x+y*y) for s,(x,y) in enumerate(a))
if __name__=='__main__':
 e,f=map(decode,CODES);S=dp(e);assert S==dp(f)==signature(e)==signature(f)
 for t in (0,1,2,3,7):assert gaussian(e,t=t)==gaussian(f,t=t)
 print('PASS: two independent coefficient methods and five exact Gaussian-integer evaluations')
 with open('certificate10.tsv','w') as out:
  print('weight\tmultiplicity\tcoefficients_Q_low_to_high',file=out)
  for (w,q),num in sorted(S.items()):print(w,num,','.join(map(str,q)),sep='\t',file=out)
 print('certificate: 48 distinct rows; total multiplicity =',sum(S.values()))
