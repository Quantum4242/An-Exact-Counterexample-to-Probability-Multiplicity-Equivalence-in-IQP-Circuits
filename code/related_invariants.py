"""Exact bivariate cut/weight counts and a contrast example, standard library."""
from collections import Counter
from certificate import G,H
A=[(0,1),(0,4),(1,2),(1,4),(2,3),(3,6),(4,5)]
B=[(0,4),(1,2),(1,3),(1,4),(2,5),(2,6),(5,6)]
def ising(n,es):
    return Counter((x.bit_count(),sum(((x>>u)^(x>>v))&1 for u,v in es)) for x in range(1<<n))
def probs(n,es,w):
    a=[[0,0] for _ in range(1<<n)]
    for mask in range(1<<len(es)):
        x=0;k=mask.bit_count()
        for j,(u,v) in enumerate(es):
            if mask>>j&1:x^=(1<<u)^(1<<v)
        a[x][k%2]+=(-1)**(k//2)*2**k
    return Counter(r*r+i*i for x,(r,i) in enumerate(a) if x.bit_count()==w)
assert ising(10,G)==ising(10,H)
assert ising(7,A)==ising(7,B)
a,b=probs(7,A,2),probs(7,B,2)
assert a[5120]==1 and b[5120]==0
print('PASS: both graph pairs have identical bivariate Ising polynomials.')
print('At tan(theta)=2, sector w=2, numerator 5120 over 5^7 occurs once for A and zero times for B.')
print('A:', sorted(a.items())); print('B:',sorted(b.items()))
