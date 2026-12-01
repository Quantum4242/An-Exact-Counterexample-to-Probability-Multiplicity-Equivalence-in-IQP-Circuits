"""Exact symbolic replay of the triangle/bridge generating function identity.
Requires SymPy. Also compares its coefficients with independent edge-subset enumeration.
"""
from itertools import product
from collections import Counter
from sympy import symbols, expand, Poly
from certificate import G,H,rows,signature
z,u,v=symbols('z u v')
Z=[1,z]
L=[1+u*z**2,z*(1+u)]
D=[1+(2*u+u**2)*z**2,z*(1+2*u)+u**2*z**3]
C=[D[0],z*(1+u+u**2)+u*z**3]
FG=FH=0
for a,b,c,d in product(range(2),repeat=4):
    p=a^b^c^d
    q=int(bool(a or b))+int(bool(c or d))
    FG+=v**q*Z[a]*Z[b]*C[c]*D[d]*L[p]
    FH+=v**q*Z[a]*L[b]*Z[c]*D[d]*C[p]
assert expand(FG-FH)==0
B=C[0]*L[0]*z**2+C[0]*L[1]*z-2*C[1]*L[0]*z-D[1]*L[0]*z+D[1]*L[1]
assert expand(B)==0
assert expand(FG-FH-v*(1-v)*C[0]*B)==0
assert expand(z*C[0]+D[1]-2*L[0]*L[1])==0
assert expand(z*C[0]-2*C[1]-D[1]+2*z*(1+u)**2)==0
# Verify the intermediate factorization before substituting actual branch polynomials.
cc0,cc1,dd0,dd1,ll0,ll1=symbols('C0 C1 D0 D1 L0 L1')
cg,ch=0,0
for a,b,c,d in product(range(2),repeat=4):
    p=a^b^c^d;q=int(bool(a or b))+int(bool(c or d))
    cg+=v**q*Z[a]*Z[b]*[cc0,cc1][c]*[dd0,dd1][d]*[ll0,ll1][p]
    ch+=v**q*Z[a]*[ll0,ll1][b]*Z[c]*[dd0,dd1][d]*[cc0,cc1][p]
bracket=cc0*dd0*ll0*z**2+cc0*dd0*ll1*z-cc0*dd1*ll0*z+cc0*dd1*ll1-2*cc1*dd0*ll0*z
assert expand(cg-ch-v*(1-v)*bracket)==0
r=symbols('r')
for F,es in [(FG,G),(FH,H)]:
    expected=Counter()
    for (w,b,q),multiplicity in Poly(F,z,u,v).terms():
        coeff=Poly(r**b*(1+r**3)**(2-q)*(r+r**2)**q,r)
        sizes=tuple(k for k in range(12) for _ in range(int(coeff.nth(k))))
        expected[(w,sizes)]+=int(multiplicity)
    actual=Counter({k:n for k,n in signature(rows(es)).items() if k[0]%2==0})
    assert expected==actual
    assert sum(expected.values())==512
print('PASS: 16-term symbolic identities, generic factorization, and both exact 512-output histograms.')
