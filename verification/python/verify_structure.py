"""Symbolic verification of the 10-vertex pair; exact classical-vs-quantum check on atlas."""
from collections import Counter
from itertools import combinations
import sympy as s
import networkx as nx
x,y,z=s.symbols('x y z')
# A rooted parity pair records all vertices except root.
def mul(a,b):
    return (a[0]*b[0]+a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def tri(a,b):
    u=a[0]+x*a[1]; up=x*a[0]+a[1]
    v=b[0]+x*b[1]; vp=x*b[0]+b[1]
    return (u*v+z*up*vp,z*(up*v+u*vp))
def finish(a): return a[0]+x*a[1]
E=(1,0); L=(1,x*y); P=(1+x*x*y,x*y*(1+y)); D=mul(L,L)
G=[(0,4),(5,6),(4,7),(1,8),(2,8),(7,8),(3,9),(5,9),(6,9),(7,9),(8,9)]
H=[(0,4),(1,7),(5,7),(2,8),(3,8),(6,8),(4,9),(5,9),(6,9),(7,9),(8,9)]
g=finish(mul(mul(L,tri(E,E)),tri(P,D)))
h=finish(mul(mul(P,tri(L,E)),tri(D,E)))
assert s.expand(g-h)==0
# general identity
A,B,C,J,K,F=s.symbols('A B C J K F'); l=(A,B); p=(C,J); d=(K,F)
f=finish(mul(mul(l,tri(E,E)),tri(p,d)))-finish(mul(mul(p,tri(l,E)),tri(d,E)))
formula=-z*(x*x-1)*(z-1)*(2*x*(A*J-B*C)*(K+x*F)+(x*x-1)*B*F*(C+x*J))
assert s.expand(f-formula)==0
print('PASS: general rooted parity switch identity')
def reps(edges):
    graph=nx.Graph(edges); bridges=list(nx.bridges(graph)); cycles=nx.cycle_basis(graph)
    from itertools import product
    opts=[[0]+[(1<<a)|(1<<b) for a,b in zip(c,c[1:]+c[:1])] for c in cycles]
    count=Counter(); seen=set()
    for mask in range(1<<len(bridges)):
        base=0
        for i,(u,v) in enumerate(bridges):
            if mask>>i&1:base^=(1<<u)|(1<<v)
        for choice in product(*opts):
            w=base
            for a in choice:w^=a
            assert w not in seen;seen.add(w)
            count[w.bit_count(),mask.bit_count(),sum(a!=0 for a in choice)]+=1
    assert len(seen)==512
    return sum(n*x**a*y**b*z**c for (a,b,c),n in count.items())
assert s.expand(g-reps(G))==0 and s.expand(h-reps(H))==0
print('PASS: analytic formula agrees with independent representative enumeration (512 each)')
assert not nx.is_isomorphic(nx.Graph(G),nx.Graph(H))
print('PASS: nonisomorphic')
def check(graph,t=2):
    n=len(graph); size=1<<n
    q=[(0,0)]*size;q[0]=(1,0);p=[0]*size;p[0]=1
    for u,v in graph.edges:
        b=(1<<u)|(1<<v)
        q=[(a-t*q[j^b][1],c+t*q[j^b][0]) for j,(a,c) in enumerate(q)]
        p=[a+t*t*p[j^b] for j,a in enumerate(p)]
    equal=all(a*a+b*b==c for (a,b),c in zip(q,p))
    odd_cactus=all(len(block)==2 or (len(block)%2==1 and all(d==2 for _,d in graph.subgraph(block).degree())) for block in nx.biconnected_components(graph))
    return equal,odd_cactus
counts=Counter()
for graph in nx.graph_atlas_g():
    a,b=check(graph);assert a==b,(graph,a,b);counts[a]+=1
print('PASS: exact t=2 comparison on all',sum(counts.values()),'atlas graphs (including empty graph); matches:',counts[True],'; differs:',counts[False])
