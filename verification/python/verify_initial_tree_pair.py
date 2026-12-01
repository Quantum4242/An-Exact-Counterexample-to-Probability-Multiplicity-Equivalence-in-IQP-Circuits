"""Exact reproduction of counterexamples to arXiv:2610.19962v1, Conj. 6.5.
Python 3.10+, networkx, numpy. No floating-point probability arithmetic.
The int64 general routine is used only for small graphs (m <= 21).
"""
import argparse
from collections import Counter, defaultdict
import networkx as nx
import numpy as np

G = [(1,0),(1,2),(1,5),(1,6),(2,3),(2,4),(0,7),(7,8),(7,10),(8,9)]
H = [(5,0),(5,6),(5,8),(5,9),(0,1),(0,10),(1,2),(2,3),(2,4),(6,7)]

def boundary_counts(edges):
    a = [(0,0)]
    for u,v in edges:
        a += [(mask ^ (1<<u) ^ (1<<v), k+1) for mask,k in a]
    assert len({mask for mask,k in a}) == len(a), 'requires forest'
    return Counter((mask.bit_count(), k) for mask,k in a)

def ising_counts(edges,n):
    return Counter((s.bit_count(), sum(((s>>u)^(s>>v))&1 for u,v in edges)) for s in range(1<<n))

def signature(g):
    # a[x,k] is the number of edge subsets of size k with odd boundary x.
    g=nx.convert_node_labels_to_integers(g)
    n=len(g);m=g.number_of_edges(); N=1<<n
    assert m<=21, 'int64 bound for this verifier'
    a=np.zeros((N,m+1),dtype=np.int64);a[0,0]=1
    ix=np.arange(N)
    for u,v in g.edges():
        a[:,1:] += a[ix^(1<<u)^(1<<v),:-1]
    # z=tan(theta)^2. Probability = numerator(z)/(1+z)^m.
    ev=a[:,::2]*((-1)**np.arange((m+2)//2))
    od=a[:,1::2]*((-1)**np.arange((m+1)//2))
    q=np.zeros((N,m+1),dtype=np.int64)
    for i in range(ev.shape[1]): q[:,i:i+ev.shape[1]] += ev[:,i,None]*ev
    for i in range(od.shape[1]): q[:,i+1:i+1+od.shape[1]] += od[:,i,None]*od
    return m,tuple(sorted((i.bit_count(),*map(int,r)) for i,r in enumerate(q)))

def check_pair():
    g,h=nx.Graph(G),nx.Graph(H)
    assert nx.is_tree(g) and nx.is_tree(h) and not nx.is_isomorphic(g,h)
    c=boundary_counts(G); assert c==boundary_counts(H) and sum(c.values())==1024
    assert ising_counts(G,11)==ising_counts(H,11)
    assert signature(g)==signature(h)
    for k in range(0,12,2):print(k, [c[k,j] for j in range(11)])
    print('PASS: explicit pair, boundary counts, Ising cut counts, probability polynomials')

def trees():
    for n in range(2,12):
        seen=Counter(tuple(sorted(boundary_counts(t.edges()).items())) for t in nx.nonisomorphic_trees(n))
        print('trees', n, sum(seen.values()), sum(k*(k-1)//2 for k in seen.values()))

def atlas():
    seen=Counter((len(g),signature(g)) for g in nx.graph_atlas_g() if len(g) and nx.is_connected(g))
    for n in range(1,8):
        counts=[v for (order,_),v in seen.items() if order==n]
        print('connected atlas', n,sum(counts),sum(k*(k-1)//2 for k in counts))

def unicyclic():
    for n in range(3,11):
        reps=defaultdict(list); seen=Counter()
        for t in nx.nonisomorphic_trees(n):
            for u,v in nx.non_edges(t):
                g=t.copy();g.add_edge(u,v)
                wh=nx.weisfeiler_lehman_graph_hash(g,iterations=n)
                if any(nx.is_isomorphic(g,h) for h in reps[wh]):continue
                reps[wh].append(g);seen[signature(g)]+=1
        print('unicyclic',n,sum(seen.values()),sum(k*(k-1)//2 for k in seen.values()))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--unicyclic',action='store_true');args=p.parse_args()
    check_pair();trees();atlas()
    if args.unicyclic:unicyclic()
