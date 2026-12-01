"""Exact regression of the no-even-cycle criterion and return coefficient.
Requires networkx. All arithmetic is integer; no angle sampling in the
leading-term test. The separate t=2 test compares whole distributions.
"""
import networkx as nx
from collections import Counter


def even_cycles(g):
    # Count each undirected simple even cycle once: minimum vertex first,
    # with orientation fixed by comparing first and last neighbors.
    adj = {u: sorted(g[u]) for u in g}
    counts = Counter()
    for start in g:
        def dfs(path, used):
            u = path[-1]
            for v in adj[u]:
                if v == start:
                    if len(path) >= 4 and len(path) % 2 == 0 and path[1] < u:
                        counts[len(path)] += 1
                elif v > start and v not in used:
                    dfs(path + [v], used | {v})
        dfs([start], {start})
    return counts


def coefficient_rows(g):
    n = len(g)
    a = [[0] * (g.number_of_edges() + 1) for _ in range(1 << n)]
    a[0][0] = 1
    for j, (u,v) in enumerate(g.edges):
        e = (1 << u) ^ (1 << v)
        b = [row[:] for row in a]
        for x in range(1 << n):
            for k in range(j+1):
                b[x^e][k+1] += a[x][k]
        a = b
    return a


def qpoly(a):
    m = len(a)-1
    q = [0]*(m+1)
    for k in range(m+1):
        for j in range(m+1):
            if (j+k)%2 == 0:
                q[(j+k)//2] += (-1)**((j-k)//2 % 2)*a[j]*a[k]
    return q


def main():
    total, noeven, witheven = 0,0,0
    for graph in nx.graph_atlas_g():
        g = nx.convert_node_labels_to_integers(graph)
        cycles = even_cycles(g)
        rows = coefficient_rows(g)
        diff = [u-v for u,v in zip(qpoly(rows[0]), rows[0])]
        nz = next((j for j,v in enumerate(diff) if v),None)
        if not cycles:
            assert nz is None
            assert all(qpoly(a)==a for a in rows)
            noeven+=1
        else:
            r = min(cycles)//2
            assert nz==r and diff[r]==2*(-1)**r*cycles[2*r]
            witheven+=1
        # At t=2, exactly compare numerator values, same denominator 5**m.
        if not cycles:
            assert all(sum(q*4**j for j,q in enumerate(qpoly(a))) ==
                       sum(q*4**j for j,q in enumerate(a)) for a in rows)
        total+=1
    print(f'PASS: {total} Atlas graphs; {noeven} without even cycles, {witheven} with even cycles.')
    print('Exact leading return coefficient verified; all probability polynomials agree with the independent-flip model on no-even-cycle graphs.')
if __name__=='__main__': main()
