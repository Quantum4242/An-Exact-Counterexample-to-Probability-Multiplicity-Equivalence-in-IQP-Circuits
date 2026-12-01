"""Independent exact audit: enumerate all edge subsets, no nonstandard packages.
From any directory: python code/certificate.py (outputs beside the repository).
"""
from collections import Counter, defaultdict
from pathlib import Path
from math import comb
import csv
G = [(0,4),(5,6),(4,7),(1,8),(2,8),(7,8),(3,9),(5,9),(6,9),(7,9),(8,9)]
H = [(0,4),(1,7),(5,7),(2,8),(3,8),(6,8),(4,9),(5,9),(6,9),(7,9),(8,9)]
ROOT=Path(__file__).resolve().parents[1]
def fibers(edges):
    a=[[] for _ in range(1024)]
    for mask in range(1<<len(edges)):
        b=0
        for j,(u,v) in enumerate(edges):
            if mask>>j&1: b ^= (1<<u) ^ (1<<v)
        a[b].append(mask)
    return a

def rows(edges):
    return [tuple(sorted(mask.bit_count() for mask in row)) for row in fibers(edges)]

def signature(rows):
    return Counter((x.bit_count(),r) for x,r in enumerate(rows))

def connected(edges):
    reached={0}
    while True:
        enlarged=reached|{v for u,v in edges if u in reached}|{u for u,v in edges if v in reached}
        if enlarged==reached: return len(reached)==10
        reached=enlarged

def profiles(edges):
    adj=[set() for _ in range(10)]
    for u,v in edges: adj[u].add(v); adj[v].add(u)
    from itertools import combinations
    return sorted(tuple(sorted(len(adj[i]) for i in t)) for t in combinations(range(10),3) if all(v in adj[u] for u,v in combinations(t,2)))

def main():
    assert connected(G) and connected(H)
    assert profiles(G)!=profiles(H)
    a,b=rows(G),rows(H)
    assert all(len(r)==(4 if x.bit_count()%2==0 else 0) for row in (a,b) for x,r in enumerate(row))
    sa,sb=signature(a),signature(b)
    assert sa==sb
    assert len(sa)==48 and sum(sa.values())==1024
    for w in range(11): assert sum(n for (k,r),n in sa.items() if k==w)==comb(10,w)
    # Pair ordered labels in each common class; this is an independent witness,
    # not a claim that its order equals the archived Lean mate list.
    left,right=defaultdict(list),defaultdict(list)
    for x,r in enumerate(a): left[(x.bit_count(),r)].append(x)
    for x,r in enumerate(b): right[(x.bit_count(),r)].append(x)
    mate=[-1]*1024
    for key in left:
        for x,y in zip(left[key],right[key]): mate[x]=y
    assert sorted(mate)==list(range(1024))
    assert all((x.bit_count(),a[x])==(y.bit_count(),b[y]) for x,y in enumerate(mate))
    with (ROOT/'verification'/'size-signatures.tsv').open('w',newline='') as f:
        wr=csv.writer(f,delimiter='\t',lineterminator='\n');wr.writerow(['weight','edge_subset_sizes','multiplicity'])
        for (w,r),n in sorted(sa.items()): wr.writerow([w,','.join(map(str,r)) or '-',n])
    with (ROOT/'verification'/'independent-mate.tsv').open('w') as f:
        f.write('G_output\tH_output\n');f.writelines(f'{x}\t{y}\n' for x,y in enumerate(mate))
    # Compact even-weight table; odd-weight sectors are given in the text.
    with (ROOT/'paper'/'certificate-table.tex').open('w') as f:
        f.write('\\begin{tabular}{rlll}\\toprule\n$w$ & $\\boldsymbol{\\ell}:N$ & $\\boldsymbol{\\ell}:N$ & $\\boldsymbol{\\ell}:N$ \\\\\\midrule\n')
        for w in range(0,11,2):
            vals=[('$'+''.join('a' if j==10 else 'b' if j==11 else str(j) for j in r)+' : '+str(n)+'$') for (k,r),n in sorted(sa.items()) if k==w]
            for i in range(0,len(vals),3):
                f.write((str(w) if i==0 else '')+' & '+' & '.join((vals[i:i+3]+['']*3)[:3])+r' \\'+'\n')
            if w<10:f.write('\\midrule\n')
        f.write('\\bottomrule\\end{tabular}\n')
    print('PASS: connected graphs, distinct triangle profiles, all 2048 subsets per graph, 1024 outputs, 48 identical (weight, size tuple) classes.')
    print('Triangle degree profiles:',profiles(G),profiles(H))
    print('Independent fixed weight-preserving mate verified.')
if __name__=='__main__': main()
