"""The eleven-vertex tree witnesses from the original research archive."""
from collections import Counter
import networkx as nx
G=[(1,0),(1,2),(1,5),(1,6),(2,3),(2,4),(0,7),(7,8),(7,10),(8,9)]
H=[(5,0),(5,6),(5,8),(5,9),(0,1),(0,10),(1,2),(2,3),(2,4),(6,7)]
def counts(es):
    a=[(0,0)]
    for u,v in es:
        a += [(x^(1<<u)^(1<<v),k+1) for x,k in a]
    assert len({x for x,k in a})==1024
    return Counter((x.bit_count(),k) for x,k in a)
def main():
    a,b=nx.Graph(G),nx.Graph(H)
    assert len(a)==len(b)==11 and nx.is_tree(a) and nx.is_tree(b)
    assert not nx.is_isomorphic(a,b)
    assert max(dict(a.degree()).values())==max(dict(b.degree()).values())==4
    assert counts(G)==counts(H)
    print('PASS: 11-vertex nonisomorphic tree witnesses; identical boundary/size histograms; maximum degree four.')
if __name__=='__main__':main()
