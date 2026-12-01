# Analytic structure of the IQP counterexample
Target: Beasley–Montanaro, arXiv:2610.19962v1, Conjecture 6.5.

## 1. Exact classicalization criterion
For a simple graph G, set U=product exp(i theta X_u X_v) over edges. Independently select each edge with probability sin^2(theta), then return the odd-degree boundary of the selected subgraph. This classical distribution equals the IQP output at every theta iff G has no even simple cycle.

For S a vertex subset, conjugating Z_S by U cancels the gates outside the cut. The remaining expectation is the sum over even-degree edge subsets F of the cut of (i sin(2 theta))^|F| (cos(2 theta))^(|cut|-|F|). The sign convention for i does not matter because the cut is bipartite and every even-degree edge subset has even cardinality. The classical characteristic function is the empty-subset term alone. With no even cycle every cut is a forest. Conversely, alternate the vertices of any even cycle into S and its complement. The cut then contains a cycle. In the difference of characteristic functions the first nonzero Taylor coefficient comes from all shortest cycles of the cut, whose contributions have the same sign and nonzero magnitude. Fourier inversion finishes the proof. This is an equivalence for this independent-edge model, not a general classical simulation hardness result.

## 2. Analytic ten-vertex collision
Use the explicit edge lists in verify_structure.py. Both graphs consist of two triangles sharing a root and five bridges. The cycle space has independent generators the two triangle edge sets. Each coset has a unique representative that selects at most one edge per triangle. For a representative with b selected bridges and k nonempty triangle selections, putting p=sin^2(theta), its output probability is

p^b (1-p)^(5-b) [p(1-p)]^k [(1-p)^3+p^3]^(2-k).

This follows from the criterion above and summing independent classical edge-subset probabilities over each coset. Hence equality of the polynomial R(x,y,z)=sum x^|boundary| y^b z^k proves equality of the sector probability multisets, including the 512 odd-weight zero outputs.

Rooted parity pairs record x for each odd non-root vertex, y for each selected bridge, z for each nonempty triangle, separating cases by the root parity. Root gluing is (a,b)*(c,d)=(ac+bd,ad+bc). Closing the root applies f(a,b)=a+xb. Write E=(1,0), L=(1,xy), P=(1+x^2 y,xy(1+y)), D=L*L. These are the empty decoration, one leaf, length-two pendant path, and two leaves.

For a pair A=(a,b) write u=a+xb,u'=xa+b, similarly v,v' for B. A triangle with its non-root vertices decorated by A and B contributes T(A,B)=(uv+zu'v',z(u'v+uv')).

R_G=f(L*T(E,E)*T(P,D)), R_H=f(P*T(L,E)*T(D,E)). The identity below proves equality without enumerating the 512 representatives.

For L=(A,B), P=(C,J), D=(K,F), the difference of these two expressions is
-z(x^2-1)(z-1)[2x(AJ-BC)(K+xF)+(x^2-1)BF(C+xJ)].

For the specific L,P,D, AJ-BC=xy^2(1-x^2), BF=2x^2 y^2, and K+xF=C+xJ=1+2x^2 y+x^2 y^2. The bracket vanishes. The two triangle degree profiles differ: [(2,2,5),(3,4,5)] vs [(2,3,5),(2,4,5)], so the graphs are nonisomorphic. This analytic proof is independent of the earlier exhaustive search. Minimality still depends on that separate search.

## Reproduction
Python 3 with sympy and networkx. Run `python verify_structure.py`. The symbolic identity and representative enumeration are tested independently. The script also checks the criterion on the 1253 graphs of the NetworkX atlas, including the null graph, using exact Gaussian-integer arithmetic at tan(theta)=2. The finite tests supplement but do not replace the proof. No Lean compilation or priority claim.
