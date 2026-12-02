# Tree-sector rigidity and an exact census of IQP multiplicity collisions

**Supplement version:** 0.1  
**Date:** 2026-12-02  
**Scope:** connected trees under the graph-encoded IQP circuit  
**Status:** one general sufficient criterion proved; one 11-vertex pair certified exactly; exhaustive finite census through 14 vertices completed.

## Abstract

For a tree, the edge-boundary map is injective. Consequently, each even-weight output has a unique edge-set preimage, and its IQP probability is a monomial in \(z=\tan^2\theta\). In particular, the weight-two output associated with vertices \(u,v\) has numerator \(z^{d_T(u,v)}\). This identifies each weight-two probability-signature class with a graph-distance class.

We prove a sufficient criterion for a single signature-discrepancy class to determine the entire pair-level parity-period space: if its discrepancy graph is connected and non-bipartite, then the only parity masks constant on that class are the two constant masks. For the existing 11-vertex tree collision, the class \((|x|,Q_x)=(2,z^3)\) has an 18-edge connected non-bipartite discrepancy graph. A 10-edge spanning tree and one additional edge closing a triangle give a compact 11-edge certificate. This one sector alone forces the pair-level period space to be \(\{0,\mathbf 1\}\).

We also exhaustively enumerate all 5,447 unlabelled trees on at most 14 vertices. The exact signature census finds 11 non-isomorphic collision pairs, with the first at 11 vertices. For all 11 pairs, the complete probability-multiplicity signatures agree exactly, the full pair-level period space is only global parity, and the union of weight-two discrepancy classes already determines that space. This is a finite census, not a theorem for arbitrary tree order.

## 1. Tree IQP signatures are joint boundary-weight enumerators

Let \(T=(V,E)\) be a tree with \(|V|=n\), so \(|E|=n-1\). For an edge set \(F\subseteq E\), write \(\partial F\in\mathbb F_2^V\) for its odd-degree boundary. The graph-encoded IQP circuit is

\[
U_T(\theta)=\prod_{uv\in E}e^{i\theta X_uX_v}.
\]

Expanding each edge gate gives

\[
\langle x|U_T(\theta)|0^V\rangle
=(\cos\theta)^{n-1}
\sum_{F:\partial F=x}(i\tan\theta)^{|F|}.
\]

Because a tree has trivial cycle space, the boundary map \(F\mapsto\partial F\) is injective. Its image is exactly the even-weight subspace. Thus every even-weight output \(x\) has a unique preimage \(F_x\), and

\[
P_T(x;\theta)
=(\cos^2\theta)^{n-1}z^{|F_x|},
\qquad z=\tan^2\theta,
\]
with the endpoint values understood from the equivalent polynomial expression \(\cos^{2(n-1-|F_x|)}\theta\sin^{2|F_x|}\theta\).

Therefore the exact probability-multiplicity signature of a tree is determined by the pair

\[
\bigl(|x|,|F_x|\bigr).
\]

For a weight-two output \(x=e_u+e_v\), the unique edge set with boundary \(\{u,v\}\) is the unique \(u\)-to-\(v\) path. Hence

\[
\boxed{Q_{T,e_u+e_v}(z)=z^{d_T(u,v)}.}
\]

So the weight-two sector records the graph's pairwise-distance classes exactly.

## 2. A general single-sector rigidity criterion

Let \(G,H\) be two graphs on the same labelled vertex set \(V\). For a signature \(\alpha\), let \(A_\alpha^G\) and \(A_\alpha^H\) be the sets of outputs having that signature in the two graphs, and define the discrepancy support

\[
X_\alpha=A_\alpha^G\triangle A_\alpha^H.
\]

The pair-level parity-period space is

\[
K_{G,H}=\left\{s\in\mathbb F_2^V:
 s\cdot x\text{ is constant as }x\text{ ranges over }X_\alpha
 \text{ for every }\alpha\right\}.
\]

For a fixed weight-two signature \(\alpha=(2,z^k)\), form a graph \(\Gamma_\alpha\) on \(V\) by placing an edge \(uv\) precisely when \(e_u+e_v\in X_\alpha\).

### Proposition 1 (connected non-bipartite sector criterion)

If \(\Gamma_\alpha\) is connected and non-bipartite, then

\[
\boxed{K_{G,H}=\operatorname{span}_{\mathbb F_2}\{\mathbf 1_V\}.}
\]

**Proof.** Let \(s\in K_{G,H}\). Since all outputs in \(X_\alpha\) have weight two, there is a constant \(c\in\mathbb F_2\) such that

\[
s_u+s_v=c\qquad(uv\in E(\Gamma_\alpha)).
\]

Sum this equality around an odd cycle of \(\Gamma_\alpha\). Every vertex value occurs twice, so the left side is zero, while the right side is \(c\) because the cycle length is odd. Thus \(c=0\). It follows that \(s_u=s_v\) along every edge of \(\Gamma_\alpha\). Connectedness forces \(s\) to be constant on all vertices. Conversely, \(\mathbf 1_V\) belongs to \(K_{G,H}\), since every output in a graph-encoded IQP circuit has even Hamming weight. Therefore the period space is exactly the two constant masks. \(\square\)

This proposition is a sufficient criterion. It does not assert that every tree collision contains such a connected non-bipartite weight-two class.

## 3. Application to the existing 11-vertex tree pair

The two trees are

\[
\begin{aligned}
E(G)=\{&01,07,12,15,16,23,24,78,7{10},89\},\\
E(H)=\{&01,05,0{10},12,23,24,56,58,59,67\}.
\end{aligned}
\]

Both are connected trees on 11 vertices and 10 edges. Their degree sequences agree and equal

\[
(4,3,3,2,2,1,1,1,1,1,1).
\]

However, the unique degree-four vertex has distances \(\{1,2\}\) to the two degree-three vertices in \(G\), and distances \(\{1,3\}\) in \(H\). This is an isomorphism invariant, so \(G\not\cong H\).

The exact edge-subset enumeration verifies that the complete histograms of \((|x|,|F_x|)\) agree. Thus their probability-multiplicity signatures agree for every \(\theta\), in every Hamming-weight sector.

### The \((2,z^3)\) discrepancy graph

For weight-two outputs, \(Q_{T,e_u+e_v}=z^{d_T(u,v)}\). Therefore the discrepancy graph \(\Gamma_3\) consists of the 18 unordered pairs whose distance is three in exactly one of the two trees:

\[
\begin{aligned}
E(\Gamma_3)=\{&07,09,16,19,1{10},25,27,2{10},35,36,45,46,\\
&57,67,6{10},78,79,8{10}\}.
\end{aligned}
\]

It contains the following spanning tree on all 11 vertices:

\[
\{07,09,27,57,67,78,19,2{10},35,45\},
\]

and also contains the additional edge \(79\). The three edges \(07,09,79\) form the odd triangle \(0-7-9-0\). Hence \(\Gamma_3\) is connected and non-bipartite.

By Proposition 1, the single signature class \((|x|,Q_x)=(2,z^3)\) already gives

\[
\boxed{K_{G,H}=\{0,2047\}=\operatorname{span}_{\mathbb F_2}\{\mathbf 1_{11}\}.}
\]

The finite certificate needs only the ten spanning-tree edges and the one triangle-closing edge. `lean/TreeSectorWitness.lean` checks the resulting 11-edge parity implication for all 2,048 masks. `code/verify_tree_sector.py` independently verifies the graph-distance class, the complete signature equality, the non-isomorphism invariant, and the full pair-level period space using exact integer arithmetic.

## 4. Exhaustive census of unlabelled trees through 14 vertices

The script `code/exhaustive_tree_census.py` uses NetworkX only to enumerate one representative of each unlabelled tree isomorphism class. For each tree, the circuit signature is computed independently by enumerating all edge subsets and using exact integer arithmetic. No floating-point probabilities are used.

| Vertices \(n\) | Unlabelled trees | Distinct exact signatures | Collision pairs |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 0 |
| 2 | 1 | 1 | 0 |
| 3 | 1 | 1 | 0 |
| 4 | 2 | 2 | 0 |
| 5 | 3 | 3 | 0 |
| 6 | 6 | 6 | 0 |
| 7 | 11 | 11 | 0 |
| 8 | 23 | 23 | 0 |
| 9 | 47 | 47 | 0 |
| 10 | 106 | 106 | 0 |
| 11 | 235 | 234 | 1 |
| 12 | 551 | 549 | 2 |
| 13 | 1,301 | 1,300 | 1 |
| 14 | 3,159 | 3,152 | 7 |
| **Total** | **5,447** | **5,436** | **11** |

For all 11 collision pairs found in this range:

1. the two trees are non-isomorphic;
2. their complete exact probability-multiplicity histograms agree;
3. the full pair-level period space is exactly global parity;
4. the union of all weight-two discrepancy classes already forces that period space;
5. in each pair, at least one single signature class has difference rank \(n-1\). The smallest such class has Hamming weight two in eight pairs and Hamming weight four in three pairs.

The ten pairs at orders 12, 13, and 14 are additional to the 11-vertex pair described in Section 3. Their explicit edge lists, exact signature-histogram hashes, period-space ranks, and selected forcing classes are stored in `data/exhaustive_tree_census_n14.json`.

**Scope limitation.** This is an exhaustive finite census through 14 vertices, not a proof that collisions exist at every larger order, nor a theorem classifying all tree collisions. NetworkX's unlabelled-tree generator is part of the finite search pipeline; the exact circuit signatures and GF(2) calculations are carried out by this repository's own code.

## 5. Relation to the IQP distinguishability conjecture

Beasley and Montanaro, in *Testing graph isomorphism using simple quantum circuits* (arXiv:2610.19962v1, 2026), define the probability multiplicity \(M_G^k(p)\) as the number of weight-\(k\) output strings having probability \(p\), and state Conjecture 6.5: every non-isomorphic graph pair should be distinguished by some \(\theta\), Hamming weight \(k\), and probability \(p\). The exact tree pairs here have identical polynomial probability-multiplicity signatures, so they provide exact counterexamples to that conjecture for the graph-encoded IQP family.

Their Definition 6.2 and Conjecture 6.5 are the relevant statements. The exact tree-signature equality established here is stronger than agreement on a finite angle grid: it gives the same probability multiplicities for every parameter value. This conclusion concerns only the probability-multiplicity invariant. It does not say that the complete labelled IQP output distributions are equal, and it does not contradict the paper's separate graph-reconstruction result from the full distribution.

## 6. Reproduction

Standard-library check for the main 11-vertex certificate:

```bash
python code/verify_tree_sector.py
```

Exhaustive unlabelled-tree census through 14 vertices:

```bash
python -m pip install -r requirements.txt
python code/exhaustive_tree_census.py
```

The Lean file checks only the finite parity-kernel implication of the 11-edge witness. It does not formalize the tree enumeration, graph distances, or full probability-multiplicity equality.
