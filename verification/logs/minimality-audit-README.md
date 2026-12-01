# Minimal counterexample audit: Beasley–Montanaro Conjecture 6.5
2026-11-30. Target: https://arxiv.org/html/2610.19962v1#S6

**Result:** computationally certified minimum order 10, with exactly one unordered nonisomorphic pair at order 10 in this enumeration. The pair is connected, has 11 edges and is specified by `verify10.py`. No Lean compilation or priority claim is made.

## Reproduce
Requires C++17 (GCC with OpenMP for the last scan), Python 3, networkx and numpy (previous audit; sympy optional). Graph codes encode edge (i,j), i<j, at bit j*(j-1)/2+i. The included prior audit reproduces n<=8. The generator for n=9 adds a minimum-degree vertex to each n=8 graph; the n=10 generator produces all graphs with <=22 edges. Every graph admits deletion of a minimum-degree vertex, so the restricted augmentation covers all isomorphism classes. Color refinement plus exact within-color permutations (n=9) or recursive individualization/refinement (n=10) gives canonical codes; skipping interchangeable twins is safe because swapping them is an automorphism. Complementation gives the other half at n=10 because 45 is odd. Counts match OEIS A000088.

```
g++ -O3 -std=c++17 graph9gen.cpp -o graph9gen
./graph9gen < graph8codes_all.txt > graph9.txt 2> gen9.log
g++ -O3 -std=c++17 scan.cpp -o scan
./scan 9 < graph9.txt > hits9.txt 2> scan9.log
g++ -O3 -std=c++17 graph10gen.cpp -o graph10gen
./graph10gen < graph9.txt > graph10_low.txt 2> gen10.log
sha256sum -c generated_graphs.sha256
g++ -O3 -fopenmp -std=c++17 filter10.cpp -o filter10
OMP_NUM_THREADS=4 ./filter10 < graph10_low.txt > hits10.txt 2> filter10.log
python verify10.py
python independent10.py
```

Generated n=9 and n=10 lists are omitted from the archive to save space; regenerate and compare the checksums. Pair ordering in the output can depend on sorting tie order / implementation. The included earlier audit zip contains full n<=8 methods, inputs, logs.

## Why the filter cannot discard an all-angle collision
Let t=tan(theta), z=t^2, a[x,j] count edge subsets of cardinality j with odd boundary x. Then P(x)=Q_x(z)/(1+z)^m, Q_x(z)=|sum_j a[x,j](it)^j|^2. The derivative of P(0) at z=0 is -m. Thus identical all-angle sector multisets imply identical m. Equality of polynomial multisets follows by choosing a z>0 outside the finite set of roots of differences of distinct polynomials in either graph. It implies equality of the following features:
- m and the number of odd-degree vertices (theta=pi/2).
- Number of 4-cycles (coefficient of z^2 of Q_0; twice the cycle count).
- Multiset over weight-2 masks {u,v} of (a1, a2^2 - 2*a1*a3), where a1 is adjacency, a2 the common-neighbor count, and a3 the number of length-three simple paths (only needed for edges). These are the z and z^2 coefficients.
- Counts of 0,1,2,3 perfect matchings in each induced 4-vertex subgraph, from the z^2 coefficient of Q_x for weight 4.
Hashing these features can only merge buckets, never split truly equal invariants. The 10-vertex search compares all graphs sharing the necessary filter key at t=2 modulo p=1000000009. The Walsh transforms compute Gaussian amplitudes and their conjugates in this field, normalized by 2^(2n)*5^m. The denominator is invertible. Equal exact probability multisets imply equal residues, and hence equal deterministic hash keys. Hash collisions can only produce extra candidates. Exactly one pair survives, independently verified via full integer polynomial multisets. The 9-vertex scan applies the modular test directly to all graphs.

## Explicit pair
Both graphs have triangles sharing vertex 9. The sorted degree profiles of the two triangles are [(2,2,5),(3,4,5)] versus [(2,3,5),(2,4,5)], proving nonisomorphism without software. `certificate10.tsv` lists the 48 distinct (weight, polynomial coefficient vector) rows and their multiplicities; total 1024. Two independent exact routines agree, and direct Gaussian-integer evaluation at five t values also agrees. Polynomial identities imply equality for every theta in [0,pi/2], including the endpoint by continuity.

Limitations: the minimality and uniqueness conclusions rely on exhaustive computation, not a machine-checked proof. Independent third-party reproduction and literature-priority review remain open.
