# Exact Probability-Multiplicity Collision for Nonisomorphic Graphs in IQP Circuits

**Status:** preliminary research release (`v0.1.0`), 1 December 2026.  
**Scope:** an explicit candidate counterexample, exact-integer verification artifacts, and partial Lean 4 formalization. The end-to-end strict Lean proof is **not yet complete**.

[简体中文说明](README.zh-CN.md) · [Project status](docs/STATUS.md) · [Formalization notes](docs/FORMALIZATION.md) · [Reproduction notes](docs/REPRODUCIBILITY.md) · [Release scope](docs/RELEASE_SCOPE.md)

## Overview

This project studies a probability-multiplicity graph invariant associated with simple instantaneous quantum polynomial-time (IQP) circuits. It records an explicit pair of nonisomorphic connected simple graphs, each with 10 vertices and 11 edges, for which the available exact calculations indicate that the output-probability multisets agree separately in every Hamming-weight sector, for every real circuit angle.

For a graph `G`, angle `θ`, and Hamming weight `w`, write

\[
\mathcal P_G^{(w)}(\theta)
=\!\left\{P_G(x;\theta):x\in\{0,1\}^{10},\ |x|=w\right\}\!,
\]

where braces denote a **multiset** (multiplicities are retained). The target identity is

\[
\mathcal P_G^{(w)}(\theta)=\mathcal P_H^{(w)}(\theta)
\qquad\text{for every }\theta\in\mathbb R\text{ and }w\in\{0,\ldots,10\}.
\]

The project is motivated by the universal distinguishing claim in Definition 6.2 / Conjecture 6.5 of Beasley and Montanaro, *Testing graph isomorphism using simple quantum circuits* (arXiv:2610.19962v1, 2026). The present repository should be read as a **candidate counterexample and research record**, not as a peer-reviewed result or a completed end-to-end formal proof.

## The graph pair

Both graphs are connected simple graphs on vertices `0,...,9`.

```text
G = [(0,4), (5,6), (4,7), (1,8), (2,8), (7,8),
     (3,9), (5,9), (6,9), (7,9), (8,9)]

H = [(0,4), (1,7), (5,7), (2,8), (3,8), (6,8),
     (4,9), (5,9), (6,9), (7,9), (8,9)]
```

The graphs are nonisomorphic. One graph-invariant certificate used in the Lean development is that `G` has a triangle containing two degree-2 vertices, whereas `H` has no such triangle.

The output-label map `mate : {0,...,1023} → {0,...,1023}` is a permutation preserving Hamming weight. It is **not** a graph isomorphism and does not identify the graphs as isomorphic.

## Main mathematical route

The circuit amplitude can be represented by a homogeneous polynomial with 12 integer coefficient slots. Its probability is then determined by an exact integer numerator vector. Matching the corresponding coefficient-row multisets within each Hamming-weight sector is therefore sufficient to establish the probability-multiset identity for every real angle, without floating-point sampling.

The cycle-space reduction uses the fact that each graph has cycle-space dimension

\[
|E|-|V|+1=11-10+1=2,
\]

with two triangle generators. Every even output boundary has four edge-subset representatives; odd-weight boundaries have none. This compresses the relevant edge-subset fiber to four representatives per even output.

## What is included

- The earlier Lean development of graph nonisomorphism, circuit semantics, coefficient-table refinement, probability algebra/evaluation, and probability-multiset statements.
- Cycle-space certificate snapshots `v2` and `v3`.
- Exact-integer Python verification scripts.
- Archived graph-enumeration, minimality-audit, and analytic-proof artifacts.
- A Lean Web screenshot and dated reproduction notes.

See the directory guide below and the detailed status documents.

## Formalization status — read before citing

1. The original end-to-end Lean candidate compiled in Lean Web, but its probability-signature permutation proof uses `native_decide`; the resulting extra trust dependency is visible in `#print axioms`. It therefore does **not** satisfy this project's strict final acceptance standard.
2. The cycle-space certificate `v3` was subsequently run in Lean Web (Lean `v4.37.0-rc1`). The available `#print axioms` outputs for the cycle-space declarations report only the standard baseline dependencies (`propext`, `Classical.choice`, `Quot.sound`; `cycle_toggles_length` reports `propext`, `Classical.choice`). No `sorryAx`, user-added axiom, or `native_decide`-generated axiom is reported for those audited cycle-space declarations.
3. The cycle-space certificate has **not yet been connected successfully** to the full circuit-amplitude/probability-multiset chain. The attempted append-only bridge from 1 December 2026 failed to compile and is deliberately excluded from this release.
4. A clean local Lake build with a fully pinned Mathlib dependency has not yet been completed. The browser proof session and the local Windows Lean setup are separate environments.

Consequently, this release does **not** claim that the final theorem `IQPFinal.counterexample` has a fully audited, no-extra-trust dependency chain.

## Reproduction

The standalone cycle-space check uses only the Python standard library:

```bash
python3 verification/python/verify_iqp_cycle_space.py
```

Other scripts and their historical outputs are provided under `verification/`. The archived `n=9` / `n=10` graph-generation and filtering logs are computational evidence; the full C++ exhaustive generation was not rerun as part of the 1 December 2026 Python rerun. See [reproduction notes](docs/REPRODUCIBILITY.md) for the exact scope.

## Reference

Samuel Beasley and Ashley Montanaro, “Testing graph isomorphism using simple quantum circuits,” arXiv:2610.19962v1 (2026).  
<https://arxiv.org/abs/2610.19962>

## Disclosure and license

AI assistance was used in parts of the research, coding, and formalization workflow. The mathematical claims and proof status should be independently reviewed.

No license is assigned in this preliminary release. Unless a license is added, public availability on GitHub does not grant permission to reuse the code or documentation.
