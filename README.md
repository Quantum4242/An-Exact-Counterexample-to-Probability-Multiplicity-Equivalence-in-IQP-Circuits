# Exact counterexamples to IQP circuit distinguishability

[![Verify IQP](https://github.com/Quantum4242/An-Exact-Counterexample-to-Probability-Multiplicity-Equivalence-in-IQP-Circuits/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Quantum4242/An-Exact-Counterexample-to-Probability-Multiplicity-Equivalence-in-IQP-Circuits/actions/workflows/verify.yml)

**Jiashu Wang · v0.2.0 — research manuscript and formal certificate (2026-12-01).**

[Paper (PDF)](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [中文论文 PDF](paper/paper-zh.pdf) · [中文说明](README.zh-CN.md) · [Research log](docs/RESEARCH_LOG.md) · [Priority audit](docs/ORIGINALITY.md) · [Release scope](docs/RELEASE_SCOPE.md)

We give an explicit counterexample to Conjecture 6.5 of Beasley and Montanaro, [*Testing graph isomorphism using simple quantum circuits*, arXiv:2610.19962v1](https://arxiv.org/abs/2610.19962). The two connected, nonisomorphic 10-vertex, 11-edge graphs have identical IQP probability multisets within every Hamming-weight sector, for every circuit angle. A single weight-preserving output permutation even matches their complex amplitudes.

![The actual labeled witness graphs](figures/graph-pair.png)

## Results and evidence

- **Analytic witness:** the cycle space has dimension two; each even boundary has four representatives. A short branch-polynomial identity matches the coefficient histograms and proves the all-angle collision without a numerical search.
- **Formal certificate:** the supplied strict Lean 4.36.0 project has a recorded successful build and independent final audit of `IQPFinal.counterexample`. Its only reported axioms are `propext`, `Classical.choice`, and `Quot.sound`. The incremental build additionally verifies `IQPFinal.connected_counterexample` and `IQPFinal.fixed_mate_amplitudes` with the same three axioms. See [audit output](lean/verification/increment-axioms.log).
- **General results:** a finite polynomial criterion for all-angle probability-multiplicity equality; equivalence to the bivariate Ising polynomial for trees; rooted-attachment preservation; an even-cycle criterion for equality with independent random edge flips, and the exact leading return-probability difference.
- **Search evidence:** the historical exhaustive-search archive reports no collision below order ten and one surviving pair at order ten. The large scan was not rerun for this release; its completeness and uniqueness are not Lean theorems.

![The 48 common exact coefficient classes](figures/coefficient-certificate.png)

The two analytic proofs (the branch identity and the general extensions) are provided in the manuscript, independently of the Lean finite certificate. The classical co-Ising literature and IQP--Tutte correspondence are credited; no blanket novelty guarantee is claimed.

## Supplementary result: tree-sector rigidity

This supplement develops a parity-rigidity criterion for IQP probability-multiplicity signatures and applies it to tree circuits.

- **Single-sector criterion:** a connected non-bipartite weight-two signature-discrepancy graph forces the pair-level parity-period space to consist only of global parity.
- **11-vertex tree witness:** the single signature class `(Hamming weight 2, numerator z^3)` yields an 11-edge certificate for the global-parity conclusion.
- **Finite tree census:** exact enumeration of all 5,447 unlabeled trees with 1–14 vertices finds 11 non-isomorphic collision pairs: one at 11 vertices, two at 12, one at 13, and seven at 14.

The census is a finite computational result, not a classification theorem for arbitrary tree orders or arbitrary graphs. The included Lean file is a finite formalization candidate and has not yet been compiled or included in the main Lean axiom audit.

See the [tree-sector rigidity supplement](supplementary/tree-sector-rigidity/README.md) for proofs, data, and reproduction instructions.

## Repository layout

| Path | Purpose |
| --- | --- |
| `paper/` | Manuscript, typeset PDF and exact certificate table |
| `figures/` | Reproducible vector figures, PNG previews and plotting source |
| `code/` | Exact direct enumeration, symbolic identity and regression checks |
| `lean/` | Strict formalization and connectivity/amplitude increment, pinned dependencies and build/audit logs |
| `verification/` | Independent reruns, coefficient and pairing certificates |
| `archive/` | Historical minimality-search archive; not rerun |
| `docs/` | Scope, provenance, audit and final-review checklist |

## Reproduce

Python 3.10+; for the auxiliary checks and plots, `pip install -r requirements.txt`.

```sh
python code/certificate.py
python code/analytic_identity.py
python code/related_invariants.py
python code/tree_witness.py
python code/even_cycle_audit.py
python figures/plot_figures.py
```

The exact witness checker uses only the standard library. Symbolic identity uses SymPy; tree/Atlas checks use NetworkX. The plotting script uses floating-point arithmetic only for illustrations, not certification.

For Lean, from `lean/`:

```sh
lake exe cache get
lake build IQP
lake env lean Audit.lean
```

See [original strict package instructions](lean/README.md) for the pinned environment and cached build. The present release preparation checked the original hashes and read the audit logs; it did not execute a new Lean build. From `paper/` run `pdflatex paper.tex` twice for the English manuscript, or `xelatex paper-zh.tex` twice for the Chinese manuscript (requires Noto Serif CJK SC and Noto Sans CJK SC).

## Status

This is an unrefereed research manuscript. The formal theorem uses the scalar recurrence; the Pauli-product expansion and general extensions are proved in the manuscript. The two archived Lean builds used pinned dependencies, and the incremental build reused existing proof caches. The complete merged source hash check is recorded in `verification/merged-lean-hashes.log`.

Substantial AI assistance (ChatGPT and Codex) was used for candidate search, proof development, programming, formalization, analysis and drafting. No AI system is listed as an author. No license is assigned without the rights holder's decision.
