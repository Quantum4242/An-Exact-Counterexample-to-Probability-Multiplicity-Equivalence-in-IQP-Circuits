# Focused literature and priority audit — 2026-12-01

## Target and scope

The exact question is Conjecture 6.5 in Samuel Beasley and Ashley Montanaro, *Testing graph isomorphism using simple quantum circuits*, [arXiv:2610.19962v1](https://arxiv.org/abs/2610.19962), dated 14 October 2026. [Full text, §2.1 and §6](https://arxiv.org/html/2610.19962v1) confirms the equal-angle product of XX gates on simple connected graphs and the sector probability-multiplicity invariant. The conjecture quantifies over angle, Hamming weight and probability; the explicit connected witness falsifies that quantification. It does not contradict the paper's graph-reconstruction result using labeled output information.

Public web searches used the title, arXiv identifier, author names, `Conjecture 6.5`, `IQP`, `probability multiplicity`, `graph distinguishability`, `counterexample`, `cycle space`, and GitHub domain restrictions. Related searches covered co-Ising graph classifications, Ising graph polynomials, the IQP–Tutte connection and classical edge flips/even cycles. No independently published matching IQP counterexample or subsequent proof was located in these results. Search indexing is incomplete, and this is not an exhaustive review of every paper, citation, or graph catalogue. The exact historical identity of the ten-vertex pair in a co-Ising catalogue has not been established. No claim of first-ever priority is made.

The public project [v0.1.x repository](https://github.com/Quantum4242/An-Exact-Counterexample-to-Probability-Multiplicity-Equivalence-in-IQP-Circuits) was located directly; its main README as observed still stated that the strict proof was incomplete. This is the project's own prior disclosure, not independent confirmation. The remote git commit hash was not verified.

## Established related work

- D. Andrén and K. Markström, *The bivariate Ising polynomial of a graph*, Discrete Applied Mathematics 157, 2515–2524 (2009), [DOI](https://doi.org/10.1016/j.dam.2009.02.021). Isomagnetic trees of order 11 and the classical polynomial are established. Do not claim their discovery as new.
- W. Vinci et al., *Hearing the Shape of the Ising Model with a Programmable Superconducting-Flux Annealer*, Scientific Reports 4, 5703 (2014), [DOI](https://doi.org/10.1038/srep05703). Existing co-Ising invariants and graph searches.
- Z. Gonzalez Izquierdo et al., *Discriminating Non-Isomorphic Graphs with an Experimental Quantum Annealer*, Phys. Rev. A 102, 032622 (2020), [arXiv](https://arxiv.org/abs/2005.01241). Related Ising-based discrimination, not the same commuting-circuit probability invariant.
- R. L. Mann, *Simulating quantum computations with Tutte polynomials*, npj Quantum Information 7, 141 (2021), [DOI](https://doi.org/10.1038/s41534-021-00477-0), [arXiv](https://arxiv.org/abs/2101.00211). Mapping IQP amplitudes to matroid/Tutte evaluations is known. The edge-subset expansion is not presented as a new general connection.
- K. Markström, *From the Ising and Potts models to the general graph homomorphism polynomial*, [arXiv:1401.6335](https://arxiv.org/abs/1401.6335). Established graph-polynomial framework.

## Independent checks of the relationship

`code/related_invariants.py` verifies equality of the cut/weight enumerators for the actual 10-vertex witnesses. Hence their classical bivariate Ising equivalence is not in itself a novelty claim. It also checks a seven-vertex co-Ising pair distinguished by the IQP probability-multiplicity invariant at tan(theta)=2, establishing that classical equivalence alone does not imply the new collision on arbitrary graphs. The original 11-vertex tree witness is independently checked by `code/tree_witness.py`; its use as a quantum counterexample follows from the tree-specific equivalence.

The manuscript's explicit cycle-space identity establishes a stronger fixed amplitude permutation. The general even-cycle criterion and leading return coefficient, the rooted extension, and the polynomial criterion have analytic proofs in the manuscript. The focused searches did not identify exact duplicate statements, but their priority is not certified; related Fourier, graph-polynomial and IQP simulation literature may contain equivalent formulations. Use descriptive claims, not priority superlatives. Before journal submission, invite an expert review of both mathematical content and related-work coverage.

## Structural reference (not a mathematical source)

The repository [wildfew/five-point-sphere-energy](https://github.com/wildfew/five-point-sphere-energy) and the user-supplied `paper.tex` were studied as examples of theorem-first exposition, exact certificate, proof, generalization, reproducibility, and versioned research documentation. No external figure, mathematical text, or proof from that unrelated project is reproduced here. Its correctness or academic priority is not assessed by this audit.

## Follow-up check (2026-12-01)
A repeat title/arXiv identifier/counterexample search did not locate an independent newer refutation. The reference five-point project publicly requests arXiv endorsement; no published arXiv identifier for that manuscript was verified. The comparison is about research presentation and disclosure, not proof priority.
