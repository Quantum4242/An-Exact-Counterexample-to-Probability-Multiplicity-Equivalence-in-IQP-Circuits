# Claims, evidence, and remaining gaps

| Claim | Evidence in this package | Limitation |
| --- | --- | --- |
| Existence of explicit all-angle IQP probability collision | Analytic proof; strict Lean final theorems and increment axiom log; exact independent Python | New Lean build not rerun here |
| Both graphs connected and simple, nonisomorphic | Labeled edge lists, triangle-degree argument, independent checks; Lean proves simple/nonisomorphic | `connected_counterexample` additionally proves both graphs connected |
| Fixed all-angle amplitude permutation | Branch identity and cycle-space polynomial argument; strict bridge proof uses local equality of amplitudes | `fixed_mate_amplitudes` explicitly audits this result |
| Physical operator product corresponds to scalar recurrence | Direct Pauli expansion in manuscript | No Lean matrix-exponential equivalence theorem is claimed |
| n=10 minimum, uniqueness at n=10 | Historical full-generation/filter archive and outputs; candidate independently checked | Full enumeration not repeated in release preparation, not Lean formalized |
| Tree equivalence, rooted extension, even-cycle criterion and return coefficient | Complete mathematical arguments in manuscript; tree and Atlas regression | Not independently peer reviewed or Lean formalized |
| Originality | Focused search of exact target, related papers, public repositories | No exhaustive priority guarantee; no claim classical graph pair is new |

**Do not expand the scope of the Lean project merely to make every appendix formal.** The existence theorem has an explicit audited dependency chain. Any further formalization should be additive, and its new audit must be recorded separately.

The 48 classes in the figure refer to weight and exact coefficient rows, not distinct numerical probabilities at a chosen angle. The polynomial multiset criterion retains multiplicities and zeros. The results concern the specified graph-dependent equal-angle IQP circuit, not every IQP model or all quantum graph-isomorphism procedures.
