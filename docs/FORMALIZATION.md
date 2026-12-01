# Formalization notes

## Modules

| File | Role | Release status |
|---|---|---|
| `lean/core/GraphNonIso.lean` | Graph representation and nonisomorphism | Previously compiled in Lean Web; standard baseline audit reported |
| `lean/core/IQPCircuitSemantics.lean` | Abstract circuit-amplitude and coefficient recurrence | Previously compiled in Lean Web; standard baseline audit reported |
| `lean/core/IQPArrayRefinement-v3.lean` | Finite array coefficient table refinement | Previously compiled in Lean Web; standard baseline audit reported |
| `lean/core/IQPProbabilityAlgebra-v3.lean` | Integer probability numerator algebra | Previously compiled in Lean Web; standard baseline audit reported |
| `lean/core/IQPProbabilityEvaluation-v2.lean` | Evaluation at real angles | Previously compiled in Lean Web; standard baseline audit reported |
| `lean/core/IQPProbabilityMultiset-v4.lean` | Probability multiset and permutation | Contains a `native_decide`-based signature permutation certificate |
| `lean/core/IQPFinalCounterexample.lean` | Earlier end-to-end candidate | Compiled previously, but inherits the extra `native_decide` trust dependency |
| `lean/cycle-space/IQP-cycle-space-certificate-v2.lean` | Cycle-space finite certificate | Eight declarations previously audited against the standard baseline |
| `lean/cycle-space/IQP-cycle-space-certificate-v3.lean` | Recurrence/cycle-space matching and `Nodup` certificates | Ran in Lean Web v4.37.0-rc1; available audited declarations show standard baseline axioms |

## Axiom policy

The intended final acceptance baseline is exactly the usual Lean foundations:

- `propext`
- `Classical.choice`
- `Quot.sound`

No final theorem may depend on:

- `sorryAx`;
- user-added `axiom` declarations;
- `native_decide`-generated extra axioms.

`decide_cbv` is used in the cycle-space certificate. The relevant `#print axioms` outputs, rather than the tactic name alone, are the audit evidence.

## Important distinction

The cycle-space certificate proves finite combinatorial facts about the edge-boundary fibers and integer recurrence rows. The old end-to-end chain proves circuit-semantic and probability statements but has a nonstandard finite-computation trust dependency. The missing task is a rigorously checked bridge that composes the cycle-space recurrence certificate with the complex amplitude evaluation and probability multiset statements.

The failed `IQP-CycleSpace-CircuitBridge-Append-v1.lean` is not part of this release and must not be treated as a verified module.
