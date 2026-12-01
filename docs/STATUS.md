# Project status (2026-12-01)

This is a dated snapshot, not a claim that all work is complete.

## Mathematical/computational work

- Explicit pair `G,H`: 10 vertices, 11 edges each; connected and simple.
- Nonisomorphism: supported by the triangle/degree invariant and the Lean graph-nonisomorphism module.
- Exact coefficient/probability signatures: exact-integer Python checks are archived; the output permutation `mate` preserves Hamming weight.
- Rooted-parity / cycle-space reduction: analytic notes and verification scripts are included.
- Minimality claim (no smaller collision found in the recorded search): computational evidence only. The archived `n=9`/`n=10` generation and filtering logs are not a Lean proof, and the full C++ search was not rerun in the 1 December 2026 Python rerun.

## Lean status

### Earlier end-to-end chain

The earlier chain includes graph nonisomorphism, circuit semantics, array refinement, probability algebra/evaluation, probability-multiset mapping, and a final candidate theorem. The final candidate compiled in Lean Web, but the `signature_perm` / exact finite signature certificate uses `native_decide`. The resulting extra trust dependency means this is not yet a strict end-to-end kernel proof under the project's acceptance standard.

### Cycle-space certificate

- `v2`: eight declarations were previously reported with only the standard Lean baseline axioms.
- `v3`: the latest Lean Web session ran the added recurrence/cycle-space and `Nodup` declarations. The available output for audited declarations reports only `propext`, `Classical.choice`, and `Quot.sound` (with the simpler length lemma depending only on `propext`, `Classical.choice`).
- The v3 certificate is a strict combinatorial certificate for the cycle-space data; it is not itself the final circuit-amplitude theorem.

### Remaining formalization gap

The cycle-space recurrence has not yet been connected successfully to the existing complex-amplitude and probability-multiset chain. The append-only bridge attempted on 1 December 2026 failed with unknown identifiers, namespace mismatches, missing imports/types, and `sorryAx` in intermediate declarations. That candidate is intentionally excluded.

A clean local Lake build and a fully pinned Mathlib dependency are also still pending.

## Release policy

This `v0.1.0` release is a transparent preliminary snapshot. It preserves useful source and evidence while explicitly marking the end-to-end strict theorem as unfinished. It should not be cited as a completed Lean formalization.
