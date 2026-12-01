# Release scope and exclusions

Included files are a curated snapshot of the research state on 1 December 2026.

Intentionally excluded:

- `IQP-CycleSpace-CircuitBridge-Append-v1.lean`: failed append-only bridge attempt; it contains namespace/interface mismatches and unclosed proof obligations.
- Earlier strict-certificate candidates with `sorryAx`, unresolved goals, or failed `decide_cbv` checks.
- Cycle-space v1, which used an incorrect parity test.
- The local incremental build package as a purportedly working build; the local build had not yet completed.

The old end-to-end candidate is retained only because it documents the earlier formalization chain. Its `native_decide`-generated trust dependency is stated explicitly in the README and formalization notes.
