# Reproducibility notes

## Standalone exact-integer cycle-space audit

Run from the repository root:

```bash
python3 verification/python/verify_iqp_cycle_space.py
```

The script checks, using Python integer arithmetic:

- the cycle-space kernels for `G` and `H`;
- four representatives in each even-output fiber;
- the `mate` map is a permutation of `0,...,1023` and preserves Hamming weight;
- all 1024 compressed cycle-space rows match under `mate`;
- the scalar integer recurrence agrees with the cycle-space row for every output label.

It is an independent computational audit, not a replacement for Lean kernel checking.

## Other scripts

- `verify10.py`, `independent10.py`: exact checks for the 10-vertex graph pair.
- `verify_structure.py`: rooted-parity analytic identity and independent enumeration checks.
- `exact_graph8.py`, `walsh_audit.py`: earlier small-order audits.
- `verify_initial_tree_pair.py`: historical 11-vertex tree-pair verification; this pair is superseded as the minimum-order example by the 10-vertex pair.

The original source archives are retained under `archives/`.

## Dated rerun scope (1 December 2026)

The recorded rerun reports exit code 0 for:

- `verify_iqp.py` (historical tree pair and related scans);
- `verify_structure.py`;
- `verify10.py`;
- `independent10.py`;
- `exact_graph8.py`;
- `walsh_audit.py`.

The full C++ generation/filtering runs for all `n=9` and `n=10` graphs were **not** rerun in that session. Their prior evidence is preserved as archived source, logs, and hashes. Do not describe the 1 December rerun as a fresh exhaustive `n=9`/`n=10` search.

## Lean environment

The cycle-space v3 web session used Lean `v4.37.0-rc1`. The local Windows environment used Lean `4.36.0`, but the incremental local build was not completed at the time of this release. No claim of a clean local Lake build is made here.


## Package verification run

A separate package check on 1 December 2026 reran `verify_iqp_cycle_space.py`, `verify10.py`, `independent10.py`, and `verify_structure.py` under Python 3.13.5 with the versions pinned in `requirements.txt`. All four returned successfully. The exact scope and principal outputs are recorded in `verification/logs/package-rerun-2026-12-01.md`.
