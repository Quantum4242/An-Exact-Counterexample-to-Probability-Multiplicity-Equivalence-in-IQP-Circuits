# Packaging verification run — 2026-12-01

Environment: Python 3.13.5, networkx 3.6.1, numpy 2.3.5, sympy 1.14.0.

Commands were run from `verification/python/`.

| Script | Result | Main output |
|---|---|---|
| `verify_iqp_cycle_space.py` | PASS | Kernels `[0,386,1568,1954]` and `[0,644,1312,1956]`; 512 even outputs each have four representatives; `mate` is a weight-preserving permutation; all 1024 recurrence rows match. |
| `verify10.py` | PASS | `G,H` nonisomorphic; exact polynomial signatures equal; 48 distinct signature rows; all-angle collision check passed. |
| `independent10.py` | PASS | Two independent coefficient methods agree; five exact Gaussian-integer evaluations (`t=0,1,2,3,7`) agree. |
| `verify_structure.py` | PASS | Rooted-parity identity and independent representative enumeration agree; exact `t=2` check on 1,253 NetworkX atlas graphs completed. |

This run does not include the full C++ exhaustive graph generation/filtering for `n=9` and `n=10`, nor a local Lean/Lake build. It verifies the listed Python artifacts only.
