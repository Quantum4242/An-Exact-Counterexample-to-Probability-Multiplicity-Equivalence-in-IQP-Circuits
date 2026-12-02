# IQP tree-sector supplement v0.1

This supplement adds a compact parity-rigidity certificate and an exact finite census of tree collisions to the main IQP research repository.

## Main results

- A general sufficient criterion: one weight-two signature-discrepancy graph that is connected and non-bipartite forces the pair-level parity-period space to be global parity only.
- For the existing 11-vertex tree pair, the single signature class `(Hamming weight 2, numerator z^3)` has an 18-edge connected non-bipartite discrepancy graph. An 11-edge subcertificate (a spanning tree plus one triangle edge) already proves the parity result.
- An exhaustive census of all 5,447 unlabelled trees with 1–14 vertices finds 11 non-isomorphic exact probability-multiplicity collision pairs: 1 at n=11, 2 at n=12, 1 at n=13, and 7 at n=14.
- For all 11 pairs, the full and weight-two pair-level period spaces are exactly the global-parity subspace. This is a finite computational observation, not a theorem for arbitrary tree order.

## Contents

- `docs/TREE_SECTOR_RIGIDITY.md` — definitions, proofs, the 11-vertex example, and finite census.
- `code/verify_tree_sector.py` — standard-library exact verifier for the 11-vertex certificate.
- `code/exhaustive_tree_census.py` — exhaustive scan through 14 vertices; requires NetworkX 3.6.1.
- `data/tree_sector_certificate.json` — exact certificate for the single-sector witness.
- `data/exhaustive_tree_census_n14.json` — complete finite-search output and edge lists for all 11 pairs.
- `lean/TreeSectorWitness.lean` — small finite GF(2) kernel check for the 11-edge witness.

## Reproduction

```bash
python code/verify_tree_sector.py
python -m pip install -r requirements.txt
python code/exhaustive_tree_census.py
```

The Lean file is a candidate formalization and has not been compiled in this environment. It checks only the finite parity implication, not the graph-to-sector construction or full signature enumeration.

## Scope

The new material concerns probability multiplicities within Hamming-weight sectors. It does not claim equality of the complete labelled IQP output distributions, and it does not provide a general classification of tree collisions for all orders.
