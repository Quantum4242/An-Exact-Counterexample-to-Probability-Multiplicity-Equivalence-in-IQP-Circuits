#!/usr/bin/env python3
"""Exhaustive exact census of tree IQP multiplicity collisions through n=14.

Dependencies: networkx==3.6.1
All circuit-signature and GF(2) calculations are exact integers. NetworkX is
used only to enumerate one representative of each unlabelled tree isomorphism
class and to confirm non-isomorphism of the returned representatives.

Run from this directory:
    python code/exhaustive_tree_census.py
"""
from __future__ import annotations

from collections import Counter, defaultdict, deque
from itertools import combinations
import hashlib
import json
from pathlib import Path

import networkx as nx

N_MAX = 14


def tree_data(n: int, edges: list[tuple[int, int]], with_supports=False):
    """Compute the exact multiset signature (|boundary(F)|, |F|).

    For a tree, F -> boundary(F) is injective. The IQP probability numerator
    associated with x=boundary(F) is the monomial z^|F|.
    """
    m = len(edges)
    edge_masks = [(1 << u) | (1 << v) for u, v in edges]
    size = 1 << m
    boundary = [0] * size
    count = [0] * size
    hist: Counter[tuple[int, int]] = Counter()
    supports = defaultdict(set) if with_supports else None

    for f in range(size):
        if f:
            low = f & -f
            j = low.bit_length() - 1
            prev = f ^ low
            boundary[f] = boundary[prev] ^ edge_masks[j]
            count[f] = count[prev] + 1
        x = boundary[f]
        sig = (x.bit_count(), count[f])
        hist[sig] += 1
        if with_supports:
            supports[sig].add(x)

    assert len(set(boundary)) == size
    assert all(x.bit_count() % 2 == 0 for x in boundary)
    assert len(set(boundary)) == (1 << (n - 1))
    if with_supports:
        return tuple(sorted(hist.items())), supports
    return tuple(sorted(hist.items()))


def gf2_rank(vectors: list[int]) -> int:
    pivots: dict[int, int] = {}
    for x in vectors:
        while x:
            p = x.bit_length() - 1
            if p in pivots:
                x ^= pivots[p]
            else:
                pivots[p] = x
                break
    return len(pivots)


def annihilator(n: int, vectors: list[int]) -> list[int]:
    return [
        s for s in range(1 << n)
        if all(((s & v).bit_count() & 1) == 0 for v in vectors)
    ]


def pair_period_data(n: int, supports_g, supports_h):
    all_signatures = set(supports_g) | set(supports_h)
    full_vectors: list[int] = []
    weight_two_vectors: list[int] = []
    best_single_class = None
    full_rank_class_count = 0

    for sig in all_signatures:
        discrepancy = sorted(supports_g.get(sig, set()) ^ supports_h.get(sig, set()))
        if len(discrepancy) <= 1:
            continue
        base = discrepancy[0]
        vectors = [base ^ x for x in discrepancy[1:]]
        full_vectors.extend(vectors)
        if sig[0] == 2:
            weight_two_vectors.extend(vectors)
        class_rank = gf2_rank(vectors)
        if class_rank == n - 1:
            full_rank_class_count += 1
            candidate = {
                "signature": {"hamming_weight": sig[0], "z_exponent": sig[1]},
                "discrepancy_support_size": len(discrepancy),
                "difference_rank": class_rank,
            }
            if best_single_class is None or (
                candidate["signature"]["hamming_weight"],
                candidate["signature"]["z_exponent"],
                candidate["discrepancy_support_size"],
            ) < (
                best_single_class["signature"]["hamming_weight"],
                best_single_class["signature"]["z_exponent"],
                best_single_class["discrepancy_support_size"],
            ):
                best_single_class = candidate

    full_rank = gf2_rank(full_vectors)
    w2_rank = gf2_rank(weight_two_vectors)
    full_k = annihilator(n, full_vectors)
    w2_k = annihilator(n, weight_two_vectors)
    return {
        "full_difference_rank": full_rank,
        "full_period_space_decimal": full_k,
        "weight_two_difference_rank": w2_rank,
        "weight_two_period_space_decimal": w2_k,
        "number_of_single_signature_classes_with_rank_n_minus_1": full_rank_class_count,
        "smallest_single_class_forcing_global_parity": best_single_class,
    }


def tree_edges(graph: nx.Graph):
    return sorted(tuple(sorted((int(u), int(v)))) for u, v in graph.edges())


def main():
    per_order = {}
    collision_groups = []

    for n in range(1, N_MAX + 1):
        representatives = []
        for idx, graph in enumerate(nx.generators.nonisomorphic_trees(n)):
            graph = nx.convert_node_labels_to_integers(graph, ordering="sorted")
            edges = tree_edges(graph)
            signature_histogram = tree_data(n, edges, with_supports=False)
            representatives.append({
                "index": idx,
                "edges": edges,
                "signature": signature_histogram,
            })

        by_signature = defaultdict(list)
        for item in representatives:
            by_signature[item["signature"]].append(item)

        colliding = [items for items in by_signature.values() if len(items) > 1]
        pair_count = sum(len(items) * (len(items) - 1) // 2 for items in colliding)
        per_order[str(n)] = {
            "nonisomorphic_tree_count": len(representatives),
            "distinct_probability_multiplicity_signatures": len(by_signature),
            "collision_groups": len(colliding),
            "collision_pairs": pair_count,
        }

        for group in colliding:
            assert len(group) == 2, "unexpected collision group size; review before extending"
            a, b = group
            GA = nx.Graph()
            GB = nx.Graph()
            GA.add_nodes_from(range(n)); GA.add_edges_from(a["edges"])
            GB.add_nodes_from(range(n)); GB.add_edges_from(b["edges"])
            assert not nx.is_isomorphic(GA, GB)
            histA, supportsA = tree_data(n, a["edges"], with_supports=True)
            histB, supportsB = tree_data(n, b["edges"], with_supports=True)
            assert histA == histB
            pdat = pair_period_data(n, supportsA, supportsB)
            all_ones = (1 << n) - 1
            assert pdat["full_difference_rank"] == n - 1
            assert pdat["full_period_space_decimal"] == [0, all_ones]
            assert pdat["weight_two_difference_rank"] == n - 1
            assert pdat["weight_two_period_space_decimal"] == [0, all_ones]
            assert pdat["smallest_single_class_forcing_global_parity"] is not None

            hist_blob = json.dumps(histA, separators=(",", ":"))
            collision_groups.append({
                "vertices": n,
                "representative_indices": [a["index"], b["index"]],
                "edges_G": [list(e) for e in a["edges"]],
                "edges_H": [list(e) for e in b["edges"]],
                "signature_class_count": len(histA),
                "signature_histogram_sha256": hashlib.sha256(hist_blob.encode()).hexdigest(),
                "pair_periods": pdat,
            })

    collision_groups.sort(key=lambda item: (item["vertices"], item["representative_indices"]))
    total_trees = sum(v["nonisomorphic_tree_count"] for v in per_order.values())
    total_pairs = sum(v["collision_pairs"] for v in per_order.values())
    assert total_pairs == 11
    assert sum(v["collision_pairs"] for k, v in per_order.items() if int(k) <= 10) == 0
    assert sum(v["collision_pairs"] for k, v in per_order.items() if int(k) >= 11) == 11

    single_weight_two = sum(
        item["pair_periods"]["smallest_single_class_forcing_global_parity"]["signature"]["hamming_weight"] == 2
        for item in collision_groups
    )
    single_weight_four = sum(
        item["pair_periods"]["smallest_single_class_forcing_global_parity"]["signature"]["hamming_weight"] == 4
        for item in collision_groups
    )
    assert (single_weight_two, single_weight_four) == (8, 3)

    result = {
        "status": "PASS: exhaustive enumeration of unlabelled trees; exact integer signatures and GF(2) ranks",
        "networkx_version": nx.__version__,
        "maximum_order": N_MAX,
        "total_nonisomorphic_trees_enumerated": total_trees,
        "total_nonisomorphic_collision_pairs": total_pairs,
        "collision_pairs_by_order": {
            k: v["collision_pairs"] for k, v in per_order.items() if v["collision_pairs"]
        },
        "all_collision_pairs_have_full_period_space_equal_to_global_parity": True,
        "all_collision_pairs_have_weight_two_period_space_equal_to_global_parity": True,
        "single_signature_class_forces_global_parity_in_all_11_pairs": True,
        "minimal_single_class_hamming_weight_counts": {"2": single_weight_two, "4": single_weight_four},
        "per_order": per_order,
        "collision_pairs": collision_groups,
    }
    out = Path(__file__).resolve().parents[1] / "data" / "exhaustive_tree_census_n14.json"
    out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    print(f"PASS: enumerated {total_trees} non-isomorphic trees on 1..{N_MAX} vertices")
    print("PASS: no collision for n <= 10")
    print("PASS: found 11 non-isomorphic exact signature-collision pairs for 11 <= n <= 14")
    print("PASS: every collision pair has full and weight-two period space = global parity")
    print("PASS: one signature class alone forces global parity in all 11 pairs")
    print("PASS: minimal forcing-class weight is 2 in 8 pairs and 4 in 3 pairs")
    print("Wrote:", out)


if __name__ == "__main__":
    main()
