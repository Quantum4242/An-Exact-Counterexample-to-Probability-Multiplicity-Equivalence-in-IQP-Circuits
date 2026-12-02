#!/usr/bin/env python3
"""Exact certificate for the single-sector parity rigidity of an 11-vertex tree pair.

Standard-library only. All calculations are exact integer / GF(2) operations.
Run from this directory:
    python code/verify_tree_sector.py
"""
from __future__ import annotations

from collections import Counter, defaultdict, deque
import hashlib
import json
from pathlib import Path

N = 11
TREE_G = [
    (0, 1), (0, 7), (1, 2), (1, 5), (1, 6),
    (2, 3), (2, 4), (7, 8), (7, 10), (8, 9),
]
TREE_H = [
    (0, 1), (0, 5), (0, 10), (1, 2), (2, 3),
    (2, 4), (5, 6), (5, 8), (5, 9), (6, 7),
]

# The weight-two, z^3 signature-discrepancy graph Gamma_3.
SECTOR_EDGES = [
    (0, 7), (0, 9), (1, 6), (1, 9), (1, 10), (2, 5),
    (2, 7), (2, 10), (3, 5), (3, 6), (4, 5), (4, 6),
    (5, 7), (6, 7), (6, 10), (7, 8), (7, 9), (8, 10),
]

# A spanning tree of Gamma_3, followed by one edge closing the triangle 0-7-9-0.
RIGIDITY_WITNESS_EDGES = [
    (0, 7), (0, 9), (2, 7), (5, 7), (6, 7),
    (7, 8), (1, 9), (2, 10), (3, 5), (4, 5), (7, 9),
]


def popcount(x: int) -> int:
    return x.bit_count()


def validate_tree(n: int, edges: list[tuple[int, int]]) -> None:
    assert len(edges) == n - 1
    assert len(set(tuple(sorted(e)) for e in edges)) == len(edges)
    adj = [[] for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        adj[u].append(v)
        adj[v].append(u)
    seen = {0}
    queue = deque([0])
    while queue:
        u = queue.popleft()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                queue.append(v)
    assert len(seen) == n


def tree_signature_data(n: int, edges: list[tuple[int, int]]):
    """Return exact (Hamming weight, z-exponent) histogram and support sets.

    For a tree the boundary map F -> partial F is injective, so every output
    x has a unique edge-set preimage F and Q_{T,x}(z)=z^{|F|}.
    """
    m = len(edges)
    edge_masks = [(1 << u) | (1 << v) for u, v in edges]
    size = 1 << m
    boundary = [0] * size
    edge_count = [0] * size
    histogram: Counter[tuple[int, int]] = Counter()
    supports: dict[tuple[int, int], set[int]] = defaultdict(set)

    for f in range(size):
        if f:
            low = f & -f
            j = low.bit_length() - 1
            prev = f ^ low
            boundary[f] = boundary[prev] ^ edge_masks[j]
            edge_count[f] = edge_count[prev] + 1
        x = boundary[f]
        sig = (popcount(x), edge_count[f])
        histogram[sig] += 1
        supports[sig].add(x)

    assert len(set(boundary)) == size, "tree boundary map must be injective"
    assert all(popcount(x) % 2 == 0 for x in boundary)
    assert len({x for x in boundary}) == 1 << (n - 1)
    return histogram, supports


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


def period_space(n: int, supports_g, supports_h, only_weight_two=False):
    all_sigs = set(supports_g) | set(supports_h)
    differences: list[int] = []
    for sig in all_sigs:
        if only_weight_two and sig[0] != 2:
            continue
        support = sorted(supports_g.get(sig, set()) ^ supports_h.get(sig, set()))
        if len(support) > 1:
            base = support[0]
            differences.extend(base ^ x for x in support[1:])
    rank = gf2_rank(differences)
    annihilator = [
        s for s in range(1 << n)
        if all((popcount(s & v) & 1) == 0 for v in differences)
    ]
    return rank, annihilator


def distances(n: int, edges: list[tuple[int, int]]):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    out = {}
    for start in range(n):
        d = {start: 0}
        q = deque([start])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v not in d:
                    d[v] = d[u] + 1
                    q.append(v)
        for end in range(start + 1, n):
            out[(start, end)] = d[end]
    return out


def degree_sequence(n: int, edges: list[tuple[int, int]]):
    deg = [0] * n
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    return deg


def graph_components(n: int, edges: list[tuple[int, int]]):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    seen = set()
    comps = []
    for root in range(n):
        if root in seen:
            continue
        q = [root]
        seen.add(root)
        for u in q:
            for v in adj[u]:
                if v not in seen:
                    seen.add(v)
                    q.append(v)
        comps.append(sorted(q))
    return comps


def verify_single_sector_rigidity():
    validate_tree(N, TREE_G)
    validate_tree(N, TREE_H)
    hist_g, supports_g = tree_signature_data(N, TREE_G)
    hist_h, supports_h = tree_signature_data(N, TREE_H)
    assert hist_g == hist_h, "full probability-multiplicity signatures differ"

    # Non-isomorphism certificate: the unique degree-4 vertex has different
    # distances to the two degree-3 vertices in the two trees.
    deg_g = degree_sequence(N, TREE_G)
    deg_h = degree_sequence(N, TREE_H)
    assert sorted(deg_g) == sorted(deg_h)
    hub_g = [v for v, d in enumerate(deg_g) if d == 4]
    hub_h = [v for v, d in enumerate(deg_h) if d == 4]
    high3_g = [v for v, d in enumerate(deg_g) if d == 3]
    high3_h = [v for v, d in enumerate(deg_h) if d == 3]
    assert len(hub_g) == len(hub_h) == 1
    assert len(high3_g) == len(high3_h) == 2
    dist_g = distances(N, TREE_G)
    dist_h = distances(N, TREE_H)
    hub_to_deg3_g = sorted(dist_g[tuple(sorted((hub_g[0], v)))] for v in high3_g)
    hub_to_deg3_h = sorted(dist_h[tuple(sorted((hub_h[0], v)))] for v in high3_h)
    assert hub_to_deg3_g == [1, 2]
    assert hub_to_deg3_h == [1, 3]

    # For a tree, the unique T-join for {u,v} is the u-v path; hence the
    # weight-two signature is (2, z^d_T(u,v)).
    actual_sector_edges = []
    for pair, d_g in dist_g.items():
        d_h = dist_h[pair]
        if (d_g == 3) != (d_h == 3):
            actual_sector_edges.append(pair)
    actual_sector_edges.sort()
    assert actual_sector_edges == sorted(SECTOR_EDGES)
    assert len(actual_sector_edges) == 18

    # The 10 first edges form a spanning tree of Gamma_3; the final edge
    # (7,9), together with (0,7),(0,9), closes an odd triangle.
    tree_edges = RIGIDITY_WITNESS_EDGES[:10]
    extra_edge = RIGIDITY_WITNESS_EDGES[10]
    assert set(RIGIDITY_WITNESS_EDGES) <= set(SECTOR_EDGES)
    assert len(tree_edges) == N - 1
    assert len(graph_components(N, tree_edges)) == 1
    assert set(extra_edge) == {7, 9}
    assert {(0, 7), (0, 9), (7, 9)} <= set(RIGIDITY_WITNESS_EDGES)

    # Full pair period and weight-two-only period both reduce to {0, 2^N-1}.
    full_rank, full_k = period_space(N, supports_g, supports_h, False)
    w2_rank, w2_k = period_space(N, supports_g, supports_h, True)
    all_ones = (1 << N) - 1
    assert full_rank == w2_rank == N - 1
    assert full_k == w2_k == [0, all_ones]

    # Independently check the 11-edge connected/non-bipartite witness:
    # a parity mask has one common endpoint-XOR value on these edges iff
    # it is constant on all vertices.
    def edge_parity(s, u, v):
        return ((s >> u) & 1) ^ ((s >> v) & 1)

    witness_kernel = []
    for s in range(1 << N):
        values = {edge_parity(s, u, v) for u, v in RIGIDITY_WITNESS_EDGES}
        if len(values) <= 1:
            witness_kernel.append(s)
    assert witness_kernel == [0, all_ones]

    signature_histogram = [
        [weight, exponent, count]
        for (weight, exponent), count in sorted(hist_g.items())
    ]
    histogram_blob = json.dumps(signature_histogram, separators=(",", ":"))
    result = {
        "status": "PASS: exact integer enumeration; no floating-point arithmetic",
        "vertices": N,
        "edges_per_tree": N - 1,
        "full_signature_histogram_equal": True,
        "number_of_signature_classes": len(hist_g),
        "signature_histogram_sha256": hashlib.sha256(histogram_blob.encode()).hexdigest(),
        "nonisomorphism_invariant": {
            "degree_sequence_G_descending": sorted(deg_g, reverse=True),
            "degree_sequence_H_descending": sorted(deg_h, reverse=True),
            "distances_from_unique_degree_4_vertex_to_degree_3_vertices_G": hub_to_deg3_g,
            "distances_from_unique_degree_4_vertex_to_degree_3_vertices_H": hub_to_deg3_h,
        },
        "single_sector": {
            "hamming_weight": 2,
            "probability_numerator": "z^3",
            "discrepancy_graph_edges": [list(e) for e in actual_sector_edges],
            "edge_count": len(actual_sector_edges),
            "connected": len(graph_components(N, actual_sector_edges)) == 1,
            "odd_cycle": [[0, 7], [7, 9], [9, 0]],
            "spanning_tree_witness_edges": [list(e) for e in tree_edges],
            "extra_odd_cycle_edge": list(extra_edge),
            "rigidity_witness_edges": [list(e) for e in RIGIDITY_WITNESS_EDGES],
            "rigidity_witness_kernel_decimal": witness_kernel,
        },
        "period_spaces": {
            "full_support_difference_rank": full_rank,
            "full_period_subspace_decimal": full_k,
            "weight_two_support_difference_rank": w2_rank,
            "weight_two_period_subspace_decimal": w2_k,
        },
        "tree_G_edges": [list(e) for e in TREE_G],
        "tree_H_edges": [list(e) for e in TREE_H],
        "signature_histogram": signature_histogram,
    }
    out = Path(__file__).resolve().parents[1] / "data" / "tree_sector_certificate.json"
    out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    print("PASS: both graphs are connected 11-vertex trees")
    print("PASS: full exact probability-multiplicity signatures agree")
    print("PASS: non-isomorphism follows from degree-4-to-degree-3 distance invariant")
    print("PASS: (Hamming weight 2, numerator z^3) discrepancy graph has 18 edges")
    print("PASS: one connected spanning tree plus one triangle edge forces constant masks")
    print("PASS: this single sector gives K = {0, 2047}")
    print("PASS: full support period space and weight-two period space both equal {0, 2047}")
    print("Wrote:", out)


if __name__ == "__main__":
    verify_single_sector_rigidity()
