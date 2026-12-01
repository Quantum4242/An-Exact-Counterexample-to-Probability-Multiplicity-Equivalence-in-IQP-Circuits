#!/usr/bin/env python3
"""Exact integer verification for the IQP probability-multiplicity pair.

Uses only the Python standard library.  The canonical mate map is formed by
sorting output labels inside each (Hamming weight, exact numerator-vector)
class.  No floating-point arithmetic is used.
"""
from collections import defaultdict
import hashlib
import json

G = [(0,4), (5,6), (4,7), (1,8), (2,8), (7,8), (3,9), (5,9), (6,9), (7,9), (8,9)]
H = [(0,4), (1,7), (5,7), (2,8), (3,8), (6,8), (4,9), (5,9), (6,9), (7,9), (8,9)]
N = 10

def boundary(mask, edges):
    out = 0
    for j, (u, v) in enumerate(edges):
        if (mask >> j) & 1:
            out ^= (1 << u) | (1 << v)
    return out

def rows(edges):
    m = len(edges)
    amp = [[0] * (m + 1) for _ in range(1 << N)]
    for f in range(1 << m):
        amp[boundary(f, edges)][f.bit_count()] += 1
    prob = []
    for a in amp:
        row = []
        for d in range(m + 1):
            row.append(sum(
                (-1) ** (d + k) * a[j] * a[k]
                for j in range(m + 1)
                for k in range(m + 1)
                if j + k == 2 * d
            ))
        prob.append(tuple(row))
    return amp, prob

def cycle_mask(edges, vertices):
    lookup = {tuple(sorted(e)): i for i, e in enumerate(edges)}
    cyc = list(vertices)
    mask = 0
    for u, v in zip(cyc, cyc[1:] + cyc[:1]):
        mask |= 1 << lookup[tuple(sorted((u, v)))]
    return mask

ampG, pG = rows(G)
ampH, pH = rows(H)

# The two independent triangle generators in each cycle space.
kernelG = [0, cycle_mask(G, [5,6,9]), cycle_mask(G, [7,8,9])]
kernelG.append(kernelG[1] ^ kernelG[2])
kernelH = [0, cycle_mask(H, [5,7,9]), cycle_mask(H, [6,8,9])]
kernelH.append(kernelH[1] ^ kernelH[2])
assert kernelG == [0, 386, 1568, 1954]
assert kernelH == [0, 644, 1312, 1956]

for amp in (ampG, ampH):
    for x, a in enumerate(amp):
        assert sum(a) == (4 if x.bit_count() % 2 == 0 else 0)

mate = {}
summary = {}
for w in range(N + 1):
    left, right = defaultdict(list), defaultdict(list)
    for x in range(1 << N):
        if x.bit_count() == w:
            left[pG[x]].append(x)
            right[pH[x]].append(x)
    assert set(left) == set(right), f"signature classes differ at weight {w}"
    for signature, xs in left.items():
        ys = right[signature]
        assert len(xs) == len(ys)
        for x, y in zip(sorted(xs), sorted(ys)):
            mate[x] = y
    summary[str(w)] = {
        "outputs": sum(1 for x in range(1 << N) if x.bit_count() == w),
        "distinct_signatures": len(left),
    }

assert len(mate) == 1 << N
assert len(set(mate.values())) == 1 << N
assert all(x.bit_count() == mate[x].bit_count() for x in mate)
assert all(pG[x] == pH[mate[x]] for x in mate)

mate_vector = [mate[x] for x in range(1 << N)]
mate_hash = hashlib.sha256(json.dumps(mate_vector, separators=(",", ":")).encode()).hexdigest()
with open("mate-canonical.json", "w", encoding="utf-8") as f:
    json.dump(mate_vector, f, separators=(",", ":"))

print("G cycle-space kernel masks:", kernelG)
print("H cycle-space kernel masks:", kernelH)
print("Every even output has exactly 4 edge-subset representatives; odd outputs have 0.")
print("Canonical mate: permutation of 0..1023; Hamming weight and exact numerator rows preserved.")
print("SHA-256 of canonical mate image vector:", mate_hash)
print("Weight | outputs | distinct exact signatures")
for w in range(N + 1):
    item = summary[str(w)]
    print(f"{w:>6} | {item['outputs']:>7} | {item['distinct_signatures']:>10}")
print("Total distinct (weight, signature) classes:", sum(x["distinct_signatures"] for x in summary.values()))
print("All exact-integer checks passed.")
