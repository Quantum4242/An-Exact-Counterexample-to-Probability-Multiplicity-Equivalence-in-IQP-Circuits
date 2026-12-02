import Mathlib

/-!
# Finite parity witness for the 11-vertex tree-pair sector certificate

The Python certificate identifies the 11 listed vertex-pairs as belonging to
one common discrepancy signature class: Hamming weight 2 and probability
numerator z^3.  This Lean file checks the remaining finite statement:
if a bit-mask has the same endpoint-XOR parity on those 11 pairs, then it is
constant on all 11 vertices.

The file does not formalize the graph-distance computation or the equality
of the full probability-multiplicity histograms.
-/

def bitAt (s i : Nat) : Nat := s / 2 ^ i % 2

def edgeParity (s u v : Nat) : Nat := (bitAt s u + bitAt s v) % 2

def treeSectorWitnessEdges : List (Nat × Nat) :=
  [(0, 7), (0, 9), (2, 7), (5, 7), (6, 7),
   (7, 8), (1, 9), (2, 10), (3, 5), (4, 5), (7, 9)]

def sameParityOnWitness (s : Nat) : Bool :=
  treeSectorWitnessEdges.all (fun e =>
    edgeParity s e.1 e.2 == edgeParity s 0 7)

def constantMask (s : Nat) : Bool := (s == 0) || (s == 2047)

theorem tree_sector_witness_kernel :
    ∀ s : Fin 2048,
      sameParityOnWitness s.val = true ↔ constantMask s.val = true := by
  native_decide

#print axioms tree_sector_witness_kernel
