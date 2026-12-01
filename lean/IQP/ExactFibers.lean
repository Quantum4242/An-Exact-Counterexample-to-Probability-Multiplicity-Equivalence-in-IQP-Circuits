import IQP.Fibers

namespace IQPCycleSpaceCertificate

/-- The exact list of 11-bit edge masks with output boundary x. -/
def fiberList (base : Nat → Nat) (u v x : Nat) : List Nat :=
  if hamming x % 2 = 0 then cycleToggles (base x) u v else []

def ExactFibers (es : List Edge) (base : Nat → Nat) (u v : Nat) : Prop :=
  ∀ x, x < 1024 →
    (fiberList base u v x).Nodup ∧
    (fiberList base u v x).length = (if hamming x % 2 = 0 then 4 else 0) ∧
    ∀ s, s ∈ fiberList base u v x ↔ s < 2048 ∧ edgeBoundary es s = x

private theorem exact_of_checks {es : List Edge} {base : Nat → Nat} {u v : Nat}
    (hc : ((List.range 2048).all fun s =>
      (cycleToggles (base (edgeBoundary es s)) u v).contains s) = true)
    (hs : ((List.range 1024).all fun x => if hamming x % 2 = 0 then
      (cycleToggles (base x) u v).all (fun s => edgeBoundary es s == x) else true) = true)
    (he : ((List.range 2048).all fun s => hamming (edgeBoundary es s) % 2 == 0) = true)
    (hn : ((List.range 1024).all fun x => decide (cycleToggles (base x) u v).Nodup) = true)
    (hb : ((List.range 1024).all fun x =>
      (cycleToggles (base x) u v).all (fun s => decide (s < 2048))) = true) :
    ExactFibers es base u v := by
  intro x hx
  have hx' := List.mem_range.mpr hx
  by_cases h : hamming x % 2 = 0
  · simp only [fiberList, if_pos h, cycle_toggles_length, true_and]
    refine ⟨of_decide_eq_true (List.all_eq_true.mp hn x hx'), ?_⟩
    intro s
    have sound := List.all_eq_true.mp hs x hx'
    simp only [if_pos h] at sound
    constructor
    · intro hm
      exact ⟨of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hb x hx') s hm),
        beq_iff_eq.mp (List.all_eq_true.mp sound s hm)⟩
    · rintro ⟨hlt, rfl⟩
      simpa only [List.contains_iff_mem] using List.all_eq_true.mp hc s (List.mem_range.mpr hlt)
  · simp only [fiberList, if_neg h, List.nodup_nil, List.length_nil, true_and, List.not_mem_nil, false_iff]
    rintro s ⟨hlt, rfl⟩
    exact h (beq_iff_eq.mp (List.all_eq_true.mp he s (List.mem_range.mpr hlt)))

set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem exact_fibers_G : ExactFibers graphG treeRepG cycleG₁ cycleG₂ :=
  exact_of_checks fiber_complete_G fiber_sound_G boundary_even_G cycle_toggles_nodup_G (by decide +kernel)
theorem exact_fibers_H : ExactFibers graphH treeRepH cycleH₁ cycleH₂ :=
  exact_of_checks fiber_complete_H fiber_sound_H boundary_even_H cycle_toggles_nodup_H (by decide +kernel)
#print axioms exact_fibers_G
#print axioms exact_fibers_H
end IQPCycleSpaceCertificate
