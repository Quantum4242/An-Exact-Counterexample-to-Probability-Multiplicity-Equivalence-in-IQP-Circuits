import IQP.CycleDefs
import IQP.Semantics

namespace IQPFinal
open IQPCycleSpaceCertificate
noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

structure CycleEvidence : Prop where
  perm : mate.Perm (List.range 1024)
  paired : matchedCycleRows = true
  leftRows : recurrenceMatchesCycleG = true
  rightRows : recurrenceMatchesCycleH = true

theorem cycle_matched_output (h : CycleEvidence) (x : Nat) (hx : x ∈ List.range 1024) :
    hamming x = hamming mate[x]! ∧ recurrenceRow graphG x = recurrenceRow graphH mate[x]! := by
  have hi : x < mate.length := by simpa only [h.perm.length_eq, List.length_range] using List.mem_range.mp hx
  have hy : mate[x]! ∈ List.range 1024 := h.perm.mem_iff.mp (by
    rw [getElem!_pos mate x hi]
    exact List.getElem_mem ..)
  have hp := List.all_eq_true.mp (show matchedCycleRows = true from h.paired) x hx
  have hg := List.all_eq_true.mp (show recurrenceMatchesCycleG = true from h.leftRows) x hx
  have hh := List.all_eq_true.mp (show recurrenceMatchesCycleH = true from h.rightRows) mate[x]! hy
  change ((hamming x == hamming mate[x]!) && (predictedRowG x == predictedRowH mate[x]!)) = true at hp
  obtain ⟨hw, hr⟩ := Bool.and_eq_true_iff.mp hp
  exact ⟨beq_iff_eq.mp hw, (beq_iff_eq.mp hg).trans ((beq_iff_eq.mp hr).trans (beq_iff_eq.mp hh).symm)⟩

def probabilityRow (es : List Edge) (c s : ℝ) (x : Nat) : Nat × ℝ :=
  (hamming x, Complex.normSq (circuitAmplitude es c s x))

/-- The same output lookup works for every real pair of gate parameters. -/
theorem circuitAmplitude_match (h : CycleEvidence) (c s : ℝ) (x : Nat) (hx : x ∈ List.range 1024) :
    circuitAmplitude graphG c s x = circuitAmplitude graphH c s mate[x]! := by
  have hr := (cycle_matched_output h x hx).2
  unfold circuitAmplitude
  rw [graph_hom, graph_hom]
  change hom 11 _ _ (recurrenceTable graphG) x = hom 11 _ _ (recurrenceTable graphH) mate[x]!
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < 12 := Finset.mem_range.mp hk
  have he := congrArg (fun r : List Nat => r[k]?) hr
  simp only [recurrenceRow, List.getElem?_map, List.getElem?_range hk', Option.map_some,
    Option.some.injEq] at he
  rw [he]

theorem probabilityRow_match (h : CycleEvidence) (c s : ℝ) (x : Nat) (hx : x ∈ List.range 1024) :
    probabilityRow graphG c s x = probabilityRow graphH c s mate[x]! := by
  exact Prod.ext (cycle_matched_output h x hx).1 (congrArg Complex.normSq (circuitAmplitude_match h c s x hx))

def circuitGroup (es : List Edge) (c s : ℝ) (w : Nat) : List ℝ :=
  ((((List.range 1024).map (probabilityRow es c s)).filter (fun r => r.1 == w)).map Prod.snd)

theorem grouped_of_cycle (h : CycleEvidence) (c s : ℝ) (w : Nat) :
    (circuitGroup graphG c s w).Perm (circuitGroup graphH c s w) := by
  have he : (List.range 1024).map (probabilityRow graphG c s) = mate.map (probabilityRow graphH c s) := by
    apply List.ext_getElem
    · simpa only [List.length_map] using h.perm.length_eq.symm
    · intro i hi hj
      have hi' : i < 1024 := by simpa only [List.length_map, List.length_range] using hi
      have hj' : i < mate.length := by simpa only [List.length_map] using hj
      simp only [List.getElem_map, List.getElem_range]
      simpa only [getElem!_pos mate i hj'] using probabilityRow_match h c s i (List.mem_range.mpr hi')
  have hp := h.perm.map (probabilityRow graphH c s)
  have hrows := List.Perm.trans (List.Perm.of_eq he) hp
  exact (hrows.filter (fun r => r.1 == w)).map Prod.snd
end
end IQPFinal



