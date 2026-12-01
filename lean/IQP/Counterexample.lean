import IQP.Bridge
import IQP.Certificates
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
namespace IQPFinal
noncomputable section
open IQPCycleSpaceCertificate
theorem cycleEvidence : CycleEvidence :=
  ⟨mate_perm, matched_cycle_rows, recurrence_matches_cycle_G, recurrence_matches_cycle_H⟩

theorem recurrence_rows_match_under_mate : recurrenceRowsMatchUnderMate = true := by
  apply List.all_eq_true.mpr
  intro x hx
  exact beq_iff_eq.mpr (cycle_matched_output cycleEvidence x hx).2

theorem circuit_group_perm (c s : ℝ) (w : Nat) :
    (circuitGroup IQPCertificate.graphG c s w).Perm (circuitGroup IQPCertificate.graphH c s w) :=
  grouped_of_cycle cycleEvidence c s w

-- The two graph representations are literally the same edge lists.
def natEdges (es : List IQPNonIso.Edge) : List IQPCertificate.Edge :=
  es.map (fun e => (e.1.val, e.2.val))

theorem same_G : natEdges IQPNonIso.graphG = IQPCertificate.graphG := rfl
theorem same_H : natEdges IQPNonIso.graphH = IQPCertificate.graphH := rfl

-- Undirected simple graphs, represented by ascending, nonrepeated edges.
def Valid (es : List IQPNonIso.Edge) : Prop :=
  es.Nodup ∧ ∀ e ∈ es, e.1 < e.2

theorem valid_G : Valid IQPNonIso.graphG := by
  unfold Valid
  constructor
  · decide
  · intro e he
    simp only [IQPNonIso.graphG, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | h | h | h | h | h | h | h | h | h | h <;> subst e <;> decide

theorem valid_H : Valid IQPNonIso.graphH := by
  unfold Valid
  constructor
  · decide
  · intro e he
    simp only [IQPNonIso.graphH, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | h | h | h | h | h | h | h | h | h | h <;> subst e <;> decide

-- Main statement, with explicit witnesses and physical angle substitution.
theorem counterexample :
    ∃ G H : List IQPNonIso.Edge,
      Valid G ∧ Valid H ∧
      (¬ ∃ e : IQPNonIso.V ≃ IQPNonIso.V,
        ∀ u v, IQPNonIso.adj G u v = IQPNonIso.adj H (e u) (e v)) ∧
      (∀ (θ : ℝ) (w : Nat),
        (circuitGroup (natEdges G) (Real.cos θ) (Real.sin θ) w).Perm
        (circuitGroup (natEdges H) (Real.cos θ) (Real.sin θ) w)) := by
  refine ⟨IQPNonIso.graphG, IQPNonIso.graphH, valid_G, valid_H,
    IQPNonIso.nonisomorphic, ?_⟩
  intro θ w
  rw [same_G, same_H]
  exact circuit_group_perm (Real.cos θ) (Real.sin θ) w

#print axioms counterexample

/-- The concrete, parameter-independent permutation matches both weights and amplitudes. -/
theorem fixed_mate_amplitudes :
    mate.Perm (List.range 1024) ∧ ∀ x ∈ List.range 1024,
      hamming x = hamming mate[x]! ∧ ∀ c s : ℝ,
        circuitAmplitude graphG c s x = circuitAmplitude graphH c s mate[x]! :=
  ⟨cycleEvidence.perm, fun x hx =>
    ⟨(cycle_matched_output cycleEvidence x hx).1, fun c s => circuitAmplitude_match cycleEvidence c s x hx⟩⟩

/-- Interpret each edge in the existing list as an undirected edge on the same vertices. -/
abbrev edgeGraph (es : List IQPNonIso.Edge) : SimpleGraph IQPNonIso.V :=
  SimpleGraph.fromRel (fun u v => (u, v) ∈ es)

private theorem connected_via_nine (es : List IQPNonIso.Edge) (p : IQPNonIso.V → IQPNonIso.V)
    (step : ∀ v, v = p v ∨ (edgeGraph es).Adj v (p v))
    (root : ∀ v, p (p (p v)) = 9) : (edgeGraph es).Connected := by
  apply (edgeGraph es).connected_iff_exists_forall_reachable.mpr
  refine ⟨9, fun v => ?_⟩
  have hop (u : IQPNonIso.V) : (edgeGraph es).Reachable u (p u) := by
    rcases step u with he | ha
    · rw [← he]
    · exact ha.reachable
  have path := ((hop v).trans (hop (p v))).trans (hop (p (p v)))
  rw [root v] at path
  exact path.symm

theorem connected_G : (edgeGraph IQPNonIso.graphG).Connected :=
  connected_via_nine _ ![4,8,8,9,7,9,9,9,9,9] (by decide) (by decide)

theorem connected_H : (edgeGraph IQPNonIso.graphH).Connected :=
  connected_via_nine _ ![4,7,8,8,9,9,9,9,9,9] (by decide) (by decide)

theorem connected_counterexample :
    ∃ G H : List IQPNonIso.Edge,
      Valid G ∧ Valid H ∧ (edgeGraph G).Connected ∧ (edgeGraph H).Connected ∧
      (¬ ∃ e : IQPNonIso.V ≃ IQPNonIso.V,
        ∀ u v, IQPNonIso.adj G u v = IQPNonIso.adj H (e u) (e v)) ∧
      (∀ (θ : ℝ) (w : Nat),
        (circuitGroup (natEdges G) (Real.cos θ) (Real.sin θ) w).Perm
        (circuitGroup (natEdges H) (Real.cos θ) (Real.sin θ) w)) :=
  ⟨IQPNonIso.graphG, IQPNonIso.graphH, valid_G, valid_H, connected_G, connected_H,
    IQPNonIso.nonisomorphic, fun θ w => circuit_group_perm (Real.cos θ) (Real.sin θ) w⟩

#print axioms connected_via_nine
end
end IQPFinal
