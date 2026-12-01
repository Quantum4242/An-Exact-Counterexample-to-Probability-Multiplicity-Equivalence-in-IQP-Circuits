import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card
namespace IQPCircuitSemantics
noncomputable section
variable {V E : Type*}

def countStep (shift : E → V → V) (a : V → ℕ → ℕ)
    (e : E) (x : V) (k : ℕ) : ℕ :=
  a x k + (match k with
    | 0 => 0
    | j + 1 => a (shift e x) j)

def ampStep (shift : E → V → V) (c s : ℂ) (f : V → ℂ)
    (e : E) (x : V) : ℂ :=
  c * f x + s * f (shift e x)
-- Specialize the initial state to the all-zero computational basis state.
def vac (x : ℕ) : ℂ := if x = 0 then 1 else 0

def initCount (x k : ℕ) : ℕ := if x = 0 ∧ k = 0 then 1 else 0

def edgeShift (e : ℕ × ℕ) (x : ℕ) : ℕ := Nat.xor x (2^e.1 + 2^e.2)
end
end IQPCircuitSemantics
namespace IQPCertificate
abbrev Edge := Nat × Nat
def graphG : List Edge :=
  [(0,4),(5,6),(4,7),(1,8),(2,8),(7,8),(3,9),(5,9),(6,9),(7,9),(8,9)]
def graphH : List Edge :=
  [(0,4),(1,7),(5,7),(2,8),(3,8),(6,8),(4,9),(5,9),(6,9),(7,9),(8,9)]

def hamming (x : Nat) : Nat := (List.range 10).foldl (fun a j => a + (x / 2^j) % 2) 0
end IQPCertificate
namespace IQPNonIso

abbrev V := Fin 10
abbrev Edge := V × V

def graphG : List Edge :=
  [(0,4),(5,6),(4,7),(1,8),(2,8),(7,8),(3,9),(5,9),(6,9),(7,9),(8,9)]
def graphH : List Edge :=
  [(0,4),(1,7),(5,7),(2,8),(3,8),(6,8),(4,9),(5,9),(6,9),(7,9),(8,9)]

def adj (es : List Edge) (u v : V) : Bool :=
  es.contains (u,v) || es.contains (v,u)

def degree (es : List Edge) (u : V) : Nat :=
  Fintype.card {v : V // adj es u v = true}

-- An adjacency-preserving permutation preserves the cardinality of each neighborhood.
theorem degree_preserved (G H : List Edge) (e : V ≃ V)
    (h : ∀ u v, adj G u v = adj H (e u) (e v)) (u : V) :
    degree G u = degree H (e u) := by
  unfold degree
  let f : {v : V // adj G u v = true} ≃ {v : V // adj H (e u) v = true} :=
    { toFun := fun x => ⟨e x.val, (h u x.val).symm.trans x.property⟩
      invFun := fun y => ⟨e.symm y.val, by
        calc
          adj G u (e.symm y.val) = adj H (e u) (e (e.symm y.val)) := h u (e.symm y.val)
          _ = adj H (e u) y.val := by simp
          _ = true := y.property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  exact Fintype.card_congr f

-- The graph has a triangle containing two vertices of degree two.
def lowTriangle (G : List Edge) : Prop :=
  ∃ u v w : V, adj G u v = true ∧ adj G u w = true ∧
    adj G v w = true ∧ degree G u = 2 ∧ degree G v = 2

instance (G : List Edge) : Decidable (lowTriangle G) := by
  unfold lowTriangle
  infer_instance

theorem lowTriangle_preserved (G H : List Edge) (e : V ≃ V)
    (h : ∀ u v, adj G u v = adj H (e u) (e v)) :
    lowTriangle G → lowTriangle H := by
  rintro ⟨u,v,w,huv,huw,hvw,du,dv⟩
  exact ⟨e u, e v, e w, (h u v).symm.trans huv,
    (h u w).symm.trans huw, (h v w).symm.trans hvw,
    (degree_preserved G H e h u).symm.trans du,
    (degree_preserved G H e h v).symm.trans dv⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem G_has_lowTriangle : lowTriangle graphG := by
  refine ⟨5,6,9, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_no_lowTriangle : ¬ lowTriangle graphH := by
  decide

theorem nonisomorphic : ¬ ∃ e : V ≃ V,
    ∀ u v, adj graphG u v = adj graphH (e u) (e v) := by
  rintro ⟨e,h⟩
  exact H_no_lowTriangle (lowTriangle_preserved graphG graphH e h G_has_lowTriangle)

#print axioms degree_preserved
#print axioms G_has_lowTriangle
#print axioms H_no_lowTriangle
#print axioms nonisomorphic

end IQPNonIso
namespace IQPFinal
open IQPCircuitSemantics
open scoped BigOperators
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

-- The coefficients above the number of applied gates vanish.
def Supported (n : Nat) (a : Nat → Nat → Nat) : Prop :=
  ∀ x k, n < k → a x k = 0

def previous (a : Nat → Nat → Nat) (e : IQPCertificate.Edge) (x k : Nat) : Nat :=
  match k with
  | 0 => 0
  | j + 1 => a (edgeShift e x) j

def hom (n : Nat) (c t : ℂ) (a : Nat → Nat → Nat) (x : Nat) : ℂ :=
  ∑ k ∈ Finset.range (n+1), (a x k : ℂ) * t^k * c^(n-k)

theorem init_supported : Supported 0 initCount := by
  intro x k hk
  have hn : k ≠ 0 := by omega
  simp [initCount, hn]

theorem step_supported (n : Nat) (a : Nat → Nat → Nat)
    (e : IQPCertificate.Edge) (ha : Supported n a) :
    Supported (n+1) (countStep edgeShift a e) := by
  intro x k hk
  cases k with
  | zero => omega
  | succ j =>
    have h1 : n < j+1 := by omega
    have h2 : n < j := by omega
    simp [countStep, ha x (j+1) h1, ha (edgeShift e x) j h2]

-- Homogenization of the count recurrence, valid even at c = 0.
theorem hom_step (n : Nat) (c t : ℂ) (a : Nat → Nat → Nat)
    (e : IQPCertificate.Edge) (ha : Supported n a) (x : Nat) :
    hom (n+1) c t (countStep edgeShift a e) x =
      c * hom n c t a x + t * hom n c t a (edgeShift e x) := by
  have hsplit : hom (n+1) c t (countStep edgeShift a e) x =
      (∑ k ∈ Finset.range (n+1+1), (a x k : ℂ) * t^k * c^(n+1-k)) +
      (∑ k ∈ Finset.range (n+1+1), (previous a e x k : ℂ) * t^k * c^(n+1-k)) := by
    unfold hom
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    cases k <;> simp [countStep, previous, Nat.cast_add] <;> ring
  have hleft :
      (∑ k ∈ Finset.range (n+1+1), (a x k : ℂ) * t^k * c^(n+1-k)) =
        c * hom n c t a x := by
    rw [Finset.sum_range_succ _ (n+1)]
    have hz : a x (n+1) = 0 := ha x (n+1) (by omega)
    rw [hz]
    simp only [Nat.cast_zero, zero_mul, add_zero, hom, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k < n+1 := Finset.mem_range.mp hk
    have hexp : n+1-k = (n-k)+1 := by omega
    rw [hexp, pow_succ c (n-k)]
    ring
  have hright :
      (∑ k ∈ Finset.range (n+1+1), (previous a e x k : ℂ) * t^k * c^(n+1-k)) =
        t * hom n c t a (edgeShift e x) := by
    rw [Finset.sum_range_succ' _ (n+1)]
    simp only [previous, Nat.cast_zero, zero_mul, add_zero, hom, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hexp : n+1-(k+1) = n-k := by omega
    rw [hexp, pow_succ t k]
    ring
  rw [hsplit, hleft, hright]

-- Generic fold invariant, without dividing by c or expanding a large graph.
theorem fold_hom (es : List IQPCertificate.Edge) (c t : ℂ) :
    ∀ (n : Nat) (a : Nat → Nat → Nat) (f : Nat → ℂ),
      Supported n a → (∀ x, f x = hom n c t a x) →
      ∀ x, (es.foldl (ampStep edgeShift c t) f) x =
        hom (n+es.length) c t (es.foldl (countStep edgeShift) a) x := by
  induction es with
  | nil =>
    intro n a f ha hf x
    simpa only [List.foldl_nil, List.length_nil, Nat.add_zero] using hf x
  | cons e es ih =>
    intro n a f ha hf x
    have hs : ∀ y, ampStep edgeShift c t f e y =
        hom (n+1) c t (countStep edgeShift a e) y := by
      intro y
      rw [hom_step n c t a e ha y]
      simp only [ampStep, hf]
    have hh := ih (n+1) (countStep edgeShift a e) (ampStep edgeShift c t f e)
      (step_supported n a e ha) hs x
    simpa only [List.foldl_cons, List.length_cons, Nat.add_assoc, Nat.add_left_comm,
      Nat.add_comm] using hh

theorem graph_hom (es : List IQPCertificate.Edge) (c t : ℂ) (x : Nat) :
    (es.foldl (ampStep edgeShift c t) vac) x =
      hom es.length c t (es.foldl (countStep edgeShift) initCount) x := by
  have hi : ∀ y, vac y = hom 0 c t initCount y := by
    intro y
    by_cases hy : y = 0 <;> simp [hom, vac, initCount, hy]
  simpa only [Nat.zero_add] using fold_hom es c t 0 initCount vac init_supported hi x

-- Basis-amplitude form of the product of gates c I + i s X_u X_v.
def circuitAmplitude (es : List IQPCertificate.Edge) (c s : ℝ) (x : Nat) : ℂ :=

  (es.foldl (ampStep edgeShift (c : ℂ) (Complex.I * (s : ℂ))) vac) x
end
end IQPFinal



