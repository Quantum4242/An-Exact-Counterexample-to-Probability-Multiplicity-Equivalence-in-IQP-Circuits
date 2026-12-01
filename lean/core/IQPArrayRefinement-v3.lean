import Mathlib

/- Candidate, not compiled here. Abstract basis-amplitude semantics for
   c I + s X_e, and the unbounded coefficient recurrence.
   The bounded Array implementation and probability numerator are separate
   refinement obligations. No native_decide, sorry, or new axiom. -/
namespace IQPCircuitSemantics

noncomputable section

variable {V E : Type*}

def countStep (shift : E → V → V) (a : V → ℕ → ℕ)
    (e : E) (x : V) (k : ℕ) : ℕ :=
  a x k + (match k with
    | 0 => 0
    | j + 1 => a (shift e x) j)

def polyStep (shift : E → V → V) (p : V → Polynomial ℂ)
    (e : E) (x : V) : Polynomial ℂ :=
  p x + Polynomial.X * p (shift e x)

def ampStep (shift : E → V → V) (c s : ℂ) (f : V → ℂ)
    (e : E) (x : V) : ℂ :=
  c * f x + s * f (shift e x)

-- One step of the unbounded integer recurrence computes polynomial coefficients.
theorem step_coeff (shift : E → V → V) (p : V → Polynomial ℂ)
    (a : V → ℕ → ℕ) (e : E)
    (h : ∀ x k, (p x).coeff k = (a x k : ℂ)) :
    ∀ x k, (polyStep shift p e x).coeff k = (countStep shift a e x k : ℂ) := by
  intro x k
  cases k with
  | zero => simp [polyStep, countStep, h]
  | succ k => simp [polyStep, countStep, h, Nat.cast_add]

-- The same statement for every gate list, in the certificate's foldl order.
theorem fold_coeff (shift : E → V → V) (es : List E) :
    ∀ (p : V → Polynomial ℂ) (a : V → ℕ → ℕ),
      (∀ x k, (p x).coeff k = (a x k : ℂ)) →
      ∀ x k, ((es.foldl (polyStep shift) p) x).coeff k =
        ((es.foldl (countStep shift) a) x k : ℂ) := by
  induction es with
  | nil =>
    intro p a h x k
    exact h x k
  | cons e es ih =>
    intro p a h
    exact ih (polyStep shift p e) (countStep shift a e)
      (step_coeff shift p a e h)

-- One step of the actual amplitude update is polynomial evaluation.
theorem step_eval (shift : E → V → V) (c s q L : ℂ)
    (hcs : c * q = s) (f : V → ℂ) (p : V → Polynomial ℂ) (e : E)
    (h : ∀ x, f x = L * (p x).eval q) :
    ∀ x, ampStep shift c s f e x = (L * c) * (polyStep shift p e x).eval q := by
  intro x
  simp only [ampStep, polyStep, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, h]
  rw [← hcs]
  ring

-- A complete gate sequence contributes the common factor c^(number of gates).
theorem fold_eval (shift : E → V → V) (c s q : ℂ)
    (hcs : c * q = s) (es : List E) :
    ∀ (f : V → ℂ) (p : V → Polynomial ℂ) (L : ℂ),
      (∀ x, f x = L * (p x).eval q) →
      ∀ x, (es.foldl (ampStep shift c s) f) x =
        (L * c ^ es.length) * ((es.foldl (polyStep shift) p) x).eval q := by
  induction es with
  | nil =>
    intro f p L h x
    simpa using h x
  | cons e es ih =>
    intro f p L h x
    have hh := ih (ampStep shift c s f e) (polyStep shift p e) (L * c)
      (step_eval shift c s q L hcs f p e h) x
    simpa only [List.foldl_cons, List.length_cons, pow_succ', mul_assoc] using hh

-- Specialize the initial state to the all-zero computational basis state.
def vac (x : ℕ) : ℂ := if x = 0 then 1 else 0

def initCount (x k : ℕ) : ℕ := if x = 0 ∧ k = 0 then 1 else 0

def initPoly (x : ℕ) : Polynomial ℂ := Polynomial.C (vac x)

def edgeShift (e : ℕ × ℕ) (x : ℕ) : ℕ := Nat.xor x (2^e.1 + 2^e.2)

theorem init_coeff (x k : ℕ) : (initPoly x).coeff k = (initCount x k : ℂ) := by
  unfold initPoly
  rw [Polynomial.coeff_C]
  by_cases hx : x = 0 <;> by_cases hk : k = 0 <;>
    simp [vac, initCount, hx, hk]

theorem graph_coeff (es : List (ℕ × ℕ)) (x k : ℕ) :
    ((es.foldl (polyStep edgeShift) initPoly) x).coeff k =
      ((es.foldl (countStep edgeShift) initCount) x k : ℂ) :=
  fold_coeff edgeShift es initPoly initCount init_coeff x k

theorem graph_amplitude (es : List (ℕ × ℕ)) (c s q : ℂ)
    (hcs : c * q = s) (x : ℕ) :
    (es.foldl (ampStep edgeShift c s) vac) x =
      c ^ es.length * ((es.foldl (polyStep edgeShift) initPoly) x).eval q := by
  have h : ∀ x : ℕ, vac x = (1 : ℂ) * (initPoly x).eval q := by
    intro x
    simp [initPoly]
  simpa only [one_mul] using fold_eval edgeShift c s q hcs es vac initPoly 1 h x

#print axioms step_coeff
#print axioms fold_coeff
#print axioms step_eval
#print axioms fold_eval
#print axioms init_coeff
#print axioms graph_coeff
#print axioms graph_amplitude

end
end IQPCircuitSemantics


/- Uncompiled candidate. Independent direct edge-subset coefficient recurrence.
   The certificate compares the multiplicities of exact probability numerators.
   native_decide uses compiled computation; report its axioms separately. -/
namespace IQPCertificate
abbrev Edge := Nat × Nat
abbrev CoeffTable := Array (Array Nat)
abbrev SignatureRow := Nat × List Int

def graphG : List Edge :=
  [(0,4),(5,6),(4,7),(1,8),(2,8),(7,8),(3,9),(5,9),(6,9),(7,9),(8,9)]
def graphH : List Edge :=
  [(0,4),(1,7),(5,7),(2,8),(3,8),(6,8),(4,9),(5,9),(6,9),(7,9),(8,9)]

def init : CoeffTable :=
  ((List.range 1024).map fun x =>
    ((List.range 12).map fun k => if x = 0 ∧ k = 0 then 1 else 0).toArray).toArray

def edgeMask (e : Edge) : Nat := 2^e.1 + 2^e.2

def step (a : CoeffTable) (e : Edge) : CoeffTable :=
  ((List.range 1024).map fun x =>
    ((List.range 12).map fun k =>
      (a[x]!)[k]! + (if k = 0 then 0 else (a[Nat.xor x (edgeMask e)]!)[k-1]!)).toArray).toArray

def coeffTable (es : List Edge) : CoeffTable := es.foldl step init

def hamming (x : Nat) : Nat :=
  (List.range 10).foldl (fun a j => a + (x / 2^j) % 2) 0

def numerator (row : Array Nat) : List Int :=
  (List.range 12).map fun d =>
    (List.range 12).foldl (fun acc j =>
      if j ≤ 2*d ∧ 2*d-j < 12 then
        let p : Int := Int.ofNat (row[j]! * row[2*d-j]!)
        if j % 2 = d % 2 then acc + p else acc - p
      else acc) 0

def signature (es : List Edge) : List SignatureRow :=
  let a := coeffTable es
  (List.range 1024).map fun x => (hamming x, numerator a[x]!)

def sameCounts (a b : List SignatureRow) : Bool :=
  (a.length == b.length) && a.all (fun x => a.count x == b.count x)

end IQPCertificate

/- New candidate: connects the actual bounded array certificate to the
   previously checked unbounded recurrence and complex polynomial semantics.
   All new proofs are intended to be kernel checked. -/
namespace IQPArrayRefinement
open IQPCertificate IQPCircuitSemantics

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem rangeArray_get {α : Type} [Inhabited α]
    (f : Nat → α) (n i : Nat) (hi : i < n) :
    ((List.range n).map f).toArray[i]! = f i := by
  simp only [List.getElem!_toArray, List.getElem!_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]

def pack (f : Nat → Nat → Nat) : CoeffTable :=
  ((List.range 1024).map fun x =>
    ((List.range 12).map (f x)).toArray).toArray

theorem pack_get (f : Nat → Nat → Nat) (x k : Nat)
    (hx : x < 1024) (hk : k < 12) :
    ((pack f)[x]!)[k]! = f x k := by
  unfold pack
  have hrow := rangeArray_get (fun j : Nat => ((List.range 12).map (f j)).toArray) 1024 x hx
  rw [hrow]
  exact rangeArray_get (f x) 12 k hk

def Refines (a : CoeffTable) (f : Nat → Nat → Nat) : Prop :=
  ∀ x k, x < 1024 → k < 12 → (a[x]!)[k]! = f x k

theorem init_refines : Refines init initCount := by
  intro x k hx hk
  have hinit : init = pack initCount := rfl
  rw [hinit]
  exact pack_get initCount x k hx hk

theorem shift_bound (e : Edge) (x : Nat)
    (he : edgeMask e < 1024) (hx : x < 1024) :
    edgeShift e x < 1024 := by
  change Nat.xor x (edgeMask e) < 1024
  exact Nat.xor_lt_two_pow (n := 10) hx he

theorem step_refines (a : CoeffTable) (f : Nat → Nat → Nat)
    (e : Edge) (he : edgeMask e < 1024) (h : Refines a f) :
    Refines (step a e) (countStep edgeShift f e) := by
  intro x k hx hk
  let g : Nat → Nat → Nat := fun i j =>
    let row : Array Nat := a[i]!
    let shifted : Array Nat := a[edgeShift e i]!
    row[j]! + (if j = 0 then 0 else shifted[j-1]!)
  have hs : step a e = pack g := rfl
  rw [hs, pack_get g x k hx hk]
  dsimp only [g]
  cases k with
  | zero =>
    change ((a[x]! : Array Nat)[0]!) = f x 0
    exact h x 0 hx hk
  | succ k =>
    have hk' : k < 12 := by omega
    have hy := shift_bound e x he hx
    change ((a[x]! : Array Nat)[k+1]!) +
      ((a[edgeShift e x]! : Array Nat)[k]!) =
        f x (k+1) + f (edgeShift e x) k
    exact congrArg₂ Nat.add (h x (k+1) hx hk) (h (edgeShift e x) k hy hk')

theorem fold_refines (es : List Edge)
    (he : ∀ e ∈ es, edgeMask e < 1024) :
    ∀ (a : CoeffTable) (f : Nat → Nat → Nat), Refines a f →
      Refines (es.foldl step a) (es.foldl (countStep edgeShift) f) := by
  induction es with
  | nil =>
    intro a f h
    exact h
  | cons e es ih =>
    intro a f h
    have h₁ : edgeMask e < 1024 := he e (by simp)
    have h₂ : ∀ d ∈ es, edgeMask d < 1024 := by
      intro d hd
      exact he d (by simp [hd])
    exact ih h₂ (step a e) (countStep edgeShift f e) (step_refines a f e h₁ h)

theorem table_refines (es : List Edge)
    (he : ∀ e ∈ es, edgeMask e < 1024) :
    Refines (coeffTable es) (es.foldl (countStep edgeShift) initCount) :=
  fold_refines es he init initCount init_refines

theorem table_poly_coeff (es : List Edge)
    (he : ∀ e ∈ es, edgeMask e < 1024) (x k : Nat)
    (hx : x < 1024) (hk : k < 12) :
    ((es.foldl (polyStep edgeShift) initPoly) x).coeff k =
      (((coeffTable es)[x]!)[k]! : ℂ) := by
  rw [graph_coeff]
  exact congrArg (fun n : Nat => (n : ℂ)) (table_refines es he x k hx hk).symm

theorem G_masks : ∀ e ∈ graphG, edgeMask e < 1024 := by
  intro e he
  simp only [graphG, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with h | h | h | h | h | h | h | h | h | h | h <;> subst e <;> decide

theorem H_masks : ∀ e ∈ graphH, edgeMask e < 1024 := by
  intro e he
  simp only [graphH, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with h | h | h | h | h | h | h | h | h | h | h <;> subst e <;> decide

theorem G_table_poly (x k : Nat) (hx : x < 1024) (hk : k < 12) :
    ((graphG.foldl (polyStep edgeShift) initPoly) x).coeff k =
      (((coeffTable graphG)[x]!)[k]! : ℂ) :=
  table_poly_coeff graphG G_masks x k hx hk

theorem H_table_poly (x k : Nat) (hx : x < 1024) (hk : k < 12) :
    ((graphH.foldl (polyStep edgeShift) initPoly) x).coeff k =
      (((coeffTable graphH)[x]!)[k]! : ℂ) :=
  table_poly_coeff graphH H_masks x k hx hk

#print axioms rangeArray_get
#print axioms pack_get
#print axioms shift_bound
#print axioms init_refines
#print axioms step_refines
#print axioms fold_refines
#print axioms table_poly_coeff
#print axioms G_table_poly
#print axioms H_table_poly
end IQPArrayRefinement
