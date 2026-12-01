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
  | zero => simp [polyStep, countStep, Polynomial.coeff_add, h]
  | succ k => simp [polyStep, countStep, Polynomial.coeff_add, h, Nat.cast_add]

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
  by_cases hx : x = 0 <;> by_cases hk : k = 0 <;>
    simp [initPoly, vac, initCount, Polynomial.coeff_C, hx, hk]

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
#print axioms graph_coeff
#print axioms graph_amplitude

end
end IQPCircuitSemantics
