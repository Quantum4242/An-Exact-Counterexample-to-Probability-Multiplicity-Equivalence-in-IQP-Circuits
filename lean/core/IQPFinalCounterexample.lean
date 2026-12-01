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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_certificate : sameCounts (signature graphG) (signature graphH) = true := by
  native_decide

#print axioms exact_certificate
end IQPCertificate



/- Stage 7 candidate v2. Reordered helper lemmas before their use. Homogeneous probability identity for eleven gates.
   The coefficients are arbitrary; no division by cos(theta).
   Standalone file for Lean Web. Not compiled in this environment. -/
namespace IQPProbabilityEvaluation

noncomputable section
open scoped BigOperators

private theorem sum12 {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    (∑ k ∈ Finset.range 12, f k) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  rw [Finset.sum_range_succ f 11, Finset.sum_range_succ f 10, Finset.sum_range_succ f 9,
    Finset.sum_range_succ f 8, Finset.sum_range_succ f 7, Finset.sum_range_succ f 6,
    Finset.sum_range_succ f 5, Finset.sum_range_succ f 4, Finset.sum_range_succ f 3,
    Finset.sum_range_succ f 2, Finset.sum_range_succ f 1, Finset.sum_range_succ f 0, Finset.sum_range_zero, zero_add]

def amplitude (a : ℕ → ℝ) (c s : ℝ) : ℂ :=
  ∑ k ∈ Finset.range 12, ((a k * s^k * c^(11-k) : ℝ) : ℂ) * Complex.I^k

-- Same finite range, bound checks and signs as IQPCertificate.numerator.
def numeratorR (a : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range 12,
    if j ≤ 2*d ∧ 2*d-j < 12 then
      (if j % 2 = d % 2 then 1 else -1) * a j * a (2*d-j)
    else 0

def numeratorZ (a : ℕ → ℤ) (d : ℕ) : ℤ :=
  ∑ j ∈ Finset.range 12,
    if j ≤ 2*d ∧ 2*d-j < 12 then
      (if j % 2 = d % 2 then 1 else -1) * a j * a (2*d-j)
    else 0

def probabilityR (a : ℕ → ℝ) (c s : ℝ) : ℝ :=
  ∑ d ∈ Finset.range 12, numeratorR a d * s^(2*d) * c^(22-2*d)

def probabilityZ (a : ℕ → ℤ) (c s : ℝ) : ℝ :=
  ∑ d ∈ Finset.range 12, (numeratorZ a d : ℝ) * s^(2*d) * c^(22-2*d)

private theorem I_re_0 : (Complex.I ^ 0).re = 1 := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
private theorem I_re_1 : (Complex.I ^ 1).re = 0 := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
private theorem I_re_2 : (Complex.I ^ 2).re = -1 := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
private theorem I_re_3 : (Complex.I ^ 3).re = 0 := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
private theorem I_re_4 : (Complex.I ^ 4).re = 1 := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
private theorem I_re_5 : (Complex.I ^ 5).re = 0 := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
private theorem I_re_6 : (Complex.I ^ 6).re = -1 := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
private theorem I_re_7 : (Complex.I ^ 7).re = 0 := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
private theorem I_re_8 : (Complex.I ^ 8).re = 1 := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
private theorem I_re_9 : (Complex.I ^ 9).re = 0 := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
private theorem I_re_10 : (Complex.I ^ 10).re = -1 := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
private theorem I_re_11 : (Complex.I ^ 11).re = 0 := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]

private theorem I_im_0 : (Complex.I ^ 0).im = 0 := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
private theorem I_im_1 : (Complex.I ^ 1).im = 1 := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
private theorem I_im_2 : (Complex.I ^ 2).im = 0 := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
private theorem I_im_3 : (Complex.I ^ 3).im = -1 := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
private theorem I_im_4 : (Complex.I ^ 4).im = 0 := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
private theorem I_im_5 : (Complex.I ^ 5).im = 1 := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
private theorem I_im_6 : (Complex.I ^ 6).im = 0 := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
private theorem I_im_7 : (Complex.I ^ 7).im = -1 := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
private theorem I_im_8 : (Complex.I ^ 8).im = 0 := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
private theorem I_im_9 : (Complex.I ^ 9).im = 1 := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
private theorem I_im_10 : (Complex.I ^ 10).im = 0 := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
private theorem I_im_11 : (Complex.I ^ 11).im = -1 := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]

theorem amplitude_re (a : ℕ → ℝ) (c s : ℝ) :
    (amplitude a c s).re =
      a 0 * s^0 * c^11 - a 2 * s^2 * c^9 + a 4 * s^4 * c^7 - a 6 * s^6 * c^5 + a 8 * s^8 * c^3 - a 10 * s^10 * c^1 := by
  unfold amplitude
  rw [sum12]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    I_re_0, I_re_1, I_re_2, I_re_3, I_re_4, I_re_5, I_re_6, I_re_7, I_re_8, I_re_9, I_re_10, I_re_11, I_im_0, I_im_1, I_im_2, I_im_3, I_im_4, I_im_5, I_im_6, I_im_7, I_im_8, I_im_9, I_im_10, I_im_11]
  norm_num <;> ring

theorem amplitude_im (a : ℕ → ℝ) (c s : ℝ) :
    (amplitude a c s).im =
      a 1 * s^1 * c^10 - a 3 * s^3 * c^8 + a 5 * s^5 * c^6 - a 7 * s^7 * c^4 + a 9 * s^9 * c^2 - a 11 * s^11 * c^0 := by
  unfold amplitude
  rw [sum12]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    I_re_0, I_re_1, I_re_2, I_re_3, I_re_4, I_re_5, I_re_6, I_re_7, I_re_8, I_re_9, I_re_10, I_re_11, I_im_0, I_im_1, I_im_2, I_im_3, I_im_4, I_im_5, I_im_6, I_im_7, I_im_8, I_im_9, I_im_10, I_im_11]
  norm_num <;> ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Main homogeneous identity, for every pair of real parameters c,s. -/
theorem normSq_amplitude (a : ℕ → ℝ) (c s : ℝ) :
    Complex.normSq (amplitude a c s) = probabilityR a c s := by
  rw [Complex.normSq_apply, amplitude_re, amplitude_im]
  unfold probabilityR
  rw [sum12]
  simp only [numeratorR, sum12]
  norm_num <;> ring

/-- Casting the integer convolution gives the real convolution. -/
theorem numerator_cast (a : ℕ → ℤ) (d : ℕ) :
    (numeratorZ a d : ℝ) = numeratorR (fun k => (a k : ℝ)) d := by
  unfold numeratorZ numeratorR
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : j ≤ 2*d ∧ 2*d-j < 12 <;> by_cases h' : j % 2 = d % 2 <;>
    simp [h, h']

/-- All angles, including cos(theta)=0, once c=cos(theta), s=sin(theta). -/
theorem integer_probability (a : ℕ → ℤ) (c s : ℝ) :
    Complex.normSq (amplitude (fun k => (a k : ℝ)) c s) = probabilityZ a c s := by
  rw [normSq_amplitude]
  unfold probabilityR probabilityZ
  apply Finset.sum_congr rfl
  intro d hd
  rw [numerator_cast]

#print axioms amplitude_re
#print axioms amplitude_im
#print axioms normSq_amplitude
#print axioms numerator_cast
#print axioms integer_probability

end
end IQPProbabilityEvaluation


/- Stage 8 candidate: evaluate the exact integer signature as a list of
   (Hamming weight, real probability) pairs, with multiplicities preserved.
   The new isPerm certificate uses native_decide, like the existing certificate.
   No new axiom or sorry. Not compiled locally. -/
namespace IQPProbabilityMultiset
open IQPCertificate IQPProbabilityEvaluation
open scoped BigOperators
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private theorem sum12Z (f : ℕ → ℤ) :
    (∑ k ∈ Finset.range 12, f k) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  rw [Finset.sum_range_succ f 11, Finset.sum_range_succ f 10, Finset.sum_range_succ f 9,
    Finset.sum_range_succ f 8, Finset.sum_range_succ f 7, Finset.sum_range_succ f 6,
    Finset.sum_range_succ f 5, Finset.sum_range_succ f 4, Finset.sum_range_succ f 3,
    Finset.sum_range_succ f 2, Finset.sum_range_succ f 1, Finset.sum_range_succ f 0, Finset.sum_range_zero, zero_add]

private theorem range12 : List.range 12 = [0,1,2,3,4,5,6,7,8,9,10,11] := by decide

def rowInt (row : Array Nat) (k : Nat) : Int := Int.ofNat row[k]!

def termZ (row : Array Nat) (d j : Nat) : Int :=
  if j ≤ 2*d ∧ 2*d-j < 12 then
    (if j % 2 = d % 2 then 1 else -1) * rowInt row j * rowInt row (2*d-j)
  else 0

private theorem fold_num (row : Array Nat) (d : Nat) (xs : List Nat) (acc : Int) :
    xs.foldl (fun acc j =>
      if j ≤ 2*d ∧ 2*d-j < 12 then
        let p : Int := Int.ofNat (row[j]! * row[2*d-j]!)
        if j % 2 = d % 2 then acc + p else acc - p
      else acc) acc = acc + (xs.map (termZ row d)).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons j js ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    by_cases h : j ≤ 2*d ∧ 2*d-j < 12
    · by_cases h' : j % 2 = d % 2
      · simp [termZ, rowInt, h, h', Int.natCast_mul] <;> ring
      · simp [termZ, rowInt, h, h', Int.natCast_mul] <;> ring
    · simp [termZ, h]

/-- The original foldl numerator has precisely the coefficient proved in stage 7. -/
theorem numerator_get (row : Array Nat) (d : Nat) (hd : d < 12) :
    (numerator row)[d]! = numeratorZ (rowInt row) d := by
  unfold numerator
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hd, Option.map_some, Option.getD_some]
  rw [fold_num, zero_add]
  change ((List.range 12).map (termZ row d)).sum = ∑ j ∈ Finset.range 12, termZ row d j
  rw [sum12Z, range12]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- Evaluate a probability numerator in homogeneous form, including c=0. -/
def evalNumerator (qs : List Int) (c s : ℝ) : ℝ :=
  ∑ d ∈ Finset.range 12, (qs[d]! : ℝ) * s^(2*d) * c^(22-2*d)

theorem eval_numerator (row : Array Nat) (c s : ℝ) :
    evalNumerator (numerator row) c s = probabilityZ (rowInt row) c s := by
  unfold evalNumerator probabilityZ
  apply Finset.sum_congr rfl
  intro d hd
  rw [numerator_get row d (Finset.mem_range.mp hd)]

/-- Push the coefficient signature forward to actual real-valued probabilities. -/
def evalSignature (c s : ℝ) (r : SignatureRow) : Nat × ℝ :=
  (r.1, evalNumerator r.2 c s)

def rowProbability (row : Array Nat) (c s : ℝ) : ℝ :=
  Complex.normSq (amplitude (fun k => (rowInt row k : ℝ)) c s)

theorem row_eval (row : Array Nat) (c s : ℝ) :
    evalNumerator (numerator row) c s = rowProbability row c s := by
  rw [eval_numerator, rowProbability, integer_probability]

def probabilityRows (es : List Edge) (c s : ℝ) : List (Nat × ℝ) :=
  (List.range 1024).map fun x => (hamming x, rowProbability ((coeffTable es)[x]!) c s)

theorem signature_map (es : List Edge) (c s : ℝ) :
    (signature es).map (evalSignature c s) = probabilityRows es c s := by
  simp only [signature, probabilityRows, List.map_map, Function.comp_def,
    evalSignature, row_eval]

end

-- Independent permutation certificate on the same exact integer signature.
-- It is computable, and does not use equality testing on real numbers.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signature_perm : (signature graphG).Perm (signature graphH) := by
  apply List.isPerm_iff.mp
  native_decide

noncomputable section
/-- Mapping a permutation preserves multiplicities even when evaluation causes
    distinct numerator polynomials to coincide at a special angle. -/
theorem probability_rows_perm (c s : ℝ) :
    (probabilityRows graphG c s).Perm (probabilityRows graphH c s) := by
  have h := signature_perm.map (evalSignature c s)
  rw [signature_map, signature_map] at h
  exact h

/-- Filter and project abstract lists before specializing to the large tables. -/
private theorem grouped_perm_of_perm (a b : List (Nat × ℝ)) (w : Nat)
    (h : a.Perm b) :
    ((a.filter (fun r : Nat × ℝ => r.1 == w)).map Prod.snd).Perm
    ((b.filter (fun r : Nat × ℝ => r.1 == w)).map Prod.snd) := by
  have hf : (a.filter (fun r : Nat × ℝ => r.1 == w)).Perm
      (b.filter (fun r : Nat × ℝ => r.1 == w)) :=
    h.filter (fun r : Nat × ℝ => r.1 == w)
  exact hf.map (fun r : Nat × ℝ => r.2)

-- All probabilities, with multiplicities, within each Hamming weight.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem grouped_rows_perm (c s : ℝ) (w : Nat) :
    (((probabilityRows graphG c s).filter (fun r => r.1 == w)).map Prod.snd).Perm
    (((probabilityRows graphH c s).filter (fun r => r.1 == w)).map Prod.snd) := by
  exact grouped_perm_of_perm (probabilityRows graphG c s)
    (probabilityRows graphH c s) w (probability_rows_perm c s)

#print axioms numerator_get
#print axioms eval_numerator
#print axioms row_eval
#print axioms signature_map
#print axioms signature_perm
#print axioms probability_rows_perm
#print axioms grouped_rows_perm
end
end IQPProbabilityMultiset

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
open IQPCircuitSemantics IQPArrayRefinement IQPProbabilityEvaluation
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

theorem row_amplitude (es : List IQPCertificate.Edge)
    (he : ∀ e ∈ es, IQPCertificate.edgeMask e < 1024)
    (hm : es.length = 11) (c s : ℝ) (x : Nat) (hx : x < 1024) :
    circuitAmplitude es c s x =
      amplitude (fun k => (IQPProbabilityMultiset.rowInt ((IQPCertificate.coeffTable es)[x]!) k : ℝ)) c s := by
  unfold circuitAmplitude
  rw [graph_hom, hm]
  unfold hom amplitude
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < 12 := Finset.mem_range.mp hk
  have hr := table_refines es he x k hx hk'
  rw [← hr]
  unfold IQPProbabilityMultiset.rowInt
  push_cast
  rw [mul_pow]
  ring

-- Compare the actual gate-recurrence probability lists with the certificate.
def circuitRows (es : List IQPCertificate.Edge) (c s : ℝ) : List (Nat × ℝ) :=
  (List.range 1024).map fun x =>
    (IQPCertificate.hamming x, Complex.normSq (circuitAmplitude es c s x))

theorem circuitRows_eq (es : List IQPCertificate.Edge)
    (he : ∀ e ∈ es, IQPCertificate.edgeMask e < 1024)
    (hm : es.length = 11) (c s : ℝ) :
    circuitRows es c s = IQPProbabilityMultiset.probabilityRows es c s := by
  unfold circuitRows IQPProbabilityMultiset.probabilityRows
  apply List.map_congr_left
  intro x hx
  have hx' : x < 1024 := List.mem_range.mp hx
  rw [row_amplitude es he hm c s x hx'] <;> rfl

-- Grouped lists (with zeros and multiplicities) for the actual gate recurrence.
def circuitGroup (es : List IQPCertificate.Edge) (c s : ℝ) (w : Nat) : List ℝ :=
  ((circuitRows es c s).filter (fun r => r.1 == w)).map Prod.snd

theorem circuit_group_perm (c s : ℝ) (w : Nat) :
    (circuitGroup IQPCertificate.graphG c s w).Perm
      (circuitGroup IQPCertificate.graphH c s w) := by
  have hG : IQPCertificate.graphG.length = 11 := by decide
  have hH : IQPCertificate.graphH.length = 11 := by decide
  unfold circuitGroup
  rw [circuitRows_eq IQPCertificate.graphG G_masks hG,
    circuitRows_eq IQPCertificate.graphH H_masks hH]
  exact IQPProbabilityMultiset.grouped_rows_perm c s w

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
-- The only expected nonstandard trust dependency is the stage-8 native certificate.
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

#print axioms step_supported
#print axioms hom_step
#print axioms fold_hom
#print axioms graph_hom
#print axioms row_amplitude
#print axioms circuitRows_eq
#print axioms circuit_group_perm
#print axioms same_G
#print axioms same_H
#print axioms valid_G
#print axioms valid_H
#print axioms counterexample
end
end IQPFinal
