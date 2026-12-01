import Mathlib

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

-- The previously verified exact_certificate is not needed in this standalone module.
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

-- The certificate is the only native computation needed in this module.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem signature_perm : (signature graphG).Perm (signature graphH) := by
  apply List.isPerm_iff.mp
  native_decide

#print axioms signature_perm

noncomputable section
-- Keep the general argument symbolic: do not unfold either concrete graph.
private theorem probability_rows_perm_of_perm (es fs : List Edge) (c s : ℝ)
    (h : (signature es).Perm (signature fs)) :
    (probabilityRows es c s).Perm (probabilityRows fs c s) := by
  simpa only [signature_map] using (h.map (evalSignature c s))

-- The bridge above has already been proved. Prevent subsequent type checking
-- from reducing the concrete tables when comparing definitional equalities.
attribute [local irreducible] probabilityRows signature

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem probability_rows_perm (c s : ℝ) :
    (probabilityRows graphG c s).Perm (probabilityRows graphH c s) := by
  exact probability_rows_perm_of_perm graphG graphH c s signature_perm

#print axioms probability_rows_perm

private theorem grouped_perm_of_perm (a b : List (Nat × ℝ)) (w : Nat)
    (h : a.Perm b) :
    ((a.filter (fun r : Nat × ℝ => r.1 == w)).map Prod.snd).Perm
    ((b.filter (fun r : Nat × ℝ => r.1 == w)).map Prod.snd) := by
  exact (h.filter (fun r : Nat × ℝ => r.1 == w)).map (fun r : Nat × ℝ => r.2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem grouped_rows_perm (c s : ℝ) (w : Nat) :
    (((probabilityRows graphG c s).filter (fun r => r.1 == w)).map Prod.snd).Perm
    (((probabilityRows graphH c s).filter (fun r => r.1 == w)).map Prod.snd) := by
  exact grouped_perm_of_perm (probabilityRows graphG c s)
    (probabilityRows graphH c s) w (probability_rows_perm c s)

#print axioms grouped_rows_perm
#print axioms numerator_get
#print axioms eval_numerator
#print axioms row_eval
#print axioms signature_map
end
end IQPProbabilityMultiset
