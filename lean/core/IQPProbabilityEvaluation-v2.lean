import Mathlib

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
