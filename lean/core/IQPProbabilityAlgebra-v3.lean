import Mathlib

/-!
  IQP probability bridge, coefficient-level version.

  This file deliberately avoids Polynomial/MonoidAlgebra definitions.
  It proves the finite convolution identity directly.  The separate
  Polynomial.coeff_mul bridge can then be added after this core is checked.

  No sorry, admit, axiom, or native_decide is used.
-/

namespace IQPProbabilityBridgeV2

noncomputable section

/-- The sign determined by the parity of j and d, as an integer. -/
def paritySignZ (j d : Nat) : Int :=
  if j % 2 = d % 2 then 1 else -1

/-- The same sign in the complex numbers. -/
def paritySignC (j d : Nat) : ℂ :=
  if j % 2 = d % 2 then 1 else -1

/-- Integer numerator coefficient, truncated to the 12 available entries. -/
def probCoeffZ (a : Nat → Int) (d : Nat) : Int :=
  ∑ j ∈ Finset.range (2 * d + 1),
    if j < 12 ∧ 2 * d - j < 12 then
      paritySignZ j d * a j * a (2 * d - j)
    else 0

/-- Complex version of the same finite coefficient formula. -/
def probCoeffFormulaC (a : Nat → Int) (d : Nat) : ℂ :=
  ∑ j ∈ Finset.range (2 * d + 1),
    if j < 12 ∧ 2 * d - j < 12 then
      paritySignC j d * (a j : ℂ) * (a (2 * d - j) : ℂ)
    else 0

/-- Positive-i amplitude coefficient at degree k. -/
def ampICoeff (a : Nat → Int) (k : Nat) : ℂ :=
  if k < 12 then (a k : ℂ) * Complex.I ^ k else 0

/-- Negative-i amplitude coefficient at degree k. -/
def ampNegICoeff (a : Nat → Int) (k : Nat) : ℂ :=
  if k < 12 then (a k : ℂ) * (-Complex.I) ^ k else 0

/-- Finite convolution of the positive- and negative-i amplitude coefficients. -/
def ampConvolution (a : Nat → Int) (d : Nat) : ℂ :=
  ∑ j ∈ Finset.range (2 * d + 1),
    ampICoeff a j * ampNegICoeff a (2 * d - j)

private theorem negOnePow_mod (n : Nat) :
    (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n % 2) := by
  have hn : n = n % 2 + 2 * (n / 2) := by omega
  rw [hn, pow_add, pow_mul]
  norm_num

private theorem negI_eq_I_pow_three :
    -Complex.I = Complex.I ^ 3 := by
  calc
    -Complex.I = Complex.I ^ 2 * Complex.I := by
      rw [Complex.I_sq]
      ring
    _ = Complex.I ^ 3 := by
      rfl

/-- Phase identity for a pair of terms whose total degree is even. -/
private theorem phase_identity (j l d : Nat) (hjl : j + l = 2 * d) :
    Complex.I ^ j * (-Complex.I) ^ l =
      (if j % 2 = d % 2 then (1 : ℂ) else -1) := by
  have hmod : (d + l) % 2 = (j + d) % 2 := by omega
  calc
    Complex.I ^ j * (-Complex.I) ^ l =
        Complex.I ^ j * (Complex.I ^ 3) ^ l := by
          rw [negI_eq_I_pow_three]
    _ = Complex.I ^ (j + 3 * l) := by
          rw [← pow_mul, ← pow_add]
    _ = Complex.I ^ (2 * (d + l)) := by
          congr 1 <;> omega
    _ = (-1 : ℂ) ^ (d + l) := by
          rw [pow_mul, Complex.I_sq]
    _ = (-1 : ℂ) ^ ((j + d) % 2) := by
          rw [negOnePow_mod, hmod]
    _ = (if j % 2 = d % 2 then (1 : ℂ) else -1) := by
          by_cases hp : j % 2 = d % 2
          · have he : (j + d) % 2 = 0 := by omega
            simp [hp, he]
          · have ho : (j + d) % 2 = 1 := by omega
            simp [hp, ho]

/-- The finite amplitude convolution equals the complex probability formula. -/
theorem ampConvolution_eq_probCoeffFormulaC (a : Nat → Int) (d : Nat) :
    ampConvolution a d = probCoeffFormulaC a d := by
  classical
  unfold ampConvolution probCoeffFormulaC ampICoeff ampNegICoeff
  apply Finset.sum_congr rfl
  intro j hj
  have hjle : j ≤ 2 * d := by
    have hlt : j < 2 * d + 1 := Finset.mem_range.mp hj
    omega
  by_cases hj12 : j < 12
  · by_cases hl12 : 2 * d - j < 12
    · have hsum : j + (2 * d - j) = 2 * d := by omega
      simp only [if_pos hj12, if_pos hl12, if_pos (And.intro hj12 hl12)]
      calc
        ((a j : ℂ) * Complex.I ^ j) *
            ((a (2 * d - j) : ℂ) * (-Complex.I) ^ (2 * d - j))
            = (a j : ℂ) * (a (2 * d - j) : ℂ) *
                (Complex.I ^ j * (-Complex.I) ^ (2 * d - j)) := by ring
        _ = (a j : ℂ) * (a (2 * d - j) : ℂ) *
              (if j % 2 = d % 2 then (1 : ℂ) else -1) := by
                rw [phase_identity j (2 * d - j) d hsum]
        _ = (if j % 2 = d % 2 then (1 : ℂ) else -1) *
              (a j : ℂ) * (a (2 * d - j) : ℂ) := by ring
    · simp [hj12, hl12]
  · simp [hj12]

/-- Casting the integer numerator gives the complex coefficient formula. -/
theorem probCoeffFormulaC_eq_cast (a : Nat → Int) (d : Nat) :
    probCoeffFormulaC a d = (probCoeffZ a d : ℂ) := by
  classical
  unfold probCoeffFormulaC probCoeffZ paritySignC paritySignZ
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : j < 12 ∧ 2 * d - j < 12
  · simp [h]
  · simp [h]

/-- Main coefficient-level bridge: the convolution is the cast integer certificate. -/
theorem ampConvolution_eq_cast (a : Nat → Int) (d : Nat) :
    ampConvolution a d = (probCoeffZ a d : ℂ) := by
  rw [ampConvolution_eq_probCoeffFormulaC, probCoeffFormulaC_eq_cast]

#print axioms negOnePow_mod
#print axioms phase_identity
#print axioms ampConvolution_eq_probCoeffFormulaC
#print axioms probCoeffFormulaC_eq_cast
#print axioms ampConvolution_eq_cast

end
end IQPProbabilityBridgeV2
