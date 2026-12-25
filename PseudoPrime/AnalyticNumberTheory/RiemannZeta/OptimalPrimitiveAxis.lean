/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalModeDifference
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalWeightedBlock

/-! # Separated coefficients of a primitive -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The real coefficient t^(k-1) is multiplicative in the factors
of the modulus, including at order zero where it equals 1/t. -/
@[expose]
noncomputable def primitiveAxis (k : ℕ) (t : ℝ) : ℝ :=
  t ^ k / t

/-- The maximum coefficient used on the dyadic interval (U/2,U].
Only order zero needs the lower endpoint. -/
@[expose]
noncomputable def primitiveCap (k : ℕ) (U : ℝ) : ℝ :=
  if k = 0 then 2 / U else U ^ (k - 1)

/-- The complex frequency factor contains the entire dependence
of the coefficient on j. Its norm is at most (πD)^(-k). -/
@[expose]
noncomputable def primitiveFrequency (k j : ℕ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I * j : ℂ)) ^ k

/-- A positive dyadic scale yields a strictly positive divisor for
normalizing either of the two coefficient sequences. -/
theorem primitive_cap_pos (k : ℕ) {U : ℝ} (hu : 0 < U) : 0 < primitiveCap k U := by
  unfold primitiveCap
  exact iteInduction (fun _ ↦ div_pos two_pos hu) (fun _ ↦ pow_pos hu _)

/-- Bound the coefficient on one axis by using its monotonicity
for positive orders and reversing the comparison for the reciprocal. -/
theorem primitive_axis_le (k : ℕ) {U : ℝ} (hu : 0 < U) {m : ℕ} (hm : m ∈ sieveDyadic U) :
    ‖(primitiveAxis k m : ℂ)‖ ≤ primitiveCap k U := by
  obtain ⟨hl, hr⟩ := (sieve_dyadic_mem hu).mp hm
  have hp := (half_pos hu).trans hl
  rw [Complex.norm_real, Real.norm_eq_abs, primitiveAxis,
    abs_of_nonneg (div_nonneg (pow_pos hp _).le hp.le)]
  cases k with
  | zero =>
    rw [primitiveCap, ite_eq_left rfl, pow_zero, div_le_div_iff₀ hp hu]
    linarith only [hl]
  | succ
    k =>
    rw [primitiveCap, ite_eq_right (Nat.succ_ne_zero _), Nat.succ_sub_one, pow_succ,
      mul_div_cancel_right₀ _ hp.ne']
    exact pow_le_pow_left₀ hp.le hr _

/-- In a band of scale D all positive frequencies exceed D/2,
so 2πj can be replaced by πD before taking the k-th power. -/
theorem primitive_frequency_le (k : ℕ) {D : ℝ} (hd : 0 < D) {j : ℕ} (hj : j ∈ sieveDyadic D) :
    ‖primitiveFrequency k j‖ ≤ (1 / (Real.pi * D)) ^ k := by
  have hl := ((sieve_dyadic_mem hd).mp hj).1
  simp only [primitiveFrequency, norm_pow, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
    Complex.norm_natCast]
  apply
    pow_le_pow_left₀
      (div_nonneg zero_le_one
        (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (Nat.cast_nonneg _)))
  exact
    one_div_le_one_div_of_le (mul_pos Real.pi_pos hd)
      (by linarith only [mul_lt_mul_of_pos_left hl Real.pi_pos])

/-- Move the integer frequency to the argument and split the
modulus into its fixed factor T and the two summation variables. -/
private theorem primitive_phase_split (T m n j : ℕ) (y : ℝ) :
    sievePhase j (y / (↑(T * m * n) : ℝ)) = sievePhase 1 (y / T * j / ((m : ℝ) * n)) := by
  simp only [sievePhase, Nat.cast_mul, Complex.ofReal_mul, Complex.ofReal_natCast, Int.cast_natCast,
    Int.cast_one, div_eq_mul_inv, mul_inv]
  congr 1
  ring

/-- Each primitive splits into one factor per axis, a pure
frequency coefficient, and the phase used by the bilinear estimate. -/
theorem mode_primitive_split (k T m n j : ℕ) (y : ℝ) :
    modePrimitive k (T * m * n) j y =
      (primitiveAxis k T : ℂ) * primitiveAxis k m *
        (primitiveAxis k n * primitiveFrequency k j *
          sievePhase 1 (y / T * j / ((m : ℝ) * n))) := by
  rw [modePrimitive, primitive_phase_split]
  simp only [primitiveAxis, primitiveFrequency, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast, Nat.cast_mul, Int.cast_natCast]
  simp only [div_eq_mul_inv, mul_pow, mul_inv]
  ring

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
