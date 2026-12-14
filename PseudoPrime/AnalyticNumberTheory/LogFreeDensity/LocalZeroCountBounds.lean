/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletL.CompletedZeroPole
public import Mathlib.Analysis.Complex.ExponentialBounds
public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.LocalZeroCounting
public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.CompletedGenusZeroSums
public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.LocalZeroTuran

/-! # Uniform local zero count bounds -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.LogFreeDensity

/-- For conductor at least two, compare the height logarithm with the one at height
zero. The lower bounds on both logarithms absorb the two constant gamma terms. -/
private theorem localLog_budget {q : ℕ} (hq : 2 ≤ q) (t : ℝ) :
    109 * (Real.log (4 + |t|) + 1) + Real.log q + 4 + 109 * (Real.log 4 + 1) ≤
      274 + 141 * Real.log ((q : ℝ) * (|t| + 3)) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have ht : 3 ≤ |t| + 3 := le_add_of_nonneg_left (abs_nonneg _)
  have hq0 := lt_of_lt_of_le (by norm_num only : (0 : ℝ) < 2) hq'
  have ht0 := lt_of_lt_of_le (by norm_num only : (0 : ℝ) < 3) ht
  have h :=
    Real.log_le_log (add_pos_of_pos_of_nonneg (by norm_num only) (abs_nonneg t))
      (show 4 + |t| ≤ 4 / 3 * (|t| + 3) by linarith only [abs_nonneg t])
  rw [Real.log_mul (by norm_num only) ht0.ne',
    Real.log_div (by norm_num only) (by norm_num only)] at h
  have hfour : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num only, Real.log_pow, Nat.cast_ofNat]
  rw [Real.log_mul hq0.ne' ht0.ne']
  linarith only [h, hfour, Real.log_le_log (by norm_num only) hq',
    Real.log_le_log (by norm_num only) ht, Real.log_two_lt_d9, Real.log_three_gt_d9]

/-- Scaling a right-half-plane bound by the rectangle width cancels the pole term. -/
private theorem scale_rectangle_le {η X Y : ℝ} (hη : 0 < η) (h : X ≤ 4 / η + Y) :
    2 * η * X ≤ 8 + 2 * η * Y := by
  apply (mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two hη.le)).trans
  rw [mul_add, mul_assoc (2 : ℝ) η (4 / η), mul_div_cancel₀ _ hη.ne']
  norm_num only
  exact le_rfl

/-- For a primitive character, a rectangle of zeros within `η / 4` of `1 + it` has a
multiplicity bound from the right-half-plane genus sum. The Euler estimate contributes the
constant `8`; the remaining terms isolate the gamma growth and the central logarithmic derivative.
For `η ≤ 1 / 2`, the gamma contribution has one constant uniform in the shift, modulus, and
character. -/
theorem rectMass_euler_center {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hinv : χ⁻¹ ≠ 1) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2)
    {t : ℝ} (z w : ℂ)
    (hbox :
      ∀ ρ ∈ DirichletL.completedRectangleBox z w, ‖ρ - ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ η / 4) :
    ∃ A : ℝ,
      0 < A ∧
        DirichletL.completedMultiplicityCount χ hχ z w ≤
          8 + 2 * η * (A * (Real.log (4 + |t|) + 1) + |(logDeriv χ.completedLFunction 0).re|) := by
  refine ⟨109, by norm_num only, ?_⟩
  have hgenus := rectMass_genus_le hq hχ hp hinv hη z w hbox
  have hnorm := DirichletL.completedLogDeriv_smallShift_at hη (hη1.trans (by norm_num only)) χ hχ t
  have hPoints : (1 + (η : ℂ) + (t : ℂ) * Complex.I) = (((1 + η : ℝ) : ℂ) + Complex.I * t) := by
    rw [Complex.ofReal_add, Complex.ofReal_one]
    ring
  rw [hPoints] at hgenus
  apply hgenus.trans
  apply scale_rectangle_le hη
  rw [Complex.sub_re]
  linarith only [(Complex.re_le_norm _).trans hnorm,
    neg_le_abs (logDeriv χ.completedLFunction 0).re]

/-- The rectangle-count comparison with the two numerical coefficients
from the completed logarithmic derivative. -/
theorem uniform_euler_negOne_at :
    ∀ {q : ℕ} [NeZero q] (_hq : 2 ≤ q) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
      (_hp : χ.IsPrimitive) (_hinv : χ⁻¹ ≠ 1) {η : ℝ} (_hη : 0 < η) (_hη1 : η ≤ 1 / 2) {t : ℝ}
      (z w : ℂ)
      (_hbox :
        ∀ ρ ∈ DirichletL.completedRectangleBox z w, ‖ρ - ((1 : ℂ) + (t : ℝ) * Complex.I)‖ ≤ η / 4),
      DirichletL.completedMultiplicityCount χ hχ z w ≤
        8 + 2 * η * (109 * (Real.log (4 + |t|) + 1) + Real.log q + 4 + 109 * (Real.log 4 + 1)) := by
  intro q _ hq χ hχ hp hinv η hη hη1 t z w hbox
  have hgenus := rectMass_genus_negOne hq hχ hp hinv hη z w hbox
  have hPoints : (1 + (η : ℂ) + (t : ℂ) * Complex.I) = (((1 + η : ℝ) : ℂ) + Complex.I * t) := by
    rw [Complex.ofReal_add, Complex.ofReal_one]
    ring
  rw [hPoints] at hgenus
  exact
    hgenus.trans
      (scale_rectangle_le hη
        (DirichletL.shifted_genus_re_le hq hp hχ hinv hη (hη1.trans (by norm_num only)) t))

/-- A numerical coefficient for the logarithmic local zero-count estimate. -/
def localLogConstant : ℝ :=
  282

/-- The uniform local logarithmic zero-count constant is positive. -/
theorem localLogConstant_pos : 0 < localLogConstant := by norm_num only [localLogConstant]

/-- Apply the same absolute local logarithmic zero-count constant to any admissible rectangle. -/
theorem rectMass_localLog_le {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hinv : χ⁻¹ ≠ 1) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2)
    {t : ℝ} (z w : ℂ)
    (hbox :
      ∀ ρ ∈ DirichletL.completedRectangleBox z w, ‖ρ - ((1 : ℂ) + (t : ℝ) * Complex.I)‖ ≤ η / 4) :
    DirichletL.completedMultiplicityCount χ hχ z w ≤
      localLogConstant * (1 + η * Real.log ((q : ℝ) * (|t| + 3))) := by
  apply (uniform_euler_negOne_at hq hχ hp hinv hη hη1 z w hbox).trans
  apply
    (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (localLog_budget hq t) (mul_nonneg zero_le_two hη.le))).trans
  unfold localLogConstant
  linarith only [hη1]

/--
Inputs: an admissible primitive-character rectangle at conductor `q` and height `t`.

Claim: its multiplicity-weighted zero count is bounded by the natural ceiling of the explicit
uniform logarithmic estimate.

Proof: apply the uniform local estimate and use the defining upper-bound property of `Nat.ceil`.

Role: converts the analytic count estimate into the natural cap used by the fixed-multiple power
sum theorem.
-/
theorem rectMass_localCeil_le {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hinv : χ⁻¹ ≠ 1) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2)
    {t : ℝ} (z w : ℂ)
    (hbox :
      ∀ ρ ∈ DirichletL.completedRectangleBox z w, ‖ρ - ((1 : ℂ) + (t : ℝ) * Complex.I)‖ ≤ η / 4) :
    DirichletL.completedMultiplicityCount χ hχ z w ≤
      ((Nat.ceil (localLogConstant * (1 + η * Real.log ((q : ℝ) * (|t| + 3))) : ℝ) : ℕ) : ℝ) := by
  exact (rectMass_localLog_le hq hχ hp hinv hη hη1 z w hbox).trans (Nat.le_ceil _)

end PseudoPrime.AnalyticNumberTheory.LogFreeDensity
