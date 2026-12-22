/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleTangent
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SincLogComparison
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroHeadPhase

/-! # Phase savings for triangular averages -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The selected critical-line ordinates, each counted once with its
conjugate, contribute this amount to the absolute reciprocal majorant. -/
@[expose]
noncomputable def triangleMass {n : ℕ} (g : Fin n → ℝ) (a : ℝ) : ℝ :=
  ∑ i, 2 * Analysis.triangleModulus (a * g i) / g i

/-- Above 20 the width is at most 0.0005. A tangent at ten gives a
linear lower bound for the exponential that works on the full half-line. -/
private theorem scale_from_twenty {L t : ℝ} (hl : 20 ≤ L) (hu : t + 2 ≤ L) :
    triangleScale L t ≤ 0.0005 := by
  have he :=
    pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 2.7)
      (show 2.7 ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 10
  rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at he
  have hb :=
    mul_le_mul he (Real.add_one_le_exp (L / 2 - 10)) (by linarith only [hl]) (Real.exp_pos _).le
  rw [← Real.exp_add, add_sub_cancel] at hb
  unfold triangleScale
  apply (div_le_iff₀ (mul_pos (mul_pos two_pos Real.pi_pos) (Real.exp_pos _))).mpr
  linarith only [hb, hl, hu,
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (Real.exp_pos (L / 2)).le]

/-- The signed selected phase in a forward or backward average, before
normalization. The signed displacement b may be positive or negative. -/
@[expose]
noncomputable def trianglePhaseAverage {n : ℕ} (g : Fin n → ℝ) (L b : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, 2 * (1 - v) * zeroHeadPhase g (L + b * v)

/-- The normalized explicit-formula budget with the selected pairs
retained in the signed phase. The displacement b equals either ±a. -/
@[expose]
noncomputable def triangleWindowCost {n : ℕ} (g : Fin n → ℝ) (L t b : ℝ) : ℝ :=
  let a := triangleScale L t
  t / (2 * Real.pi) * Real.exp (2 * a / 3) +
    Real.exp (a / 6) *
      ((∑' ρ, triangleZeroWeight a ρ) - triangleMass g a + |trianglePhaseAverage g L b|) +
    2 / Real.exp (L / 2)

/-- The empty selection uses the absolute series alone, with no phase
requirement at high logarithmic heights. -/
theorem triangle_cost_empty (g : Fin 0 → ℝ) (L t b : ℝ) :
    let a := triangleScale L t
    triangleWindowCost g L t b =
      t / (2 * Real.pi) * Real.exp (2 * a / 3) + Real.exp (a / 6) * (∑' ρ, triangleZeroWeight a ρ) +
        2 / Real.exp (L / 2) := by
  simp only [triangleWindowCost, triangleMass, trianglePhaseAverage, zeroHeadPhase,
    Finset.univ_eq_empty, Finset.sum_empty, Complex.zero_re, mul_zero, sub_zero,
    intervalIntegral.integral_zero, abs_zero, add_zero]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
