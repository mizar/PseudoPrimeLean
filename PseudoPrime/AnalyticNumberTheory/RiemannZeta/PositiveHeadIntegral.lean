/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveZeroHead
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroHeadMidpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # From the positive head to a real interval integral -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- On a positive compact interval the real part of y^ρ/ρ
with a real constant weight is integrable for every complex ρ.
Use continuity away from zero before summing the antiderivatives. -/
private theorem integrable_phase_power {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (ρ : ℂ) (m : ℝ) :
    IntervalIntegrable (fun y : ℝ => m * ((y : ℂ) ^ ρ / ρ).re) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  intro y hy
  have h := Complex.continuousAt_ofReal_cpow_const y ρ (Or.inr (ha.trans_le hy.1).ne')
  exact (((h.div_const ρ).re).const_mul m).continuousWithinAt

/-- A zero in the finite nontrivial ledger at T ≥ 0 is not −1.
Use its nonnegative real part to justify the antiderivative for
the integrated phase term. -/
private theorem ledger_add_one_ne {T : ℝ} (hT : 0 ≤ T) {ρ : ℂ} (hρ : ρ ∈ zerosUpTo T) :
    ρ + 1 ≠ 0 := by
  have h := (mem_zerosUpTo hT).mp hρ
  intro he
  have hr := congrArg Complex.re he
  rw [Complex.add_re, Complex.one_re, Complex.zero_re] at hr
  linarith only [hr, h.2.1]

/-- Under RH, for T ≥ 0 and 0 < a ≤ b, the integrated real head
in the Chebyshev difference formula equals the integral of √y times
the normalized positive head. Use the real antiderivative on the full
ledger and conjugation at each base. No midpoint error is incurred. -/
theorem integral_positiveHead (hRH : RiemannHypothesis) {T a b : ℝ} (hT : 0 ≤ T) (ha : 0 < a)
    (hab : a ≤ b) :
    (∫ y in a..b, Real.sqrt y * positiveZeroHead y T) =
      (∑ ρ ∈ zerosUpTo T,
          (riemannZetaZeroMultiplicity ρ : ℂ) * ((b : ℂ) ^ (ρ + 1) - (a : ℂ) ^ (ρ + 1)) /
            (ρ * (ρ + 1))).re := by
  have he :
    (∫ y in a..b, Real.sqrt y * positiveZeroHead y T) =
      ∫ y in a..b,
        (∑ ρ ∈ zerosUpTo T, (riemannZetaZeroMultiplicity ρ : ℂ) * ((y : ℂ) ^ ρ / ρ)).re := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hab]
    exact fun _ hy => (re_zero_sum_eq_positiveHead hRH (ha.trans_le hy.1) hT).symm
  rw [he]
  simp only [mul_div_assoc, Complex.re_sum, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  rw [intervalIntegral.integral_finsetSum (fun ρ _ => integrable_phase_power ha hab ρ _)]
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [intervalIntegral.integral_const_mul, integral_re_cpow_div (ledger_add_one_ne hT hρ) ha hab]

/-- Given RH and T ≥ 0, suppose the signed head multiplied by
√y has magnitude at most H on [a,b] with 0 < a ≤ b. Then the real
integrated zero sum there has magnitude at most (b−a)H.
Use the exact integral and the interval norm bound on both sides of x. -/
theorem abs_integral_positiveHead (hRH : RiemannHypothesis) {T a b H : ℝ} (hT : 0 ≤ T) (ha : 0 < a)
    (hab : a ≤ b) (hH : ∀ y ∈ Set.Icc a b, |Real.sqrt y * positiveZeroHead y T| ≤ H) :
    |(∑ ρ ∈ zerosUpTo T,
            (riemannZetaZeroMultiplicity ρ : ℂ) * ((b : ℂ) ^ (ρ + 1) - (a : ℂ) ^ (ρ + 1)) /
              (ρ * (ρ + 1))).re| ≤
      (b - a) * H := by
  rw [← integral_positiveHead hRH hT ha hab, ← Real.norm_eq_abs, mul_comm, ←
    abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [Set.uIoc_of_le hab]
  intro y hy
  rw [Real.norm_eq_abs]
  exact hH y (Set.Ioc_subset_Icc_self hy)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
