/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannXi.CenteredHadamard

/-!
# Unconditional inverse-power masses and tails of xi zeros

Remove the regularized denominator using the nonzero value at the origin. The resulting
summable actual-zero weights provide inverse-square mass and quantitative radius tails.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannXi

/-- For a real exponent and a complex point, assign xi-zero multiplicity divided
by the norm to that exponent at zeros, and zero elsewhere. The indicator retains only
actual zeros. For exponent greater than one this is summable without RH and supplies
finite zero masses and quantitative high-radius tails. -/
noncomputable def inversePowerZeroWeight (p : ℝ) (ρ : ℂ) : ℝ :=
  if riemannXi ρ = 0 then (riemannXiZeroMultiplicity ρ : ℝ) / ‖ρ‖ ^ p else 0

/-- There is a positive radius separating every xi zero from the origin.
Xi is continuous and nonzero at zero, so a sufficiently small ball contains no zero.
This removes the artificial denominator regularization from the order-one power mass. -/
theorem exists_zero_norm_gap : ∃ r : ℝ, 0 < r ∧ ∀ ρ : ℂ, riemannXi ρ = 0 → r ≤ ‖ρ‖ := by
  have hn : ∀ᶠ s : ℂ in nhds 0, riemannXi s ≠ 0 :=
    differentiable_riemannXi.continuous.continuousAt.eventually_ne
      (by
        rw [riemannXi_zero]; norm_num only)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp hn
  refine ⟨r, hr, fun ρ hz ↦ ?_⟩
  by_contra h
  exact hb (by simpa only [dist_zero_right] using lt_of_not_ge h) hz

/-- For every real exponent and point, the inverse-power xi-zero weight is nonnegative.
Use nonnegative natural multiplicity and real powers. This permits summability comparison
and finite-sum bounds without any choice of zero enumeration. -/
theorem inversePowerZeroWeight_nonneg (p : ℝ) (ρ : ℂ) : 0 ≤ inversePowerZeroWeight p ρ := by
  dsimp only [inversePowerZeroWeight]
  split
  · exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  · exact le_rfl

/-- For a positive uniform zero-norm gap and nonnegative exponent, the unregularized
xi-zero weight is bounded by a constant times the regularized order-one weight.
Compare one plus the norm with the norm times one plus the inverse gap.
This transfers unconditional regularized power-mass summability. -/
theorem inversePowerZeroWeight_le_regular {r p : ℝ} (hr : 0 < r) (hp : 0 ≤ p)
    (hgap : ∀ ρ : ℂ, riemannXi ρ = 0 → r ≤ ‖ρ‖) (ρ : ℂ) :
    inversePowerZeroWeight p ρ ≤
      (1 + 1 / r) ^ p * General.regularPowerZeroWeight riemannXi p ρ := by
  have hA := add_pos zero_lt_one (one_div_pos.mpr hr)
  have hB := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg ρ)
  dsimp only [inversePowerZeroWeight, General.regularPowerZeroWeight]
  split
  next hz =>
    have hn : 0 < ‖ρ‖ := hr.trans_le (hgap ρ hz)
    have hmul : 1 + ‖ρ‖ ≤ (1 + 1 / r) * ‖ρ‖ := by
      have hdiv := (one_le_div hr).mpr (hgap ρ hz)
      rw [show (1 + 1 / r) * ‖ρ‖ = ‖ρ‖ + ‖ρ‖ / r by ring]
      linarith only [hdiv]
    have hpow := Real.rpow_le_rpow hB.le hmul hp
    rw [Real.mul_rpow hA.le hn.le] at hpow
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hn p) (Real.rpow_pos_of_pos hB p)).mpr
    have hm :=
      mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (riemannXiZeroMultiplicity ρ) : (0 : ℝ) ≤ _)
    dsimp only [riemannXiZeroMultiplicity] at hm ⊢
    nlinarith only [hm]
  next hz =>
    exact
      mul_nonneg (Real.rpow_nonneg hA.le _)
        (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hB.le _))

/-- For every exponent greater than one, the actual xi-zero multiplicities divided
by the corresponding norm power form a summable family. Use the positive zero-norm gap
and the established order-one regularized mass. This theorem does not assume RH. -/
theorem summable_inversePowerZeroWeight {p : ℝ} (hp : 1 < p) :
    Summable (inversePowerZeroWeight p) := by
  obtain ⟨r, hr, hgap⟩ := exists_zero_norm_gap
  exact
    Summable.of_nonneg_of_le (inversePowerZeroWeight_nonneg p)
      (inversePowerZeroWeight_le_regular hr (zero_lt_one.trans hp).le hgap)
      ((summable_regularPowerZeroWeight_riemannXi hp).mul_left ((1 + 1 / r) ^ p))

end PseudoPrime.AnalyticNumberTheory.RiemannXi
