/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.NumericalLogBounds
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterFiniteCell
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUniformClosedNegative
public import PseudoPrime.PrimeTestBounds.MillerRabin.SquarePrincipalCore
import PseudoPrime.PrimeTestBounds.MillerRabin.SquareRecoveryGap
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformRadiusBound

/-! # Square recovery at a general conductor slope -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The square recovery budget at an upper radius b. It combines the
Chebyshev error, the Gamma lower bound, and the reflected and Euler upper
bounds with the additional conductor cost at slope τ. -/
@[expose]
public noncomputable def squareCellBudget (τ b η g R H J : ℝ) : ℝ :=
  (3181 / 100000) * b + (4 * b + 3 * (1839 / 1000)) * R + H + 4 * J - 21 / 250 +
            4 * (89611 / 1000000) * η -
          236 / 100000 +
        62 / 1000 -
      3 * g +
    (3 / 8 + 2 * R) * b * (τ - 2)

/-- The square recovery budget with a caller-supplied positive boundary credit. -/
@[expose]
public noncomputable def squareCellBudgetWithCredit (τ b η g R H J β : ℝ) : ℝ :=
  squareCellBudget τ b η g R H J + 236 / 100000 - β

/-- Given finite psi and Gamma bounds on a radius band and a scalar budget
at its upper endpoint with boundary credit `β`, square recovery provides a uniform rejecting prime
under GRH whenever the log conductor is at most τ times the radius. -/
public theorem square_radius_of_credit {a b τ η g R H J β : ℝ} (ha : 465 / 2 ≤ a) (hb : b ≤ 280)
    (hβ0 : 0 ≤ β) (hβ : β * b < 4 * (896 / 10000) * (1837 / 1000)) (hτ : 2 ≤ τ) (hη : 0 ≤ η)
    (hψ : ∀ r ∈ Set.Icc a b, r ^ 2 - η * r ≤ Chebyshev.psi (r ^ 2))
    (hΓ : ∀ r ∈ Set.Icc a b, g ≤ quarterGammaFirstCorrection (Real.log (r ^ 2) + 21 / 8))
    (hcap :
      ∀ r ∈ Set.Icc a b,
        quarterReflectedScale r ≤ R ∧
          quarterMomentScale r ≤ H ∧ quarterEulerClosedTailCap (r ^ 2) ≤ J)
    (hc : squareCellBudgetWithCredit τ b η g R H J β ≤ (3117 / 400) * (27 / 25) ^ 5) :
    UniformRadiusBound τ a b := by
  intro n hn ho hu hg r hr hL
  have hrlo := ha.trans hr.1
  have hr0 : 0 < r := (by norm_num only : (0 : ℝ) < 465 / 2).trans_le hrlo
  have hx : (625 : ℝ) ≤ r ^ 2 :=
    (by norm_num only : (625 : ℝ) ≤ (465 / 2) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num only) hrlo 2)
  obtain ⟨hR, hH, hJ⟩ := hcap r hr
  have href :=
    quarter_reflected_of_moments (by linarith only [hx] : 1 ≤ r ^ 2)
      (quarter_moment_bounds_of_integrals hg.riemann quarter_moment_integral_bounds)
  have hcredit := (mul_le_mul_of_nonneg_left hr.2 hβ0).trans_lt hβ
  have hl := square_principal_of_psi_credit hrlo hcredit hg.riemann hη (hψ r hr)
  dsimp only at hl
  rw [mul_div_assoc, quarter_reflected_scale_eq hr0] at hl
  have hscale : 0 ≤ quarterReflectedScale r := by
    unfold quarterReflectedScale
    have hz := Real.log_nonneg (by linarith only [hx] : 1 ≤ r ^ 2)
    positivity
  have hprod :=
    mul_le_mul
      (show 4 * r + 3 * Real.log (2 * Real.pi) ≤ 4 * b + 3 * (1839 / 1000) by
        linarith only [hr.2, Analysis.log_two_mul_pi_lt])
      hR hscale (by linarith only [hr0, hr.2])
  have hcond :=
    mul_le_mul_of_nonneg_left hL
      (show 0 ≤ 3 / 8 + 2 * quarterReflectedScale r by linarith only [hscale])
  have hshift :=
    mul_le_mul (show 3 / 8 + 2 * quarterReflectedScale r ≤ 3 / 8 + 2 * R by linarith only [hR])
      (mul_le_mul_of_nonneg_right hr.2 (sub_nonneg.mpr hτ)) (mul_nonneg hr0.le (sub_nonneg.mpr hτ))
      (by linarith only [hscale, hR])
  have hy := quarter_shift_log_ge_twelve (by linarith only [hrlo] : 180 ≤ r)
  have hz : 0 ≤ Real.log (r ^ 2) + 21 / 8 := by linarith only [hy]
  have hd : 0 ≤ quarterGammaDensity (Real.log (r ^ 2) + 21 / 8) := by
    rw [quarterGammaDensity, ite_eq_left hz]
    positivity
  have hgamma := hΓ r hr
  refine
    square_uniform_witness_280 hn ho hu hg hrlo (hr.2.trans hb) rfl hx hy (href.trans hH) ∅
      (fun k hk ↦ False.elim (Finset.notMem_empty k hk)) ?_
  simp only [Finset.sum_empty, mul_zero, sub_zero]
  unfold squareCellBudgetWithCredit squareCellBudget at hc
  unfold quarterReflectedScale at hprod hl hcond hshift
  linarith only [hl, hc, hprod, hr.2, hJ, hgamma, hd, hcond, hshift]

/-- Given finite psi and Gamma bounds on a radius band and a scalar budget
at its upper endpoint, square recovery provides a uniform rejecting prime
under GRH whenever the log conductor is at most τ times the radius. -/
public theorem square_radius_of_budget {a b τ η g R H J : ℝ} (ha : 465 / 2 ≤ a) (hb : b ≤ 278)
    (hτ : 2 ≤ τ) (hη : 0 ≤ η) (hψ : ∀ r ∈ Set.Icc a b, r ^ 2 - η * r ≤ Chebyshev.psi (r ^ 2))
    (hΓ : ∀ r ∈ Set.Icc a b, g ≤ quarterGammaFirstCorrection (Real.log (r ^ 2) + 21 / 8))
    (hcap :
      ∀ r ∈ Set.Icc a b,
        quarterReflectedScale r ≤ R ∧
          quarterMomentScale r ≤ H ∧ quarterEulerClosedTailCap (r ^ 2) ≤ J)
    (hc : squareCellBudget τ b η g R H J ≤ (3117 / 400) * (27 / 25) ^ 5) :
    UniformRadiusBound τ a b := by
  apply
    square_radius_of_credit ha (hb.trans (by norm_num only)) (β := 236 / 100000) (by norm_num only)
      (by linarith only [hb]) hτ hη hψ hΓ hcap
  unfold squareCellBudgetWithCredit
  linarith only [hc]

end PseudoPrime.PrimeTestBounds.MillerRabin
