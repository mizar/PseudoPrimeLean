/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUniformAnyCutoff
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPsi08Gap
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterFiniteMajorant
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCenteredPsiLower
import PseudoPrime.Analysis.NumericalLogBounds

/-! # Uniform Korselt witnesses from the central analytic gap -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The central gap with a certified credit bounds the closed-tail budget. -/
private theorem uniform_budget_with_credit {η τ r C : ℝ} (hτ : 0 ≤ τ) (hr : 1 ≤ r)
    (hgap : 0 ≤ uniformAnalyticGap η τ r + C) :
    (2 * τ * r) * quarterReflectedScale r + (39 / 1000 : ℝ) * (27 / 25 : ℝ) ^ 2 +
              quarterMomentScale r +
              3 * τ * r / 8 -
            (3117 / 400 : ℝ) * (27 / 25 : ℝ) ^ 5 +
          4 * quarterEulerClosedTailCap (r ^ 2) -
        C ≤
      (27 / 25 : ℝ) ^ 5 * ((24439 / 50000 : ℝ) * r - 7 / 200 - 61 / 250 * η - 351 / (200 * r)) -
        3 * Real.log (2 * Real.pi) * quarterReflectedScale r := by
  have hp : 0 < r := lt_of_lt_of_le (by norm_num only) hr
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ r ^ 2 by nlinarith only [hr])
  have hpos : 0 ≤ quarterReflectedScale r := by
    unfold quarterReflectedScale
    positivity
  have hpi :=
    mul_le_mul_of_nonneg_right Analysis.log_two_mul_pi_lt.le
      (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 3) hpos)
  obtain ⟨hc, hm⟩ :=
    quarter_finite_reflected_upper hr (le_refl (Real.log (r ^ 2)))
      (le_refl ((r ^ 2) ^ (-(27 / 25 : ℝ))))
  have hcond :=
    mul_le_mul_of_nonneg_left hc
      (show 0 ≤ 2 * τ * r + (5517 / 1000 : ℝ) from
        add_nonneg (mul_nonneg (mul_nonneg (by norm_num only) hτ) hp.le) (by norm_num only))
  have he : (r ^ 2) ^ (-(27 / 25 : ℝ)) = r ^ (-(54 / 25 : ℝ)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hp.le]
    norm_num only
  rw [he, Real.log_pow, Nat.cast_ofNat] at hcond hm
  unfold uniformAnalyticGap at hgap
  linarith only [hpi, hcond, hm, hgap]

/-- Under GRH, the central gap augmented by certified Gamma and reflected
terms gives a prime rejecting base through the square of the radius. -/
public theorem uniform_witness_of_credit {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {η τ r C : ℝ} (hη : 0 ≤ η) (hτ : 0 ≤ τ) (hr : 1 ≤ r) (hx : 625 ≤ r ^ 2)
    (hL : Real.log n ≤ τ * r) (hpsi : -(η * r) ≤ Chebyshev.psi (r ^ 2) - r ^ 2) (t : Finset ℕ)
    (ht : ∀ k ∈ t, (k : ℝ) ≤ r ^ 2)
    (hcredit :
      C ≤
        3 * quarterGammaFirstCorrection (Real.log (r ^ 2) + 21 / 8) +
          4 * ∑ k ∈ t, refinedDualWeight (r ^ 2) k)
    (hgap : 0 ≤ uniformAnalyticGap η τ r + C) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ r ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hp : 0 < r := zero_lt_one.trans_le hr
  have hx1 : (1 : ℝ) ≤ r ^ 2 := (by norm_num only : (1 : ℝ) ≤ 625).trans hx
  have hcenter := quarter_combined_of_psi hg.riemann hr (mul_nonneg hη hp.le) hpsi
  have hf : ((61 / 250 : ℝ) * (η * r) + 351 / 200) / r = 61 / 250 * η + 351 / (200 * r) := by
    field_simp [hp.ne']
  rw [hf, div_eq_mul_inv (3 * Real.log (2 * Real.pi) * refinedWeight (1 / r ^ 2)),
    mul_assoc (3 * Real.log (2 * Real.pi)), ← div_eq_mul_inv (refinedWeight (1 / r ^ 2)),
    quarter_reflected_scale_eq hp] at hcenter
  have href :=
    quarter_reflected_of_moments hx1
      (quarter_moment_bounds_of_integrals hg.riemann quarter_moment_integral_bounds)
  have hbudget := uniform_budget_with_credit hτ hr hgap
  have hlog := Real.log_nonneg hx1
  have hs : 0 ≤ quarterReflectedScale r := by
    unfold quarterReflectedScale
    positivity
  have hcond :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by norm_num only : (0 : ℝ) ≤ 2)) hs
  apply quarter_uniform_bounds_any hn ho hu hg hx href hL t ht le_rfl le_rfl
  dsimp only [quarterUniformClosedBudget, quarterReflectedScale,
    quarterMomentScale] at hbudget hcenter hcond ⊢
  linarith only [hbudget, hcenter, hcredit, hcond, hL]

/-- Under GRH, the positive central gap and a Chebyshev lower bound give a
prime rejecting base through the square of any admissible radius. -/
public theorem uniform_witness_of_gap {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {η τ r : ℝ} (hη : 0 ≤ η) (hτ : 0 ≤ τ) (hr : 1 ≤ r) (hx : 625 ≤ r ^ 2) (hL : Real.log n ≤ τ * r)
    (hpsi : -(η * r) ≤ Chebyshev.psi (r ^ 2) - r ^ 2) (hgap : 0 < uniformAnalyticGap η τ r) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ r ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hx1 : (1 : ℝ) ≤ r ^ 2 := (by norm_num only : (1 : ℝ) ≤ 625).trans hx
  have hgamma :=
    quarter_gamma_first_nonneg
      (show (0 : ℝ) ≤ Real.log (r ^ 2) + 21 / 8 by linarith only [Real.log_nonneg hx1])
  exact
    uniform_witness_of_credit hn ho hu hg (C := 0) hη hτ hr hx hL hpsi ∅
      (fun k hk ↦ (Finset.notMem_empty k hk).elim)
      (by
        simpa only [Finset.sum_empty, mul_zero, add_zero] using
          (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 3) hgamma))
      (by simpa only [add_zero] using hgap.le)

end PseudoPrime.PrimeTestBounds.MillerRabin
