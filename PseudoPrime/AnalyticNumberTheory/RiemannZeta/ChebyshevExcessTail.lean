/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevExcess
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single weighted tail for the pointwise Chebyshev error -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For the desired rate Q in log coordinates and threshold C, test
the absolute unit secant at v against C times Q at the squared right
endpoint. Divide the positive excess by the square of the same rate.
Integrability will only be required where the rate is strictly positive. -/
noncomputable def psiExcessDensity (Q : ℝ → ℝ) (C v : ℝ) : ℝ :=
  let q := Q (Real.log ((v + 1) ^ 2))
  max (|psiSquareSecant 1 v| - C * q) 0 / q ^ 2

/-- Given a rate Q, threshold C and lower endpoint a, the correction
to the coefficient is the square root of 211 over 50 times the
integral above a. All transfer statements require integrability of
the density on that ray. -/
noncomputable def psiExcessTail (Q : ℝ → ℝ) (C a : ℝ) : ℝ :=
  Real.sqrt (211 / 50 * ∫ v : ℝ in Set.Ici a, psiExcessDensity Q C v)

/-- Every density value is nonnegative by the positive part and
the squared denominator. This allows extension of the integration
range without assigning signs to the original Chebyshev errors. -/
theorem psiExcessDensity_nonneg (Q : ℝ → ℝ) (C v : ℝ) : 0 ≤ psiExcessDensity Q C v := by
  exact div_nonneg (le_max_right _ _) (sq_nonneg _)

/-- If the rate at a right endpoint is positive and at most V,
the excess over the larger threshold C V is bounded by V squared
times the density, provided C is nonnegative. Compare thresholds
before dividing by the smaller positive square. -/
private theorem psi_excess_density_le {Q : ℝ → ℝ} {C v V : ℝ} (hc : 0 ≤ C)
    (hv : 0 < Q (Real.log ((v + 1) ^ 2)) ∧ Q (Real.log ((v + 1) ^ 2)) ≤ V) :
    max (|psiSquareSecant 1 v| - C * V) 0 ≤ V ^ 2 * psiExcessDensity Q C v := by
  have hs := pow_le_pow_left₀ hv.1.le hv.2 2
  have he := mul_le_mul_of_nonneg_right hs (psiExcessDensity_nonneg Q C v)
  refine le_trans ?_ he
  rw [psiExcessDensity, mul_div_cancel₀ _ (pow_pos hv.1 2).ne']
  exact max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_left hv.2 hc) _) le_rfl

/-- For a positive lower endpoint a and an upper bound V on the
positive endpoint rates from a to b, the unweighted excess at C V
is at most V squared times the density integral over the ray.
Integrability is explicit, even when the integral happens to be zero. -/
theorem psiSquareExcess_le_tail {Q : ℝ → ℝ} {C V a b : ℝ} (ha : 0 < a) (hc : 0 ≤ C)
    (hv : ∀ v ∈ Set.Icc a b, 0 < Q (Real.log ((v + 1) ^ 2)) ∧ Q (Real.log ((v + 1) ^ 2)) ≤ V)
    (hi : MeasureTheory.IntegrableOn (psiExcessDensity Q C) (Set.Ici a)) :
    psiSquareExcess a b 1 (C * V) ≤ V ^ 2 * ∫ v : ℝ in Set.Ici a, psiExcessDensity Q C v := by
  have hs : Set.Icc a b ⊆ Set.Ici a := fun _ ht => ht.1
  have hj :
    MeasureTheory.Integrable (psiExcessDensity Q C) (MeasureTheory.volume.restrict (Set.Icc a b)) :=
    hi.mono_set hs
  have hh :=
    MeasureTheory.setIntegral_mono_on (psiSquareExcess_integrable ha zero_lt_one b (C * V))
      (hj.const_mul (V ^ 2)) measurableSet_Icc (fun v ht => psi_excess_density_le hc (hv v ht))
  rw [MeasureTheory.integral_const_mul] at hh
  have he :=
    MeasureTheory.setIntegral_mono_set hi
      (Filter.Eventually.of_forall (psiExcessDensity_nonneg Q C))
      (Filter.Eventually.of_forall fun _ ht => hs ht)
  exact hh.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))

/-- At every u at least four, bound the normalized error at u squared
by 211 over 200 plus V times C and the tail correction. Use a positive
endpoint rate at most V on the indicated interval and an integrable
density on the ray from u over four. The proof needs no zero hypothesis. -/
theorem psi_error_excess_tail {Q : ℝ → ℝ} {C u V : ℝ} (hu : 4 ≤ u) (hc : 0 ≤ C) (hV : 0 ≤ V)
    (hv :
      ∀ v ∈ Set.Icc (u / 4) (3 * u / 2),
        0 < Q (Real.log ((v + 1) ^ 2)) ∧ Q (Real.log ((v + 1) ^ 2)) ≤ V)
    (hi : MeasureTheory.IntegrableOn (psiExcessDensity Q C) (Set.Ici (u / 4))) :
    |Chebyshev.psi (u ^ 2) - u ^ 2| / Real.sqrt (u ^ 2) ≤
      211 / 200 + (C + psiExcessTail Q C (u / 4)) * V := by
  have hu0 : 0 < u := by linarith only [hu]
  have hw : 1 ≤ u / 4 := by linarith only [hu]
  have he := psi_error_square_excess hu0 zero_lt_one hw (mul_nonneg hc hV)
  have ht := psiSquareExcess_le_tail (zero_lt_one.trans_le hw) hc hv hi
  have hs :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht (by norm_num only : (0 : ℝ) ≤ 211 / 50))
  rw [mul_left_comm (211 / 50) (V ^ 2), Real.sqrt_mul (sq_nonneg V), Real.sqrt_sq hV] at hs
  rw [psiExcessTail]
  linarith only [hs, he]

/-- A nondecreasing rate on the logarithms of squared endpoints,
together with a pointwise normalized error estimate at coefficient C,
makes the density vanish for every unit interval contained in the
given ray. Both ends of the interval are allowed to be jumps. -/
theorem psiExcessDensity_zero {Q : ℝ → ℝ} {C a v : ℝ} (ha : 0 < a) (hc : 0 ≤ C) (hv : a ≤ v)
    (hm : MonotoneOn (fun u : ℝ => Q (Real.log (u ^ 2))) (Set.Ici a))
    (he : ∀ t ≥ a, |psiSquareSlope t| ≤ C * Q (Real.log (t ^ 2))) : psiExcessDensity Q C v = 0 := by
  have hq : |psiSquareSecant 1 v| ≤ C * Q (Real.log ((v + 1) ^ 2)) := by
    apply psiSquareSecant_le (ha.trans_le hv) zero_lt_one
    intro t ht
    have ht0 := hv.trans ht.1
    exact (he t ht0).trans (mul_le_mul_of_nonneg_left (hm ht0 (ht0.trans ht.2) ht.2) hc)
  simp only [psiExcessDensity, max_eq_right (sub_nonpos.mpr hq), zero_div]

/-- Given a nonnegative coefficient, a pointwise error bound and a
nondecreasing rate on the indicated ray, the secant density there
is integrable because it vanishes identically. This is the necessary
condition paired with the pointwise estimate from the tail. -/
theorem psiExcessDensity_integrable {Q : ℝ → ℝ} {C a : ℝ} (ha : 0 < a) (hc : 0 ≤ C)
    (hm : MonotoneOn (fun u : ℝ => Q (Real.log (u ^ 2))) (Set.Ici a))
    (he : ∀ t ≥ a, |psiSquareSlope t| ≤ C * Q (Real.log (t ^ 2))) :
    MeasureTheory.IntegrableOn (psiExcessDensity Q C) (Set.Ici a) := by
  exact
    MeasureTheory.integrableOn_zero.congr_fun
      (fun _ hv => (psiExcessDensity_zero ha hc hv hm he).symm) measurableSet_Ici

/-- For a density integrable from a onward, every sufficiently large
x gives an integrable tail starting at sqrt x over four. The coefficient
correction along these tails tends to zero by convergence of the integral.
The first conclusion rules out using a divergent integral as zero. -/
theorem psiExcessTail_limit {Q : ℝ → ℝ} {C a : ℝ}
    (hi : MeasureTheory.IntegrableOn (psiExcessDensity Q C) (Set.Ici a)) :
    (∀ᶠ x : ℝ in Filter.atTop,
        MeasureTheory.IntegrableOn (psiExcessDensity Q C) (Set.Ici (Real.sqrt x / 4))) ∧
      Filter.Tendsto (fun x : ℝ => psiExcessTail Q C (Real.sqrt x / 4)) Filter.atTop (nhds 0) := by
  have ht := Real.tendsto_sqrt_atTop.atTop_div_const (by norm_num only : (0 : ℝ) < 4)
  refine ⟨?_, ?_⟩
  · filter_upwards [ht.eventually (Filter.eventually_ge_atTop a)] with x hx
    exact hi.mono_set (Set.Ici_subset_Ici.mpr hx)
  have h :=
    MeasureTheory.tendsto_integral_Ici_zero (f := psiExcessDensity Q C) (μ := MeasureTheory.volume)
      ht
  simpa only [psiExcessTail, mul_zero, Real.sqrt_zero] using (h.const_mul (211 / 50)).sqrt

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
