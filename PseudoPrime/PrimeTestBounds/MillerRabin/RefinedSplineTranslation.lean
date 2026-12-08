/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineConvolution
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineHatConvolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Translation of the weighted spline mass -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Weighted mass after translating the kernel by `e`. The negative side
uses the three-character lower clip, and the positive side uses the
unclipped kernel. The integration endpoints move with the kernel. -/
noncomputable def splineTranslatedMass (F : ℝ → ℝ) (a b e : ℝ) : ℝ :=
  (∫ u in a + e..0, Real.exp (-u / 2) * splineLowerControl (F (u - e))) +
    ∫ u in (0 : ℝ)..b + e, Real.exp (-u / 2) * F (u - e)

/-- Translation factors the exponential weight and moves the sign boundary
from zero to `-e`. The only correction is the transition integral across
that boundary. -/
theorem spline_translated_mass_eq {F : ℝ → ℝ} (hF : Continuous F) (a b e : ℝ) :
    splineTranslatedMass F a b e =
      Real.exp (-e / 2) *
        (splineTranslatedMass F a b 0 +
          ∫ u in -e..0, Real.exp (-u / 2) * (F u - splineLowerControl (F u))) := by
  let f (u : ℝ) := Real.exp (-u / 2) * F u
  let g (u : ℝ) := Real.exp (-u / 2) * splineLowerControl (F u)
  have hf : Continuous f := by
    unfold f; fun_prop
  have hg : Continuous g := by
    simp only [g, splineLowerControl]; fun_prop
  have he (u : ℝ) : Real.exp (-u / 2) = Real.exp (-e / 2) * Real.exp (-(u - e) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hl :
    (∫ u in a + e..0, Real.exp (-u / 2) * splineLowerControl (F (u - e))) =
      Real.exp (-e / 2) * ∫ u in a..-e, g u := by
    calc
      _ = ∫ u in a + e..0, Real.exp (-e / 2) * g (u - e) := by
        apply intervalIntegral.integral_congr
        intro u _
        dsimp only [g]
        rw [he, mul_assoc]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul]
        simp only [sub_eq_add_neg, intervalIntegral.integral_comp_add_right, zero_add,
          add_neg_cancel_right]
  have hr :
    (∫ u in (0 : ℝ)..b + e, Real.exp (-u / 2) * F (u - e)) =
      Real.exp (-e / 2) * ∫ u in -e..b, f u := by
    calc
      _ = ∫ u in (0 : ℝ)..b + e, Real.exp (-e / 2) * f (u - e) := by
        apply intervalIntegral.integral_congr
        intro u _
        dsimp only [f]
        rw [he, mul_assoc]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul]
        simp only [sub_eq_add_neg, intervalIntegral.integral_comp_add_right, zero_add,
          add_neg_cancel_right]
  have hc :
    (∫ u in -e..0, Real.exp (-u / 2) * (F u - splineLowerControl (F u))) =
      (∫ u in -e..0, f u) - ∫ u in -e..0, g u := by
    simpa only [f, g, mul_sub] using
      intervalIntegral.integral_sub (hf.intervalIntegrable (-e) 0) (hg.intervalIntegrable (-e) 0)
  unfold splineTranslatedMass
  rw [hl, hr, hc, ← mul_add]
  simp only [add_zero, sub_zero]
  change
    _ =
      Real.exp (-e / 2) *
        ((∫ u in a..0, g u) + (∫ u in (0 : ℝ)..b, f u) + ((∫ u in -e..0, f u) - ∫ u in -e..0, g u))
  rw [←
    intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable a (-e))
      (hg.intervalIntegrable (-e) 0)]
  rw [←
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-e) 0)
      (hf.intervalIntegrable 0 b)]
  congr 1
  ring

/-- A nonnegative affine lower bound on the transition interval gives a
cubic correction to the translated mass. Retaining the linear term of
the exponential weight is needed for the numerical tail comparison. -/
theorem spline_translated_mass_lower {F : ℝ → ℝ} (hF : Continuous F) (a b : ℝ) {e A B : ℝ}
    (he : 0 ≤ e) (hB : 0 ≤ B) (hA : B * e ≤ A) (hline : ∀ u ∈ Set.Icc (-e) 0, A + B * u ≤ F u) :
    Real.exp (-e / 2) *
        (splineTranslatedMass F a b 0 +
          (4 * A * e - 2 * B * e ^ 2 + A * e ^ 2 - (2 / 3) * B * e ^ 3) / 3) ≤
      splineTranslatedMass F a b e := by
  rw [spline_translated_mass_eq hF a b e]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply add_le_add_right
  let f (u : ℝ) := (1 - u / 2) * (4 / 3 * (A + B * u))
  let g (u : ℝ) := Real.exp (-u / 2) * (F u - splineLowerControl (F u))
  have hf : Continuous f := by
    dsimp only [f]; fun_prop
  have hg : Continuous g := by
    simp only [g, splineLowerControl]; fun_prop
  have h :=
    intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (neg_nonpos.mpr he)
      (hf.intervalIntegrable (-e) 0) (hg.intervalIntegrable (-e) 0)
      (show ∀ u ∈ Set.Icc (-e) 0, f u ≤ g u from fun u hu ↦ by
        have hAu : 0 ≤ A + B * u := by
          have hBu := mul_le_mul_of_nonneg_left hu.1 hB
          linarith only [hBu, hA]
        have hFu := hAu.trans (hline u hu)
        have hclip : splineLowerControl (F u) = -F u / 3 := by
          rw [splineLowerControl, min_eq_right (by linarith only [hFu])]
        have hw : 1 - u / 2 ≤ Real.exp (-u / 2) := by
          convert Real.add_one_le_exp (-u / 2) using 1
          ring
        have hw₀ : 0 ≤ 1 - u / 2 := by linarith only [hu.2]
        dsimp only [f, g]
        rw [hclip, show F u - -F u / 3 = 4 / 3 * F u by ring]
        exact
          mul_le_mul hw (mul_le_mul_of_nonneg_left (hline u hu) (by norm_num only))
            (mul_nonneg (by norm_num only) hAu) (Real.exp_pos _).le)
  have hval :
    (∫ u in -e..0, f u) = (4 * A * e - 2 * B * e ^ 2 + A * e ^ 2 - (2 / 3) * B * e ^ 3) / 3 := by
    let P (u : ℝ) := 4 / 3 * (A * u + (B - A / 2) * u ^ 2 / 2 - B * u ^ 3 / 6)
    have hP (u : ℝ) : HasDerivAt P (f u) u := by
      have h₁ : HasDerivAt (fun x : ℝ ↦ x) 1 u := hasDerivAt_id u
      have h₂ := ((h₁.pow 2).const_mul (B - A / 2)).div_const 2
      have h₃ := ((h₁.pow 3).const_mul B).div_const 6
      convert (((h₁.const_mul A).add h₂).sub h₃).const_mul (4 / 3 : ℝ) using 1
      dsimp only [f]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hP u)
        (hf.intervalIntegrable (-e) 0)]
    dsimp only [P]
    ring
  exact hval ▸ h

/-- Three consecutive control differences bound the decrease from the right
endpoint of a Bernstein cubic. The estimate holds on the entire cell. -/
private theorem cubic_endpoint_lower (a b c d M s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (hab : 3 * (b - a) ≤ M) (hbc : 3 * (c - b) ≤ M) (hcd : 3 * (d - c) ≤ M) :
    d - M * (1 - s) ≤ cubicBernstein a b c d s := by
  have hs : 0 ≤ 1 - s := sub_nonneg.mpr hs₁
  have h₁ :=
    mul_le_mul_of_nonneg_left (show d - a ≤ M by linarith only [hab, hbc, hcd]) (pow_nonneg hs 3)
  have h₂ :=
    mul_le_mul_of_nonneg_left (show d - b ≤ 2 * M / 3 by linarith only [hbc, hcd])
      (mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 3) hs₀) (sq_nonneg (1 - s)))
  have h₃ :=
    mul_le_mul_of_nonneg_left (show d - c ≤ M / 3 by linarith only [hcd])
      (mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 3) (sq_nonneg s)) hs)
  rw [cubicBernstein]
  nlinarith only [h₁, h₂, h₃]

/-- The actual refined self-convolution is continuous, since its exact
coefficient formula is a finite linear combination of translated cubics. -/
theorem continuous_refined_self_convolution :
    Continuous (fun u : ℝ ↦ ∫ v : ℝ, refinedSplineLinear v * refinedSplineLinear (u - v)) := by
  simp only [integral_refined_spline_coeff]
  apply Continuous.div_const
  apply continuous_finsetSum
  intro k _
  apply Continuous.const_mul
  unfold splineGridCubic
  fun_prop

/-- The cell ending at zero controls the translated mass of the actual
refined kernel. With a shift of at most one grid cell, upper bounds on
the three consecutive control differences give the affine lower bound
needed in the transition integral. -/
theorem refined_translated_mass_lower {e M : ℝ} (he : 0 ≤ e) (hcell : e ≤ 1 / 10240) (hM : 0 ≤ M) :
    let (a, b, c, d) := refinedSplineControls 66559
    let F (u : ℝ) := ∫ v : ℝ, refinedSplineLinear v * refinedSplineLinear (u - v)
    let q : ℝ := 6 * 10240 * (10 ^ 15) ^ 2
    let A := (d : ℝ) / q
    let B := 10240 * M / q
    3 * ((b : ℝ) - a) ≤ M →
      3 * ((c : ℝ) - b) ≤ M →
      3 * ((d : ℝ) - c) ≤ M →
      B * e ≤ A →
      Real.exp (-e / 2) *
          (splineTranslatedMass F (-13 / 2) 50 0 +
            (4 * A * e - 2 * B * e ^ 2 + A * e ^ 2 - (2 / 3) * B * e ^ 3) / 3) ≤
        splineTranslatedMass F (-13 / 2) 50 e := by
  rcases hc : refinedSplineControls 66559 with ⟨a, b, c, d⟩
  dsimp only
  intro hab hbc hcd hA
  let q : ℝ := 6 * 10240 * (10 ^ 15) ^ 2
  have hq : 0 < q := by norm_num only [q]
  refine
    spline_translated_mass_lower continuous_refined_self_convolution _ _ he
      (div_nonneg (mul_nonneg (by norm_num only) hM) hq.le) hA ?_
  intro u hu
  let s : ℝ := 1 + 10240 * u
  have hs₀ : 0 ≤ s := by
    dsimp only [s]; linarith only [hu.1, hcell]
  have hs₁ : s ≤ 1 := by
    dsimp only [s]; linarith only [hu.2]
  have h := integral_refined_spline_cell (by decide : 66559 < 578560) hs₀ hs₁
  rw [hc] at h
  dsimp only at h
  have hx : (((66559 : ℕ) : ℝ) + s) / 10240 - 13 / 2 = u := by
    dsimp only [s]
    norm_num only [Nat.cast_ofNat]
    ring
  rw [hx] at h
  rw [h]
  have hb := div_le_div_of_nonneg_right (cubic_endpoint_lower a b c d M s hs₀ hs₁ hab hbc hcd) hq.le
  convert hb using 1
  dsimp only [s, q]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
