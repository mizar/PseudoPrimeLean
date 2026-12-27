/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.General.FourierExplicitWeights
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # The even test function for the spline zeta comparison -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Reflection and translation identify the integral on the positive
half-line with the integral below the translation parameter. -/
private theorem spline_reflect_Ioi (S : ℝ) (f : ℝ → ℝ) :
    (∫ y in Set.Ioi (0 : ℝ), f (S - y)) = ∫ u in Set.Iio S, f u := by
  have he : (fun y : ℝ ↦ S - y) ⁻¹' Set.Iio S = Set.Ioi 0 := by
    ext y
    change S - y < S ↔ 0 < y
    exact sub_lt_self_iff S
  have hpres := MeasureTheory.volume.measurePreserving_sub_left S
  have hemb : MeasurableEmbedding (fun y : ℝ ↦ S - y) := (Homeomorph.subLeft S).measurableEmbedding
  have h := hpres.setIntegral_preimage_emb hemb f (Set.Iio S)
  rwa [he] at h

/-- At the zeta pole frequency, an even continuous test of compact support
has Fourier–Laplace value given by its two half-line exponential integrals. -/
theorem even_compact_fourier_pole (G : ℝ → ℝ) (hG : Continuous G) (hcompact : HasCompactSupport G)
    (heven : Function.Even G) :
    AnalyticNumberTheory.General.fourierLaplace (fun y ↦ (G y : ℂ))
        (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ)) =
      (((∫ y in Set.Ioi (0 : ℝ), G y * Real.exp (y / 2)) +
            ∫ y in Set.Ioi (0 : ℝ), G y * Real.exp (-y / 2) :
          ℝ) :
        ℂ) := by
  let f (y : ℝ) := G y * Real.exp (y / 2)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have he :
    AnalyticNumberTheory.General.fourierLaplace (fun y ↦ (G y : ℂ))
        (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ)) =
      ((∫ y : ℝ, f y : ℝ) : ℂ) := by
    rw [AnalyticNumberTheory.General.fourierLaplace, ← integral_complex_ofReal]
    apply MeasureTheory.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    have hexp :
      -(2 * Real.pi : ℂ) * Complex.I * (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ)) * y =
        ((y / 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
      have h₁ : (4 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num only) hpi
      apply (eq_div_iff (show (2 : ℂ) ≠ 0 by norm_num only)).2
      rw [div_eq_mul_inv, one_mul]
      calc
        _ = -(Complex.I * Complex.I) * (4 * (Real.pi : ℂ) * (4 * (Real.pi : ℂ))⁻¹) * y := by ring
        _ = _ := by rw [Complex.I_mul_I, neg_neg, mul_inv_cancel₀ h₁, one_mul, one_mul]
    change
      Complex.exp
            (-(2 * Real.pi : ℂ) * Complex.I * (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ)) * y) *
          _ =
        (f y : ℂ)
    rw [hexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul, mul_comm (Real.exp (y / 2))]
  rw [he]
  congr 1
  have hf : MeasureTheory.Integrable f :=
    ((hG).mul
          (Real.continuous_exp.comp (continuous_id.div_const 2))).integrable_of_hasCompactSupport
      (hcompact).mul_right
  have hsplit := MeasureTheory.integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hf
  have hneg := integral_comp_neg_Ioi 0 f
  rw [neg_zero] at hneg
  rw [Set.compl_Ioi, ← hneg] at hsplit
  have hreflect : (fun y : ℝ ↦ f (-y)) = (fun y ↦ G y * Real.exp (-y / 2)) := by
    funext y
    dsimp only [f]
    rw [heven]
  rw [hreflect] at hsplit
  exact hsplit.symm

end PseudoPrime.PrimeTestBounds.MillerRabin
