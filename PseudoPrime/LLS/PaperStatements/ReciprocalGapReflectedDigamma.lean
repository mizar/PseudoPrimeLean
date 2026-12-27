/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.General.IntegrableComplexSeries
public import PseudoPrime.LLS.PaperStatements.QuadraticDigammaIntegralExchange

/-! # Exact reflected digamma integration between adjustable rational poles -/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements

/-- For positive digamma base and continuous quadratic-decay weight, exchange the
reflected digamma difference with the series of weighted reciprocal differences.
Reflect the existing positive-height exchange through measure-preserving negation.
This retains signs for the left-contour Gamma contribution. -/
theorem quadratic_reflected_digamma_eq_tsum {A b : ℝ} (hb : 0 < b) (W : ℝ → ℂ) (hW : Continuous W)
    (hbound : ∀ t : ℝ, ‖W t‖ ≤ A / (1 + t ^ 2)) :
    (∫ t : ℝ, (Complex.digamma ((b : ℂ) - Complex.I * (t / 2)) - Complex.digamma (b : ℂ)) * W t) =
      ∑' n : ℕ,
        ∫ t : ℝ, (1 / ((b + n : ℝ) : ℂ) - 1 / (((b + n : ℝ) : ℂ) - Complex.I * (t / 2))) * W t := by
  have he :=
    quadratic_digamma_integral_eq_tsum hb (fun t ↦ W (-t)) (hW.comp continuous_neg)
      (fun t ↦ by simpa only [neg_sq] using hbound (-t))
  have hI :=
    MeasureTheory.integral_neg_eq_self
      (fun t : ℝ ↦
        (Complex.digamma ((b : ℂ) + Complex.I * (t / 2)) - Complex.digamma (b : ℂ)) * W (-t))
      MeasureTheory.volume
  simp only [neg_div, Complex.ofReal_neg, mul_neg, neg_neg, ← sub_eq_add_neg] at hI
  rw [hI, he]
  apply tsum_congr
  intro n
  have hn :=
    MeasureTheory.integral_neg_eq_self
      (fun t : ℝ ↦ (1 / ((b + n : ℝ) : ℂ) - 1 / (((b + n : ℝ) : ℂ) + Complex.I * (t / 2))) * W (-t))
      MeasureTheory.volume
  simpa only [neg_div, Complex.ofReal_neg, mul_neg, neg_neg, ← sub_eq_add_neg] using hn.symm

/-- For positive digamma base and continuous quadratic-decay weight, the full weighted
reflected digamma difference is integrable. Reflect the term estimates and use summable
integral norms to prove integrability of the pointwise complex series.
No separate first-moment or convergence premise is imposed on the weight. -/
theorem integrable_quadratic_reflected_digamma {A b : ℝ} (hb : 0 < b) (W : ℝ → ℂ)
    (hW : Continuous W) (hbound : ∀ t : ℝ, ‖W t‖ ≤ A / (1 + t ^ 2)) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦
        (Complex.digamma ((b : ℂ) - Complex.I * (t / 2)) - Complex.digamma (b : ℂ)) * W t) := by
  let V := fun t : ℝ ↦ W (-t)
  let F := fun (n : ℕ) (t : ℝ) ↦
    (1 / ((b + n : ℝ) : ℂ) - 1 / (((b + n : ℝ) : ℂ) - Complex.I * (t / 2))) * W t
  have hV : Continuous V := hW.comp continuous_neg
  have hv (t : ℝ) : ‖V t‖ ≤ A / (1 + t ^ 2) := by simpa only [V, neg_sq] using hbound (-t)
  have hi (n : ℕ) : MeasureTheory.Integrable (F n) := by
    have h :=
      (quadratic_resolvent_integral_bound (add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg n)) V hV
          hv).1.comp_neg
    simpa only [F, V, neg_div, Complex.ofReal_neg, mul_neg, neg_neg, ← sub_eq_add_neg] using h
  have hs0 := (summable_quadratic_resolvent_norm hb V hV hv).mul_left (2 * Real.pi)
  simp only [mul_div_cancel₀ _ (mul_pos (by norm_num only : (0 : ℝ) < 2) Real.pi_pos).ne'] at hs0
  have hs : Summable (fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖) := by
    apply hs0.congr
    intro n
    have he :=
      MeasureTheory.integral_neg_eq_self
        (fun t : ℝ ↦
          ‖(1 / ((b + n : ℝ) : ℂ) - 1 / (((b + n : ℝ) : ℂ) + Complex.I * (t / 2))) * V t‖)
        MeasureTheory.volume
    simpa only [F, V, neg_div, Complex.ofReal_neg, mul_neg, neg_neg, ← sub_eq_add_neg] using he.symm
  have he (t : ℝ) :
    (Complex.digamma ((b : ℂ) - Complex.I * (t / 2)) - Complex.digamma (b : ℂ)) * W t =
      ∑' n : ℕ, F n t := by
    have hr : 0 < ((b : ℂ) - Complex.I * (t / 2)).re := by
      simpa only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, Complex.div_ofNat_im, Complex.ofReal_im, zero_div, mul_zero, sub_zero] using hb
    rw [AnalyticNumberTheory.Gamma.digamma_sub_eq_resolventSeries hr
        (by simpa only [Complex.ofReal_re] using hb),
      ← tsum_mul_right]
    apply tsum_congr
    intro n
    dsimp only [F]
    simp only [Complex.ofReal_add, Complex.ofReal_natCast]
    ring
  exact
    (AnalyticNumberTheory.General.integrable_complex_tsum_of_integral_norm hi hs).congr
      (MeasureTheory.ae_of_all _ (fun t ↦ (he t).symm))

end PseudoPrime.LLS.PaperStatements
