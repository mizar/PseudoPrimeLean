/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.MangoldtDirichletBounds
public import PseudoPrime.AnalyticNumberTheory.DirichletL.Basic

/-!
# Euler error bounds for shifted Poisson zero tests

Extend Euler-ratio estimates to every height and retain exact Gamma contributions
when combining shifted Poisson centers with signed finite coefficients.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletL

/-- For every character, positive r and real height, the ordinary logarithmic
derivative at 1+r+it obeys the explicit Euler-ratio bound. Dominate its twisted
Mangoldt series by the untwisted series. This extends the real-axis error budget
to shifted Poisson centers without imposing RH. -/
theorem norm_L_logDeriv_le_euler_ratio {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {r : ℝ}
    (hr : 0 < r) (t : ℝ) :
    ‖logDeriv χ.LFunction (((1 + r : ℝ) : ℂ) + t * Complex.I)‖ ≤
      (r⁻¹ ^ 2 + (r + 1)⁻¹) / (1 + (2 : ℝ) ^ (-r) / r) := by
  have hs : 1 < 1 + r := by linarith only [hr]
  have hn := norm_logDeriv_L_le_mangoldt_tsum χ hs t
  simp only [neg_div, norm_neg] at hn
  exact hn.trans (Arithmetic.tsum_vonMangoldt_le_euler_ratio hr)

end PseudoPrime.AnalyticNumberTheory.DirichletL
