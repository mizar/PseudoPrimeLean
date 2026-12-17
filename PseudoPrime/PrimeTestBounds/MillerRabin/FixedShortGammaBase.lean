/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Gamma.GammaNodeRationalCertificate

/-! # Two-sided central digamma constant for FixedShort -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

-- The reciprocal prefix at 5/4 contains 2560 rational terms.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
-- The kernel also evaluates the logarithm Taylor bounds at 2561.25.
private theorem grid_digamma_check :
    AnalyticNumberTheory.Gamma.rationalDigammaIntervalCheck (5 / 4) 2560 11 24
        (-227453545 / 1000000000) (-227453517 / 1000000000) =
      true := by
  decide +kernel

/-- The digamma recurrence at 1/4 and the checked interval at 5/4
bound the central gamma constant for either sign of the test at zero. -/
theorem grid_gamma_baseline :
    (Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log Real.pi ∈
      Set.Icc (-5.37218344) (-5.37218340) := by
  let s : ℂ := ((1 / 4 : ℝ) : ℂ)
  have hs : 0 < s.re := by norm_num only [s, Complex.ofReal_re]
  have he :=
    congrArg Complex.re
      (Complex.digamma_apply_add_one s (AnalyticNumberTheory.Gamma.not_neg_nat_of_re_pos hs))
  have hs' : s + 1 = ((5 / 4 : ℚ) : ℂ) := by
    simp only [s, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Rat.cast_div,
      Rat.cast_ofNat]
    ring
  have hi : (s⁻¹).re = 4 := by
    rw [show s = ((1 / 4 : ℝ) : ℂ) from rfl, ← Complex.ofReal_inv, Complex.ofReal_re]
    norm_num only
  rw [hs', Complex.add_re, hi] at he
  have hψ := AnalyticNumberTheory.Gamma.rationalDigammaIntervalCheck_sound grid_digamma_check
  have hπ := AnalyticNumberTheory.Gamma.gamma_log_pi_bounds
  norm_num only [Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at hψ hπ
  change (Complex.digamma s).re - Real.log Real.pi ∈ _
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at he
  constructor
  · linarith only [he, hψ.1, hπ.2]
  · linarith only [he, hψ.2, hπ.1]

end PseudoPrime.PrimeTestBounds.MillerRabin
