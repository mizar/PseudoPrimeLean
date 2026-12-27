/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterKernel644
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterAbel570
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Exact principal sums for the section 122 kernel -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At positive scale and argument the physical weight is smooth to every
finite order. The square root and the logarithm have nonzero arguments,
as required for partial summation and the limiting integral. -/
theorem quarter_weight_smooth_644 (n : ℕ) {X t : ℝ} (hX : 0 < X) (ht : 0 < t) :
    ContDiffAt ℝ n (quarterWeight644 X) t := by
  unfold quarterWeight644
  dsimp only
  apply quarter_profile_smooth n ht
  fun_prop (disch :=
    first
    | exact div_ne_zero ht.ne' hX.ne'
    | exact hX.ne')

/-- Terms beyond X exp(2687/1000) vanish, so the full real principal series is a finite sum. -/
theorem quarter_principal_finite_644 {X : ℝ} (hX : 0 < X) :
    (∑' n : ℕ, (quarterKernel644.summand (1 : DirichletCharacter ℂ 1) X n).re) =
      ∑ n ∈ Finset.Ioc 0 ⌊X * Real.exp (2687 / 1000)⌋₊,
        (quarterKernel644.summand (1 : DirichletCharacter ℂ 1) X n).re := by
  apply tsum_eq_sum
  intro n hn
  by_cases hn0 : n = 0
  · subst n
    simp only [LLS.PaperStatements.MellinKernel.summand, ite_true, Complex.zero_re]
  have hcut : ⌊X * Real.exp (2687 / 1000)⌋₊ < n := by
    by_contra h
    exact hn (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn0, le_of_not_gt h⟩)
  have hi : Real.exp (2687 / 1000) < (n : ℝ) / X :=
    (lt_div_iff₀ hX).mpr ((mul_comm _ X).trans_lt (Nat.lt_of_floor_lt hcut))
  have hp := (Real.exp_pos _).trans hi
  have hlog := Real.log_lt_log (Real.exp_pos _) hi
  rw [Real.log_exp] at hlog
  rw [LLS.PaperStatements.MellinKernel.summand, ite_eq_right hn0, quarterKernel644,
    LLS.PaperStatements.rationalPole_transform _ _ _ _ hp, Analysis.rationalPoleProfile,
    ite_eq_right (fun h ↦ (not_lt_of_ge h.2) (by linarith only [hlog]))]
  simp only [Complex.ofReal_zero, mul_zero, Complex.zero_re]

end PseudoPrime.PrimeTestBounds.MillerRabin
