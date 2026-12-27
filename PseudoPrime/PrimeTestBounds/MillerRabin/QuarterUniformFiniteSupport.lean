/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUniformFromBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleFullPrincipal

/-! # Finite-support principal bounds for uniform triple cells -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At positive scale, the complex principal series has exactly the finite
support cutoff. Absolute convergence permits taking real parts termwise. -/
theorem quarter_principal_support {X : ℝ} (hX : 0 < X) :
    (∑' k : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X k).re =
      ∑ k ∈ Finset.Ioc 0 ⌊X * Real.exp (21 / 8 : ℝ)⌋₊,
        (refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X k).re := by
  have hs :=
    LLS.PaperStatements.MellinKernel.summable_summand refinedSixPoleKernel
      (1 : DirichletCharacter ℂ 1) hX
  change Complex.reCLM (∑' k : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X k) = _
  rw [Complex.reCLM.map_tsum hs]
  exact refined_principal_sum_finite hX

/-- The support endpoint of the sixth-pole kernel is below fourteen.
A rational Taylor envelope certifies the exponential comparison. -/
theorem quarter_kernel_support_le_fourteen : Real.exp (21 / 8 : ℝ) ≤ 14 := by
  have ht :=
    Analysis.exp_le_taylor_add_two_next (x := (21 / 8 : ℝ)) (n := 16) (by norm_num only)
      (by norm_num only)
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one] at ht
  linarith only [ht]

/-- The full principal sum is bounded by its finite sum through `14 * X`.
The kernel vanishes beyond its support and the additional summands are nonnegative. -/
theorem quarter_principal_support_upper {X : ℝ} (hX : 0 < X) :
    (∑' k : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X k).re ≤
      ∑ k ∈ Finset.Ioc 0 ⌊14 * X⌋₊,
        (refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X k).re := by
  rw [quarter_principal_support hX]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    have hk' := Finset.mem_Ioc.mp hk
    apply Finset.mem_Ioc.mpr
    refine ⟨hk'.1, hk'.2.trans ?_⟩
    apply Nat.floor_mono
    nlinarith only [quarter_kernel_support_le_fourteen, hX]
  · intro k hk hnot
    exact LLS.PaperStatements.MellinKernel.principal_summand_re_nonneg refinedSixPoleKernel hX k

end PseudoPrime.PrimeTestBounds.MillerRabin
