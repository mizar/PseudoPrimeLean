/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleEulerPsi
public import PseudoPrime.Analysis.ExponentialFixedPointConversions
public import PseudoPrime.LLS.PaperStatements.SubgroupKernelComparison
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleDoubleAbel

/-! # Rational row bounds for the finite principal sum -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At a positive cutoff, any finite set of checked prime-power rows and
nonnegative rational lower weights gives a lower bound for the principal sum.
This permits later cells to use tables extending beyond the original prefix. -/
theorem target028_principal_checked_rows {X : ℝ} (hX : 0 < X) (s : Finset ℕ)
    (data : ℕ → RefinedEulerAtom) (w : ℕ → ℚ)
    (hc : ∀ n ∈ s, IsPrimePow n → refinedEulerAtomCheck 24 n (data n) = true)
    (ht : s ⊆ Finset.Ioc 0 ⌊X⌋₊) (hw0 : ∀ n ∈ s, 0 ≤ w n)
    (hw : ∀ n ∈ s, (w n : ℝ) ≤ refinedScaledWeight X n) :
    ((∑ n ∈ s, refinedPsiLower n (data n) * w n : ℚ) : ℝ) ≤
      ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊,
        (refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X n).re := by
  rw [Rat.cast_sum]
  calc
    _ ≤ ∑ n ∈ s, (refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X n).re := by
      apply Finset.sum_le_sum
      intro n hn
      rw [Rat.cast_mul,
        refined_principal_summand_eq hX (Nat.ne_of_gt (Finset.mem_Ioc.mp (ht hn)).1)]
      exact
        mul_le_mul (refined_psi_row_lower (hc n hn)) (hw n hn) (Rat.cast_nonneg.mpr (hw0 n hn))
          ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ _ :=
      Finset.sum_le_sum_of_subset_of_nonneg ht
        (fun n hn _ ↦
          LLS.PaperStatements.MellinKernel.principal_summand_re_nonneg refinedSixPoleKernel hX n)

section

attribute [local irreducible] refinedEulerPrefixSet refinedEulerData

/-- For a positive cutoff, rational lower weights on a subset of the checked
prime-power rows give a rational lower bound for the finite principal sum.
Each row uses the certified logarithm bound, while the omitted summands are
nonnegative. This transfers finite cell certificates to the analytic criterion. -/
theorem target028_principal_rows_lower {X : ℝ} (hX : 0 < X) (s : Finset ℕ) (w : ℕ → ℚ)
    (hs : s ⊆ refinedEulerPrefixSet) (ht : s ⊆ Finset.Ioc 0 ⌊X⌋₊) (hw0 : ∀ n ∈ s, 0 ≤ w n)
    (hw : ∀ n ∈ s, (w n : ℝ) ≤ refinedScaledWeight X n) :
    ((∑ n ∈ s, refinedPsiLower n (refinedEulerData n) * w n : ℚ) : ℝ) ≤
      ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊,
        (refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X n).re := by
  exact
    target028_principal_checked_rows hX s refinedEulerData w
      (fun n hn ↦ refined_euler_prefix_check n (hs hn)) ht hw0 hw

end

end PseudoPrime.PrimeTestBounds.MillerRabin
