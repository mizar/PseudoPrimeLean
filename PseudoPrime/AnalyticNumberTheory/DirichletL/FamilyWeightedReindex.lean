/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletL.CenteredHadamard
public import PseudoPrime.AnalyticNumberTheory.DirichletL.ZeroCounting

/-! # Weighted sums of zero occurrences for a single character -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletL

/-- For a nonprincipal character and a closed rectangle, summing any real weight
over multiplicity occurrences equals the divisor-weighted sum over distinct zeros.
Expand the finite sigma and identify divisor and analytic order. This preserves
multiplicity in weighted analytic family estimates. -/
theorem sum_zeroOccurrences_eq_divisor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1)
    (z w : ℂ) (f : ℂ → ℝ) :
    ∑ o ∈ completedZeroMultiplicityOccurrences χ hne z w, f o.1 =
      ∑ ρ ∈ completedZerosInRectangle χ hne z w,
        (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) * f ρ := by
  rw [completedZeroMultiplicityOccurrences, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [completed_divisor_eq_orderNat hne, Int.cast_natCast]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end PseudoPrime.AnalyticNumberTheory.DirichletL
