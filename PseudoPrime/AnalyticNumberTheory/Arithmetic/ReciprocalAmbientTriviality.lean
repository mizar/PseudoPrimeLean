/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.CharacterAmbientTriviality
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.WeightedMangoldt

/-! # Reciprocal weighted sums with exact additional nonunit losses -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- Mangoldt-free reciprocal weight n^(-1)(1-n/Y), with totalized real division.
It is nonnegative for 0<=n<=Y and Y>0. Multiplication by Lambda gives the standard
reciprocal summand; this permits ambient-exclusion arithmetic comparisons. -/
noncomputable def reciprocalMangoldtFactor (Y : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * (1 - n / Y)

/-- For all real Y and natural n, multiplying the reciprocal factor by Lambda(n)
gives the standard reciprocal term. Rearrange totalized division without cancellation.
This identifies the generic weighted arithmetic sum with the explicit formula sum. -/
theorem mangoldt_mul_reciprocalMangoldtFactor (Y : ℝ) (n : ℕ) :
    ArithmeticFunction.vonMangoldt n * reciprocalMangoldtFactor Y n =
      reciprocalWeightedMangoldtTerm Y n := by
  unfold reciprocalMangoldtFactor reciprocalWeightedMangoldtTerm
  simp only [div_eq_mul_inv]
  ring

end PseudoPrime.AnalyticNumberTheory.Arithmetic
