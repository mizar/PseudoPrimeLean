/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.CharacterFullTriviality
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.FinerLLSConstants
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.ReciprocalAmbientTriviality

/-! # Full-prime endpoint separation with no arithmetic exclusion losses -/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements

open AnalyticNumberTheory.Arithmetic in
/-- At nonnegative Y, triviality at every prime through Y identifies the real
reciprocal character sum with the unsigned sum. Apply the generic weighted
Mangoldt identity to reciprocal factors. This supplies a loss-free mass input. -/
theorem reciprocalSum_re_eq_of_full_prime_trivial {q : ℕ} (χ : DirichletCharacter ℂ q) {Y : ℝ}
    (hY : 0 ≤ Y) (ht : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Y → χ p = 1) :
    (characterReciprocalWeightedSum Y χ).re = reciprocalWeightedMangoldtSum Y := by
  have hs :=
    AnalyticNumberTheory.Arithmetic.weighted_sum_re_eq_of_full_prime_trivial χ ht
      (Finset.Ioc 0 ⌊Y⌋₊)
      (fun n hn ↦ (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans (Nat.floor_le hY))
      (reciprocalMangoldtFactor Y)
  simp only [mul_assoc, mangoldt_mul_reciprocalMangoldtFactor] at hs
  unfold characterReciprocalWeightedSum characterReciprocalWeightedTerm
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  calc
    _ = ∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, (χ n).re * reciprocalWeightedMangoldtTerm Y n := by
      apply Finset.sum_congr rfl
      intro n _
      ring
    _ = reciprocalWeightedMangoldtSum Y := hs

end PseudoPrime.LLS.PaperStatements
