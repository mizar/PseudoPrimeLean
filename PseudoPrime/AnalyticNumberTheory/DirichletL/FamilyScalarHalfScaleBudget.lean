/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletL.HalfScaleBudgetMonotonicity
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.CharacterFamilyCardinality
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.BoundedPrimitiveLabels

/-! # Remainder and correction bounds at a common level -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletL

open Classical in
/-- For a finite character family at bounded nonzero level and scale at least two,
nonnegative budget constants bound the primitive remainder sum by the level times
one remainder at that level. Each primitive conductor is smaller, and the image
has cardinality at most the original level. This removes dependent labels from
the remainder that must be absorbed uniformly. -/
theorem primitiveRemainders_level_bound {q Q H : ℕ} [NeZero q] (hq : q ≤ Q)
    (S : Finset (DirichletCharacter ℂ q)) {x σ C K T : ℝ} (hx : 2 ≤ x) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hT : 0 ≤ T) :
    (∑ p ∈ S.image (Arithmetic.boundedPrimitiveCharacterLabel hq),
        primitiveHalfScaleRemainderBudget (p.1.val + 1) x σ H C K T) ≤
      (q : ℝ) * primitiveHalfScaleRemainderBudget q x σ H C K T := by
  have hs :
    (∑ p ∈ S.image (Arithmetic.boundedPrimitiveCharacterLabel hq),
        primitiveHalfScaleRemainderBudget (p.1.val + 1) x σ H C K T) ≤
      ∑ _p ∈ S.image (Arithmetic.boundedPrimitiveCharacterLabel hq),
        primitiveHalfScaleRemainderBudget q x σ H C K T := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hp
    exact
      halfScaleRemainder_mono_modulus (Nat.succ_pos _)
        (Arithmetic.boundedPrimitiveCharacterLabel_level_le hq χ) hx hK hT
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  have hcard : (((S.image (Arithmetic.boundedPrimitiveCharacterLabel hq)).card : ℕ) : ℝ) ≤ q := by
    exact_mod_cast Finset.card_image_le.trans (Arithmetic.card_character_family_le_level S)
  exact
    hs.trans
      (mul_le_mul_of_nonneg_right hcard (halfScaleRemainder_nonneg (NeZero.pos q) hx hC hK hT))

/-- At any real scale and nonzero level, the explicit family level-change
correction is at most `q^2 log(x)^2`. Bound both the family size and the distinct
prime-factor count by the level. This coarse scalar estimate suffices for
polynomial-height scale selection. -/
theorem character_level_correction_le_square {q : ℕ} [NeZero q]
    (S : Finset (DirichletCharacter ℂ q)) (x : ℝ) :
    (S.card : ℝ) * ((q.primeFactors.card : ℝ) * (Real.log x) ^ 2) ≤
      (q : ℝ) ^ 2 * (Real.log x) ^ 2 := by
  have hs : (S.card : ℝ) ≤ q := by exact_mod_cast Arithmetic.card_character_family_le_level S
  have hω : (q.primeFactors.card : ℝ) ≤ q := by
    exact_mod_cast Arithmetic.card_primeFactors_le_level (NeZero.ne q)
  have hm := mul_le_mul hs hω (Nat.cast_nonneg q.primeFactors.card) (Nat.cast_nonneg q)
  have hmul := mul_le_mul_of_nonneg_right hm (sq_nonneg (Real.log x))
  nlinarith only [hmul]

end PseudoPrime.AnalyticNumberTheory.DirichletL
