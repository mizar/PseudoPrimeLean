/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime
public import PseudoPrime.AnalyticNumberTheory.GRH.Definition
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Coefficient bounds on closed logarithmic intervals -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, odd composites in the given factor class and closed logarithmic interval
have a prime rejecting base below the stated multiple of the squared logarithm. -/
def BoundOn (T : ℕ → Prop) (c lo hi : ℚ) : Prop :=
  ∀ n : ℕ,
    1 < n →
      Odd n →
      ¬n.Prime →
      T n →
      AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis →
      (lo : ℝ) ≤ Real.log n → Real.log n ≤ (hi : ℝ) → HasRejectingPrime n ((c : ℝ) * Real.log n ^ 2)

/-- A bound on a closed interval remains valid with any larger coefficient. -/
theorem BoundOn.weaken {T : ℕ → Prop} {c d a b : ℚ} (h : BoundOn T c a b) (hcd : c ≤ d) :
    BoundOn T d a b := by
  intro n hn ho hc ht hg ha hb
  exact
    (h n hn ho hc ht hg ha hb).mono
      (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr hcd) (sq_nonneg (Real.log n)))

/-- Restrict a coefficient bound by moving both endpoints inward. -/
theorem BoundOn.restrict {T : ℕ → Prop} {c a b d e : ℚ} (h : BoundOn T c a b) (ha : a ≤ d)
    (hb : e ≤ b) : BoundOn T c d e := by
  intro n hn ho hc ht hg hd he
  exact h n hn ho hc ht hg ((Rat.cast_le.mpr ha).trans hd) (he.trans (Rat.cast_le.mpr hb))

/-- Join two closed intervals when the right interval starts at or before the left one ends. -/
theorem BoundOn.join {T : ℕ → Prop} {c a b d e : ℚ} (h₁ : BoundOn T c a b) (h₂ : BoundOn T c d e)
    (hdb : d ≤ b) : BoundOn T c a e := by
  intro n hn ho hc ht hg ha he
  by_cases hb : Real.log n ≤ (b : ℝ)
  · exact h₁ n hn ho hc ht hg ha hb
  exact h₂ n hn ho hc ht hg ((Rat.cast_le.mpr hdb).trans (le_of_not_ge hb)) he

/-- A covering family of certified cells supplies a bound on the entire target interval.
Each cell may have its own coefficient, bounded above by the target coefficient. -/
theorem BoundOn.cover {ι : Type*} {T : ℕ → Prop} {c a b : ℚ} {k lo hi : ι → ℚ}
    (cells : ∀ i, BoundOn T (k i) (lo i) (hi i)) (coeff : ∀ i, k i ≤ c)
    (cover : ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) → ∃ i, (lo i : ℝ) ≤ x ∧ x ≤ (hi i : ℝ)) :
    BoundOn T c a b := by
  intro n hn ho hc ht hg ha hb
  obtain ⟨i, hl, hu⟩ := cover (Real.log n) ha hb
  exact (cells i).weaken (coeff i) n hn ho hc ht hg hl hu

/-- Convert a fixed witness cutoff to a coefficient bound using the nonnegative left endpoint.
The fixed witness theorem is only required up to the right endpoint. -/
theorem BoundOn.of_fixed {T : ℕ → Prop} {c a b : ℚ} {B : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hB : B ≤ (c : ℝ) * (a : ℝ) ^ 2)
    (h :
      ∀ n : ℕ,
        1 < n →
          Odd n →
          ¬n.Prime →
          T n →
          AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis →
          Real.log n ≤ (b : ℝ) → HasRejectingPrime n B) :
    BoundOn T c a b := by
  intro n hn ho hnp ht hg hlo hhi
  have ha' : (0 : ℝ) ≤ a := Rat.cast_nonneg.mpr ha
  have hs : (a : ℝ) ^ 2 ≤ Real.log n ^ 2 := pow_le_pow_left₀ ha' hlo 2
  exact
    (h n hn ho hnp ht hg hhi).mono
      (hB.trans (mul_le_mul_of_nonneg_left hs (Rat.cast_nonneg.mpr hc)))

end PseudoPrime.PrimeTestBounds.MillerRabin
