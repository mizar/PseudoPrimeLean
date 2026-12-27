/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.Target028SharpCount

/-! # Ten-prime weighted count certificates -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Extend the sharpened nine-prime labels by the prime 29. -/
def target028TenPrimes : List ℕ :=
  target028NinePrimes ++ [29]

/-- Give 29 the scaled logarithmic weight 34 and retain earlier weights. -/
def target028TenWeight (p : ℕ) : ℕ :=
  if p = 29 then 34 else target028SharpWeight p

/-- Every label is prime and at most 29, and its logarithm is bounded by its
scaled weight. The new label uses a rational logarithm certificate. -/
theorem target028Ten_supply (p : ℕ) (hp : p ∈ target028TenPrimes) :
    p.Prime ∧ p ≤ 29 ∧ Real.log p ≤ (target028TenWeight p : ℝ) / 10 := by
  have hmem : p ∈ target028NinePrimes ∨ p = 29 := by
    simpa only [target028TenPrimes, List.mem_append, List.mem_singleton] using hp
  rcases hmem with h | h
  · have hb := target028Sharp_supply p h
    have h29 : p ≠ 29 := Nat.ne_of_lt (lt_of_le_of_lt hb.2.1 (by decide))
    simp only [target028TenWeight, ite_eq_right h29]
    exact ⟨hb.1, le_trans hb.2.1 (by decide), hb.2.2⟩
  · subst p
    have hlog :=
      (Analysis.rationalLogIntervalCheck_sound
          (show Analysis.rationalLogIntervalCheck 29 5 32 3 (17 / 5) = true from by
            decide +kernel)).2
    norm_num only [Rat.cast_ofNat, Rat.cast_div] at hlog
    refine ⟨by decide, by decide, ?_⟩
    change Real.log (29 : ℝ) ≤ (34 : ℝ) / 10
    norm_num only
    exact hlog

end PseudoPrime.PrimeTestBounds.MillerRabin
