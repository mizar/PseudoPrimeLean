/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.Target028TenCount

/-! # Eleven-prime weighted count certificates -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Extend the ten-prime labels by the prime 31. -/
def target028ElevenPrimes : List ℕ :=
  target028TenPrimes ++ [31]

/-- Give 31 the scaled logarithmic weight 35 and retain earlier weights. -/
def target028ElevenWeight (p : ℕ) : ℕ :=
  if p = 31 then 35 else target028TenWeight p

/-- Weight list for the ten supplied prime labels. -/
def target028ElevenWeights : List ℕ :=
  [7, 11, 17, 20, 24, 26, 29, 30, 32, 34, 35]

/-- The eleven prime labels are distinct and have the listed positive weights. -/
theorem target028Eleven_labels :
    target028ElevenPrimes.Nodup ∧
      target028ElevenPrimes.map target028ElevenWeight = target028ElevenWeights ∧
      ∀ p ∈ target028ElevenPrimes, 0 < target028ElevenWeight p := by
  decide +kernel

/-- Every label is prime, at most 31, and has a certified logarithmic weight. -/
theorem target028Eleven_supply (p : ℕ) (hp : p ∈ target028ElevenPrimes) :
    p.Prime ∧ p ≤ 31 ∧ Real.log p ≤ (target028ElevenWeight p : ℝ) / 10 := by
  have hmem : p ∈ target028TenPrimes ∨ p = 31 := by
    simpa only [target028ElevenPrimes, List.mem_append, List.mem_singleton] using hp
  rcases hmem with h | h
  · have hb := target028Ten_supply p h
    have h31 : p ≠ 31 := Nat.ne_of_lt (lt_of_le_of_lt hb.2.1 (by decide))
    simp only [target028ElevenWeight, ite_eq_right h31]
    exact ⟨hb.1, le_trans hb.2.1 (by decide), hb.2.2⟩
  · subst p
    have hlog :=
      (Analysis.rationalLogIntervalCheck_sound
          (show Analysis.rationalLogIntervalCheck 31 5 32 3 (7 / 2) = true from by
            decide +kernel)).2
    norm_num only [Rat.cast_ofNat, Rat.cast_div] at hlog
    refine ⟨by decide, by decide, ?_⟩
    change Real.log (31 : ℝ) ≤ (35 : ℝ) / 10
    norm_num only
    exact hlog

end PseudoPrime.PrimeTestBounds.MillerRabin
