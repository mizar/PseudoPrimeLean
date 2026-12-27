/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.Target028NineCount

/-! # Nine-prime count with a sharper weight for 17 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Refine the logarithmic weight of 17 from 30 to 29, retaining all other
nine-prime weights. This closes the gap before 29 enters the prime supply. -/
def target028SharpWeight (p : ℕ) : ℕ :=
  if p = 17 then 29 else target028NineWeight p

/-- Each sharpened label remains prime and at most 23, and its weight bounds
its logarithm. Only the label 17 needs a new rational logarithm certificate. -/
theorem target028Sharp_supply (p : ℕ) (hp : p ∈ target028NinePrimes) :
    p.Prime ∧ p ≤ 23 ∧ Real.log p ≤ (target028SharpWeight p : ℝ) / 10 := by
  by_cases h17 : p = 17
  · subst p
    have hlog :=
      (Analysis.rationalLogIntervalCheck_sound
          (show Analysis.rationalLogIntervalCheck 17 5 32 2 (29 / 10) = true from by
            decide +kernel)).2
    norm_num only [Rat.cast_ofNat, Rat.cast_div] at hlog
    refine ⟨by decide, by decide, ?_⟩
    change Real.log (17 : ℝ) ≤ (29 : ℝ) / 10
    exact hlog
  · have h := target028Nine_supply p hp
    simp only [target028SharpWeight, ite_eq_right h17]
    exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
