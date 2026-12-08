/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiScaleWeights
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Scale-ten semiprime supplies through cutoff 127 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The additional prime labels above 89 needed by the coefficient 0.17 cells. -/
private def extraPrimes : List ℕ :=
  [97, 101, 103, 107, 109, 113, 127]

/-- The selected prime labels at most the specified cutoff, through 127. -/
@[expose]
public def semiLabels127 (B : ℕ) : List ℕ :=
  (primeSeed89Primes ++ [97, 101, 103, 107, 109, 113, 127]).filter (fun p ↦ p ≤ B)

/-- Scale-ten weights for the extended supply. The initial weights agree
with the scale-ten weights through 89. -/
@[expose]
public def semiWeight127 : ℕ → ℕ
  | 97 => 46
  | 101 => 47
  | 103 => 47
  | 107 => 47
  | 109 => 47
  | 113 => 48
  | 127 => 49
  | p => semiWeightD10 p

/-- The new labels are primes. -/
private theorem extra_primes : ∀ p ∈ extraPrimes, p.Prime := by decide +kernel

/-- A rational logarithm check verifies all new weights. -/
private theorem extra_checked :
    extraPrimes.all
        (fun p ↦
          Analysis.rationalLogIntervalCheck (p : ℚ) (p.log2 + 1) 24 0
            ((semiWeight127 p : ℚ) / 10)) =
      true := by
  decide +kernel

/-- At the initial labels the scale-ten weights retain their previous values. -/
private theorem initial_weights : ∀ p ∈ primeSeed89Primes, semiWeight127 p = semiWeightD10 p := by
  decide +kernel

/-- Membership in a selected supply provides primality, cutoff membership,
and the logarithm bound at scale ten. -/
public theorem semi_supply127 {B p : ℕ} (hp : p ∈ semiLabels127 B) :
    p.Prime ∧ p ≤ B ∧ Real.log p ≤ (semiWeight127 p : ℝ) / 10 := by
  have h := List.mem_filter.mp hp
  have hb : p ≤ B := of_decide_eq_true h.2
  have hm : p ∈ primeSeed89Primes ∨ p ∈ extraPrimes := List.mem_append.mp h.1
  rcases hm with h₀ | h₁
  · exact
      ⟨(primeSeed89_prime_supply p h₀).1, hb, (initial_weights p h₀).symm ▸ semiWeightD10_log h₀⟩
  · have hl := (Analysis.rationalLogIntervalCheck_sound (List.all_eq_true.mp extra_checked p h₁)).2
    exact
      ⟨extra_primes p h₁, hb, by
        simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using hl⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
