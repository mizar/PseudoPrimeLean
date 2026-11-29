/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiScaleWeights

import PseudoPrime.Analysis.LogTaylorBounds

/-! # Scale-twenty prime supply through 89 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Distinct prime labels in the scale-twenty supply through 89. -/
@[expose]
public def semiPrimeLabels20 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

/-- Restrict the scale-twenty supply to the selected prime cutoff. -/
@[expose]
public def semiLabels20 (B : ℕ) : List ℕ :=
  semiPrimeLabels20.filter (fun p ↦ p ≤ B)

/-- Integer upper logarithmic weights at scale twenty for the supplied primes. -/
@[expose]
public def semiWeight20 : ℕ → ℕ
  | 2 => 14
  | 3 => 22
  | 5 => 33
  | 7 => 39
  | 11 => 48
  | 13 => 52
  | 17 => 57
  | 19 => 59
  | 23 => 63
  | 29 => 68
  | 31 => 69
  | 37 => 73
  | 41 => 75
  | 43 => 76
  | 47 => 78
  | 53 => 80
  | 59 => 82
  | 61 => 83
  | 67 => 85
  | 71 => 86
  | 73 => 86
  | 79 => 88
  | 83 => 89
  | 89 => 90
  | _ => 1

/-- Every label in the numerical supply is prime. -/
private theorem supply_primes : ∀ p ∈ semiPrimeLabels20, p.Prime := by decide +kernel

/-- Check the logarithmic upper weights at the selected prime labels. -/
private theorem supply_log_checked :
    semiPrimeLabels20.all
        (fun p ↦
          Analysis.rationalLogIntervalCheck (p : ℚ) (p.log2 + 1) 24 0 ((semiWeight20 p : ℚ) / 20)) =
      true := by
  decide +kernel

/-- A selected prime comes with its cutoff bound and certified logarithmic weight. -/
public theorem semi_supply20 {B p : ℕ} (hp : p ∈ semiLabels20 B) :
    p.Prime ∧ p ≤ B ∧ Real.log p ≤ (semiWeight20 p : ℝ) / 20 := by
  have h := List.mem_filter.mp hp
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound (List.all_eq_true.mp supply_log_checked p h.1)).2
  exact
    ⟨supply_primes p h.1, of_decide_eq_true h.2, by
      simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using hl⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
