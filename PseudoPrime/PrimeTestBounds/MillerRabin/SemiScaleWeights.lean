/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed89Checks
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Prime labels and logarithmic weights for shifted semiprime cells -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Positive scale-twenty weights on the prime labels through 89.
Other labels use a placeholder weight and do not occur in these families. -/
def semiWeightD20 : ℕ → ℕ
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

/-- Round up the half weight to obtain the scale-ten supply on the same labels. -/
def semiWeightD10 (p : ℕ) : ℕ :=
  (semiWeightD20 p + 1) / 2

/-- Check every scale-twenty logarithm bound at its supplied prime label. -/
private theorem weight20_checked :
    primeSeed89Primes.all
        (fun p ↦
          Analysis.rationalLogIntervalCheck (p : ℚ) (p.log2 + 1) 24 0
            ((semiWeightD20 p : ℚ) / 20)) =
      true := by
  decide +kernel

/-- The scale-twenty weight bounds twenty times the logarithm at each label. -/
theorem semiWeightD20_log {p : ℕ} (hp : p ∈ primeSeed89Primes) :
    Real.log p ≤ (semiWeightD20 p : ℝ) / 20 := by
  have h := (Analysis.rationalLogIntervalCheck_sound (List.all_eq_true.mp weight20_checked p hp)).2
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h

/-- Check every rounded scale-ten weight with the same logarithm enclosure. -/
private theorem weight10_checked :
    primeSeed89Primes.all
        (fun p ↦
          Analysis.rationalLogIntervalCheck (p : ℚ) (p.log2 + 1) 24 0
            ((semiWeightD10 p : ℚ) / 10)) =
      true := by
  decide +kernel

/-- The rounded half weight bounds ten times the logarithm on the prime labels. -/
theorem semiWeightD10_log {p : ℕ} (hp : p ∈ primeSeed89Primes) :
    Real.log p ≤ (semiWeightD10 p : ℝ) / 10 := by
  have h := (Analysis.rationalLogIntervalCheck_sound (List.all_eq_true.mp weight10_checked p hp)).2
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
