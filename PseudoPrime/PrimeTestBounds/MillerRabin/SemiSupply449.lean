/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiScaleWeights

import PseudoPrime.Analysis.LogTaylorBounds

/-! # Scale-ten prime supply through 449 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Distinct prime labels in the scale-ten supply through 449. -/
@[expose]
public def semiPrimeLabels449 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
    197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
    311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
    431, 433, 439, 443, 449]

/-- Restrict the scale-ten supply to the selected prime cutoff. -/
@[expose]
public def semiLabels449 (B : ℕ) : List ℕ :=
  semiPrimeLabels449.filter (fun p ↦ p ≤ B)

/-- Integer upper logarithmic weights at scale ten for the supplied primes. -/
@[expose]
public def semiWeight449 : ℕ → ℕ
  | 2 => 7
  | 3 => 11
  | 5 => 17
  | 7 => 20
  | 11 => 24
  | 13 => 26
  | 17 => 29
  | 19 => 30
  | 23 => 32
  | 29 => 34
  | 31 => 35
  | 37 => 37
  | 41 => 38
  | 43 => 38
  | 47 => 39
  | 53 => 40
  | 59 => 41
  | 61 => 42
  | 67 => 43
  | 71 => 43
  | 73 => 43
  | 79 => 44
  | 83 => 45
  | 89 => 45
  | 97 => 46
  | 101 => 47
  | 103 => 47
  | 107 => 47
  | 109 => 47
  | 113 => 48
  | 127 => 49
  | 131 => 49
  | 137 => 50
  | 139 => 50
  | 149 => 51
  | 151 => 51
  | 157 => 51
  | 163 => 51
  | 167 => 52
  | 173 => 52
  | 179 => 52
  | 181 => 52
  | 191 => 53
  | 193 => 53
  | 197 => 53
  | 199 => 53
  | 211 => 54
  | 223 => 55
  | 227 => 55
  | 229 => 55
  | 233 => 55
  | 239 => 55
  | 241 => 55
  | 251 => 56
  | 257 => 56
  | 263 => 56
  | 269 => 56
  | 271 => 57
  | 277 => 57
  | 281 => 57
  | 283 => 57
  | 293 => 57
  | 307 => 58
  | 311 => 58
  | 313 => 58
  | 317 => 58
  | 331 => 59
  | 337 => 59
  | 347 => 59
  | 349 => 59
  | 353 => 59
  | 359 => 59
  | 367 => 60
  | 373 => 60
  | 379 => 60
  | 383 => 60
  | 389 => 60
  | 397 => 60
  | 401 => 60
  | 409 => 61
  | 419 => 61
  | 421 => 61
  | 431 => 61
  | 433 => 61
  | 439 => 61
  | 443 => 61
  | 449 => 62
  | _ => 1

/-- Every label in the numerical supply is prime. -/
private theorem supply_primes : ∀ p ∈ semiPrimeLabels449, p.Prime := by decide +kernel

/-- Check the logarithmic upper weights at the selected prime labels. -/
private theorem supply_log_checked :
    semiPrimeLabels449.all
        (fun p ↦
          Analysis.rationalLogIntervalCheck (p : ℚ) (p.log2 + 1) 24 0
            ((semiWeight449 p : ℚ) / 10)) =
      true := by
  decide +kernel

/-- A selected prime comes with its cutoff bound and certified logarithmic weight. -/
public theorem semi_supply449 {B p : ℕ} (hp : p ∈ semiLabels449 B) :
    p.Prime ∧ p ≤ B ∧ Real.log p ≤ (semiWeight449 p : ℝ) / 10 := by
  have h := List.mem_filter.mp hp
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound (List.all_eq_true.mp supply_log_checked p h.1)).2
  exact
    ⟨supply_primes p h.1, of_decide_eq_true h.2, by
      simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using hl⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
