/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.PrimeTestBounds.MillerRabin.UniformAnalytic215
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformBridge453
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformBridge547
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell499
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell598
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix466

/-! # Uniform Korselt prefix at coefficient 0.215 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The raw cutoff 453 supplies this logarithmic bridge cell. -/
private theorem bridge_453 : BoundOn UniformKorseltTriple (43 / 200) (233 / 5) (241 / 5) := by
  apply
    BoundOn.uniform_of_cutoff (X := 453) (B := 453) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat]) (by decide +kernel)
  intro n hn ho hu hg hlog
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hlog
  exact uniform_raw_453 hn ho hu hg (hlog.trans (by norm_num only))

/-- The raw cutoff 499 supplies this logarithmic bridge cell. -/
private theorem bridge_499 : BoundOn UniformKorseltTriple (43 / 200) (241 / 5) (257 / 5) := by
  apply
    BoundOn.uniform_of_cutoff (X := 499) (B := 499) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat]) (by decide +kernel)
  intro n hn ho hu hg hlog
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hlog
  exact uniform_raw_499 hn ho hu hg (hlog.trans (by norm_num only))

/-- The raw cutoff 547 supplies this logarithmic bridge cell. -/
private theorem bridge_547 : BoundOn UniformKorseltTriple (43 / 200) (257 / 5) (263 / 5) := by
  apply
    BoundOn.uniform_of_cutoff (X := 547) (B := 547) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat]) (by decide +kernel)
  intro n hn ho hu hg hlog
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hlog
  exact uniform_raw_547 hn ho hu hg (hlog.trans (by norm_num only))

/-- The raw cutoff 598 supplies this logarithmic bridge cell. -/
private theorem bridge_598 : BoundOn UniformKorseltTriple (43 / 200) (263 / 5) (55) := by
  apply
    BoundOn.uniform_of_cutoff (X := 598) (B := 593) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat]) (by decide +kernel)
  intro n hn ho hu hg hlog
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hlog
  exact uniform_raw_598 hn ho hu hg (hlog.trans (by norm_num only))

/-- Under GRH, uniform Korselt triples satisfy the stated coefficient
bound for every input log in `[8, 70]`. -/
public theorem uniform_prefix_215 : BoundOn UniformKorseltTriple (43 / 200) 8 70 := by
  have h₀ := uniform_bound_eight_to_466.weaken (by norm_num only : (21 / 100 : ℚ) ≤ 43 / 200)
  have h₁ := (h₀.join bridge_453 le_rfl).join bridge_499 le_rfl
  have h₂ := (h₁.join bridge_547 le_rfl).join bridge_598 le_rfl
  exact h₂.join uniform_analytic_215 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
