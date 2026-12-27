/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianWitnessCutoff
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformWideWindow

/-! # Gaussian cutoff certificates for the remaining K137 cells -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At and above log 1327/2, the fixed scale for K137 cell 3
gives a squared radius within the Gaussian cutoff. -/
theorem gaussianCutoff_k137_cell3 {L : ℝ} (hL : 1327 / 2 ≤ L) :
    ((1000328278743 / 1000000000000 : ℝ) * L / 2) ^ 2 ≤ gaussianWitnessCutoff L := by
  let E : ℝ :=
    31357979218076215541760000000000000000000000000000000000000000000 /
      31472276218934610923439030132271354173224750626177028004231008609
  apply
    gaussianCell_cutoff_of_taylor (a := 1327 / 2) (N := 8) (E := E) (c :=
      (1000328278743 / 1000000000000 : ℝ) ^ 2 / 4) (by norm_num only) hL
  all_goals
    norm_num only [E, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_ofNat,
      Nat.cast_zero, Nat.cast_one]

/-- At and above log 664, the fixed scale for K137 cell 6
gives a squared radius within the Gaussian cutoff. -/
theorem gaussianCutoff_k137_cell6 {L : ℝ} (hL : 664 ≤ L) :
    ((125044806547 / 125000000000 : ℝ) * L / 2) ^ 2 ≤ gaussianWitnessCutoff L := by
  let E : ℝ :=
    108794845417579304012178909033536911010742187500 /
      109191991773913786930950463374143419940241442751
  apply
    gaussianCell_cutoff_of_taylor (a := 664) (N := 8) (E := E) (c :=
      (125044806547 / 125000000000 : ℝ) ^ 2 / 4) (by norm_num only) hL
  all_goals
    norm_num only [E, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_ofNat,
      Nat.cast_zero, Nat.cast_one]

end PseudoPrime.PrimeTestBounds.MillerRabin
