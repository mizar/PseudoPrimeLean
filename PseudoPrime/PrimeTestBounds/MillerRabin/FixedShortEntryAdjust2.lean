/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortEntryBudget
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowerTotal
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow02
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow02

/-! # Free integral and power adjustment on row 2 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem ticks :
    midRow2.midSum false 1210 889 = -192728140104124019015212377974682604734079968 := by
  decide +kernel

/-- On row 2, the free integral, gamma cost and recovered powers
give one correction for every direct cutoff of at least 2000. -/
theorem entry_budget_2 (hrh : RiemannHypothesis) :
    EntryBudget midRow2 (-5758570493899212916679208182361906521908612096)
      31999999999464173528115200000000000000000000 := by
  have hl : midRow2.s * midRow2.n = 2100 := by decide +kernel
  have ha :=
    mid_row_2_valid.free_knot (k := 1210)
      (by
        rw [hl]; decide)
  rw [show (↑(1210 : ℕ) : ℝ) / 100 = 12.1 by norm_num only] at ha
  have h1 : midRow2.tailNode 3 1210 = -2421940894363072244682 := by decide +kernel
  have h2 : midRow2.midSlope false 1210 = 2022691059038423529700 := by decide +kernel
  have h3 : midRow2.midSlope false 2099 = 6508099046384100 := by decide +kernel
  have hw : midRow2.W = 9999999999832554227536 := by decide +kernel
  have hg : midRow2.G = -40230777833865221678170 := by decide +kernel
  intro m D hm hd B hb
  have hp :=
    mid_row_2_valid.signed_prefix
      (by
        rw [hl]; decide)
      (m := m) le_rfl
  rw [hd] at hp
  apply mid_row_2_valid.entry hl hrh (by exact_mod_cast hm) hp mid_2_powers
  rw [ha, h1, h2, h3, hw, hg, ticks]
  norm_num only [gammaScale, abs_eq_max_neg, min_def, max_def, ite_true, ite_false] at hb ⊢
  linarith only [hb]

end PseudoPrime.PrimeTestBounds.MillerRabin
