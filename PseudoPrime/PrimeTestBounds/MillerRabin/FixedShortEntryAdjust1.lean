/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortEntryBudget
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowerTotal
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow01
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow01

/-! # Free integral and power adjustment on row 1 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem ticks :
    midRow1.midSum false 1210 889 = -164622444755563537953950154633304440827657632 := by
  decide +kernel

/-- On row 1, the free integral, gamma cost and recovered powers
give one correction for every direct cutoff of at least 2000. -/
theorem entry_budget_1 (hrh : RiemannHypothesis) :
    EntryBudget midRow1 (-4861854017385384391246817196988778626691911424)
      31999999999540022118259200000000000000000000 := by
  have hl : midRow1.s * midRow1.n = 2100 := by decide +kernel
  have ha :=
    mid_row_1_valid.free_knot (k := 1210)
      (by
        rw [hl]; decide)
  rw [show (↑(1210 : ℕ) : ℝ) / 100 = 12.1 by norm_num only] at ha
  have h1 : midRow1.tailNode 3 1210 = -2221246807516254791132 := by decide +kernel
  have h2 : midRow1.midSlope false 1210 = 2023004963048429449400 := by decide +kernel
  have h3 : midRow1.midSlope false 2099 = 13482867398062500 := by decide +kernel
  have hw : midRow1.W = 9999999999856256911956 := by decide +kernel
  have hg : midRow1.G = -40278057449450510566796 := by decide +kernel
  intro m D hm hd B hb
  have hp :=
    mid_row_1_valid.signed_prefix
      (by
        rw [hl]; decide)
      (m := m) le_rfl
  rw [hd] at hp
  apply mid_row_1_valid.entry hl hrh (by exact_mod_cast hm) hp mid_1_powers
  rw [ha, h1, h2, h3, hw, hg, ticks]
  norm_num only [gammaScale, abs_eq_max_neg, min_def, max_def, ite_true, ite_false] at hb ⊢
  linarith only [hb]

end PseudoPrime.PrimeTestBounds.MillerRabin
