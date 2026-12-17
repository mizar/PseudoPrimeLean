/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortEntryBudget
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowerTotal
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow00

/-! # Free integral and power adjustment on row 0 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem ticks :
    midRow0.midSum false 1210 889 = -139310481705343029727042501600668233416349088 := by
  decide +kernel

/-- On row 0, the free integral, gamma cost and recovered powers
give one correction for every direct cutoff of at least 2000. -/
theorem entry_budget_0 (hrh : RiemannHypothesis) :
    EntryBudget midRow0 (-4054234160651771458934057923337577943809795584)
      32000000000439082800691200000000000000000000 := by
  have hl : midRow0.s * midRow0.n = 2100 := by decide +kernel
  have ha :=
    mid_row_0_valid.free_knot (k := 1210)
      (by
        rw [hl]; decide)
  rw [show (↑(1210 : ℕ) : ℝ) / 100 = 12.1 by norm_num only] at ha
  have h1 : midRow0.tailNode 3 1210 = -2019861640028965003072 := by decide +kernel
  have h2 : midRow0.midSlope false 1210 = 2001150579404128029000 := by decide +kernel
  have h3 : midRow0.midSlope false 2099 = 7158916403744400 := by decide +kernel
  have hw : midRow0.W = 10000000000137213375216 := by decide +kernel
  have hg : midRow0.G = -40329755309111803472360 := by decide +kernel
  intro m D hm hd B hb
  have hp :=
    mid_row_0_valid.signed_prefix
      (by
        rw [hl]; decide)
      (m := m) le_rfl
  rw [hd] at hp
  apply mid_row_0_valid.entry hl hrh (by exact_mod_cast hm) hp mid_0_powers
  rw [ha, h1, h2, h3, hw, hg, ticks]
  norm_num only [gammaScale, abs_eq_max_neg, min_def, max_def, ite_true, ite_false] at hb ⊢
  linarith only [hb]

end PseudoPrime.PrimeTestBounds.MillerRabin
