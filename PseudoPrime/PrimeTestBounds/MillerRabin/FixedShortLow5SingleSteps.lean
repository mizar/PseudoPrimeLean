/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow5SingleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the single test for row 5 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow5 27751 29077 = 309069747369063931628806899073050221237460456 ∧
    directGain lowRow5 29077 31849 = 550090431698522508043963961773870152460197524 ∧
    directGain lowRow5 31849 37097 = 921292571316716058582301069210883928862884415 ∧
    directGain lowRow5 37097 46771 = 1229407650680173208761507446944658125929278849 ∧
    directGain lowRow5 46771 61493 = 1219298158502931269417242794038642384538293294 ∧
    directGain lowRow5 61493 78079 = 820077964892500908681225997411108333906482738 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 27751) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 29077) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 31849) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 37097) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 46771) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 61493) _]
  decide +kernel

/-- Update the single score by adding bases above 27751 through 29077. -/
theorem low_5_single_29077 :
    directScore lowRow5 1 29077 = 14413360060259429477075303061948760095376924041 := by
  exact direct_score_update (by decide)
    low_5_single_27751 gains0.1 (by decide)

/-- Update the single score by adding bases above 29077 through 31849. -/
theorem low_5_single_31849 :
    directScore lowRow5 1 31849 = 15513540923656474493163230985496500400297319089 := by
  exact direct_score_update (by decide)
    low_5_single_29077 gains0.2.1 (by decide)

/-- Update the single score by adding bases above 31849 through 37097. -/
theorem low_5_single_37097 :
    directScore lowRow5 1 37097 = 17356126066289906610327833123918268258023087919 := by
  exact direct_score_update (by decide)
    low_5_single_31849 gains0.2.2.1 (by decide)

/-- Update the single score by adding bases above 37097 through 46771. -/
theorem low_5_single_46771 :
    directScore lowRow5 1 46771 = 19814941367650253027850848017807584509881645617 := by
  exact direct_score_update (by decide)
    low_5_single_37097 gains0.2.2.2.1 (by decide)

/-- Update the single score by adding bases above 46771 through 61493. -/
theorem low_5_single_61493 :
    directScore lowRow5 1 61493 = 22253537684656115566685333605884869278958232205 := by
  exact direct_score_update (by decide)
    low_5_single_46771 gains0.2.2.2.2.1 (by decide)

/-- Update the single score by adding bases above 61493 through 78079. -/
theorem low_5_single_78079 :
    directScore lowRow5 1 78079 = 23893693614441117384047785600707085946771197681 := by
  exact direct_score_update (by decide)
    low_5_single_61493 gains0.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
