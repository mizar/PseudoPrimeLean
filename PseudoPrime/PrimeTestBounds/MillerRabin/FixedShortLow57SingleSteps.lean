/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow57SingleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow36
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the single test for row 57 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow57 7459 7537 = 48723936889977688369648159249589686065761915 ∧
    directGain lowRow57 7537 7703 = 110145098461611735421230439387426966241495430 ∧
    directGain lowRow57 7703 8123 = 201296604089139615569381807777701735775316617 ∧
    directGain lowRow57 8123 8893 = 360452612331721092996770325944812134520049072 ∧
    directGain lowRow57 8893 10369 = 589510200968825504368803648553753163071011024 ∧
    directGain lowRow57 10369 13043 = 774682701729198205008775238727418634641642770 ∧
    directGain lowRow57 13043 17029 = 769517665742748349937036494059277691171021651 ∧
    directGain lowRow57 17029 21503 = 540208642527111835933885143603746509703571009 ∧
    directGain lowRow57 21503 24979 = 284262522119956690030272099044535410609769920 ∧
    directGain lowRow57 24979 26903 = 120528990687713262181269612993392983645620102 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 7459) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 7537) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 7703) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 8123) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 8893) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 10369) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 13043) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 17029) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 21503) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 24979) _]
  decide +kernel

/-- Update the single score by adding bases above 7459 through 7537. -/
theorem low_57_single_7537 :
    directScore lowRow57 1 7537 = 8822107812651046691988034177853186217641928397 := by
  exact direct_score_update (by decide)
    low_57_single_7459 gains0.1 (by decide)

/-- Update the single score by adding bases above 7537 through 7703. -/
theorem low_57_single_7703 :
    directScore lowRow57 1 7703 = 9042398009574270162830495056628040150124919257 := by
  exact direct_score_update (by decide)
    low_57_single_7537 gains0.2.1 (by decide)

/-- Update the single score by adding bases above 7703 through 8123. -/
theorem low_57_single_8123 :
    directScore lowRow57 1 8123 = 9444991217752549393969258672183443621675552491 := by
  exact direct_score_update (by decide)
    low_57_single_7703 gains0.2.2.1 (by decide)

/-- Update the single score by adding bases above 8123 through 8893. -/
theorem low_57_single_8893 :
    directScore lowRow57 1 8893 = 10165896442415991579962799324073067890715650635 := by
  exact direct_score_update (by decide)
    low_57_single_8123 gains0.2.2.2.1 (by decide)

/-- Update the single score by adding bases above 8893 through 10369. -/
theorem low_57_single_10369 :
    directScore lowRow57 1 10369 = 11344916844353642588700406621180574216857672683 := by
  exact direct_score_update (by decide)
    low_57_single_8893 gains0.2.2.2.2.1 (by decide)

/-- Update the single score by adding bases above 10369 through 13043. -/
theorem low_57_single_13043 :
    directScore lowRow57 1 13043 = 12894282247812038998717957098635411486140958223 := by
  exact direct_score_update (by decide)
    low_57_single_10369 gains0.2.2.2.2.2.1 (by decide)

/-- Update the single score by adding bases above 13043 through 17029. -/
theorem low_57_single_17029 :
    directScore lowRow57 1 17029 = 14433317579297535698592030086753966868483001525 := by
  exact direct_score_update (by decide)
    low_57_single_13043 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the single score by adding bases above 17029 through 21503. -/
theorem low_57_single_21503 :
    directScore lowRow57 1 21503 = 15513734864351759370459800373961459887890143543 := by
  exact direct_score_update (by decide)
    low_57_single_17029 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the single score by adding bases above 21503 through 24979. -/
theorem low_57_single_24979 :
    directScore lowRow57 1 24979 = 16082259908591672750520344572050530709109683383 := by
  exact direct_score_update (by decide)
    low_57_single_21503 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the single score by adding bases above 24979 through 26903. -/
theorem low_57_single_26903 :
    directScore lowRow57 1 26903 = 16323317889967099274882883798037316676400923587 := by
  exact direct_score_update (by decide)
    low_57_single_24979 gains0.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
