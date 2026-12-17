/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow36Single
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow36
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Direct score updates for row 36 at multiplier 1 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains :
    directGain lowRow36 1575 1987 = 441463056971588420773285108505508604410468951 ∧
    directGain lowRow36 1987 2011 = 37191381714416479982543614228677027166412070 ∧
    directGain lowRow36 2011 2083 = 65142613276656389414179788737309798982857510 ∧
    directGain lowRow36 2083 2213 = 110283380726165350915080864842178212636386994 ∧
    directGain lowRow36 2213 2441 = 200121380621547350655026111757347610986306573 ∧
    directGain lowRow36 2441 2887 = 296487732301363233911897067659996795439754957 ∧
    directGain lowRow36 2887 3623 = 362651248307761526320637627483463952136986794 ∧
    directGain lowRow36 3623 4639 = 345736252482826134919720398811101668991514636 ∧
    directGain lowRow36 4639 5717 = 252025188728629337615392312112358545828165590 ∧
    directGain lowRow36 5717 6581 = 142261782874702112801177981110179888969308334 ∧
    directGain lowRow36 6581 7103 = 67022212759563291416173189105656765465411967 ∧
    directGain lowRow36 7103 7351 = 27744671769097064164181528752690009649571866 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1575) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1987) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2011) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2083) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2213) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2441) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2887) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3623) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 4639) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 5717) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 6581) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 7103) _]
  decide +kernel

/-- Score at cutoff 1987 after accounting for bases above 1575. -/
theorem low_36_single_1987 :
    directScore lowRow36 1 1987 = 4436445891647633816991632294771892190898435893 := by
  exact direct_score_update (by decide)
    low_36_single_1575 gains.1 (by decide)

/-- Score at cutoff 2011 after accounting for bases above 1987. -/
theorem low_36_single_2011 :
    directScore lowRow36 1 2011 = 4510828655076466776956719523229246245231260033 := by
  exact direct_score_update (by decide)
    low_36_single_1987 gains.2.1 (by decide)

/-- Score at cutoff 2083 after accounting for bases above 2011. -/
theorem low_36_single_2083 :
    directScore lowRow36 1 2083 = 4641113881629779555785079100703865843196975053 := by
  exact direct_score_update (by decide)
    low_36_single_2011 gains.2.2.1 (by decide)

/-- Score at cutoff 2213 after accounting for bases above 2083. -/
theorem low_36_single_2213 :
    directScore lowRow36 1 2213 = 4861680643082110257615240830388222268469749041 := by
  exact direct_score_update (by decide)
    low_36_single_2083 gains.2.2.2.1 (by decide)

/-- Score at cutoff 2441 after accounting for bases above 2213. -/
theorem low_36_single_2441 :
    directScore lowRow36 1 2441 = 5261923404325204958925293053902917490442362187 := by
  exact direct_score_update (by decide)
    low_36_single_2213 gains.2.2.2.2.1 (by decide)

/-- Score at cutoff 2887 after accounting for bases above 2441. -/
theorem low_36_single_2887 :
    directScore lowRow36 1 2887 = 5854898868927931426749087189222911081321872101 := by
  exact direct_score_update (by decide)
    low_36_single_2441 gains.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 3623 after accounting for bases above 2887. -/
theorem low_36_single_3623 :
    directScore lowRow36 1 3623 = 6580201365543454479390362444189838985595845689 := by
  exact direct_score_update (by decide)
    low_36_single_2887 gains.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 4639 after accounting for bases above 3623. -/
theorem low_36_single_4639 :
    directScore lowRow36 1 4639 = 7271673870509106749229803241812042323578874961 := by
  exact direct_score_update (by decide)
    low_36_single_3623 gains.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 5717 after accounting for bases above 4639. -/
theorem low_36_single_5717 :
    directScore lowRow36 1 5717 = 7775724247966365424460587866036759415235206141 := by
  exact direct_score_update (by decide)
    low_36_single_4639 gains.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 6581 after accounting for bases above 5717. -/
theorem low_36_single_6581 :
    directScore lowRow36 1 6581 = 8060247813715769650062943828257119193173822809 := by
  exact direct_score_update (by decide)
    low_36_single_5717 gains.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 7103 after accounting for bases above 6581. -/
theorem low_36_single_7103 :
    directScore lowRow36 1 7103 = 8194292239234896232895290206468432724104646743 := by
  exact direct_score_update (by decide)
    low_36_single_6581 gains.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 7351 after accounting for bases above 7103. -/
theorem low_36_single_7351 :
    directScore lowRow36 1 7351 = 8249781582773090361223653263973812743403790475 := by
  exact direct_score_update (by decide)
    low_36_single_7103 gains.2.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
