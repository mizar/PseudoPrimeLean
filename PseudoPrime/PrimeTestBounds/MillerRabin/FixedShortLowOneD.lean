/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowOneC
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Direct score updates for row 1 at multiplier 1 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains :
    directGain lowRow1 1000 1009 = 5470131878647816701818943774368932932996896 ∧
    directGain lowRow1 1009 1016 = 5440934090504319678698270999690192909096780 ∧
    directGain lowRow1 1016 1023 = 10780571262145274050722776375424490983901032 ∧
    directGain lowRow1 1023 1036 = 10609468029488249169873442761338425764016660 ∧
    directGain lowRow1 1036 1050 = 10441783511522411909412843409788027347523308 ∧
    directGain lowRow1 1050 1063 = 15367836482054544451331404658096538693750374 ∧
    directGain lowRow1 1063 1083 = 5050702594832527033778344703190231269976178 ∧
    directGain lowRow1 1083 1089 = 4932171956641540348812012070185945558843672 ∧
    directGain lowRow1 1089 1096 = 9799621565899070321262855083601309112829928 ∧
    directGain lowRow1 1096 1109 = 14492646723226874252955261118980339282501200 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1000) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1009) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1016) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1023) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1036) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1050) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1063) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1083) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1089) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1096) _]
  decide +kernel

/-- Score at cutoff 1009 after accounting for bases above 1000. -/
theorem low_1_score_1009 :
    directScore lowRow1 1 1009 = 3432629273378793623694175269476595969747577853 := by
  exact direct_score_update (by decide)
    low_1_score_1000 gains.1 (by decide)

/-- Score at cutoff 1016 after accounting for bases above 1009. -/
theorem low_1_score_1016 :
    directScore lowRow1 1 1016 = 3443511141559802263051571811475976355565771413 := by
  exact direct_score_update (by decide)
    low_1_score_1009 gains.2.1 (by decide)

/-- Score at cutoff 1023 after accounting for bases above 1016. -/
theorem low_1_score_1023 :
    directScore lowRow1 1 1023 = 3465072284084092811153017364226825337533573477 := by
  exact direct_score_update (by decide)
    low_1_score_1016 gains.2.2.1 (by decide)

/-- Score at cutoff 1036 after accounting for bases above 1023. -/
theorem low_1_score_1036 :
    directScore lowRow1 1 1036 = 3486291220143069309492764249749502189061606797 := by
  exact direct_score_update (by decide)
    low_1_score_1023 gains.2.2.2.1 (by decide)

/-- Score at cutoff 1050 after accounting for bases above 1036. -/
theorem low_1_score_1050 :
    directScore lowRow1 1 1050 = 3507174787166114133311589936569078243756653413 := by
  exact direct_score_update (by decide)
    low_1_score_1036 gains.2.2.2.2.1 (by decide)

/-- Score at cutoff 1063 after accounting for bases above 1050. -/
theorem low_1_score_1063 :
    directScore lowRow1 1 1063 = 3537910460130223222214252745885271321144154161 := by
  exact direct_score_update (by decide)
    low_1_score_1050 gains.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1083 after accounting for bases above 1063. -/
theorem low_1_score_1083 :
    directScore lowRow1 1 1083 = 3548011865319888276281809435291651783684106517 := by
  exact direct_score_update (by decide)
    low_1_score_1063 gains.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1089 after accounting for bases above 1083. -/
theorem low_1_score_1089 :
    directScore lowRow1 1 1089 = 3557876209233171356979433459432023674801793861 := by
  exact direct_score_update (by decide)
    low_1_score_1083 gains.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1096 after accounting for bases above 1089. -/
theorem low_1_score_1096 :
    directScore lowRow1 1 1096 = 3577475452364969497621959169599226293027453717 := by
  exact direct_score_update (by decide)
    low_1_score_1089 gains.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1109 after accounting for bases above 1096. -/
theorem low_1_score_1109 :
    directScore lowRow1 1 1109 = 3606460745811423246127869691837186971592456117 := by
  exact direct_score_update (by decide)
    low_1_score_1096 gains.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
