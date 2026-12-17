/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowOneA
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Direct score updates for row 1 at multiplier 1 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains :
    directGain lowRow1 694 706 = 8644714677632298451306490108269622130208470 ∧
      directGain lowRow1 706 714 = 8531688871351527656546724008949063887227583 ∧
      directGain lowRow1 714 721 = 8393193739817488795007208306963910738792229 ∧
      directGain lowRow1 721 728 = 8284560658852084449475548583796118956112942 ∧
      directGain lowRow1 728 736 = 8204313069303304306007535899546282060158860 ∧
      directGain lowRow1 736 743 = 16200325690728757661023633676779202648761875 ∧
      directGain lowRow1 743 757 = 15870598556319564769936935873577604358985260 ∧
      directGain lowRow1 757 771 = 15598584348768862345722483126420693862058760 ∧
      directGain lowRow1 771 786 = 7702039062012757529384807067313343439353205 ∧
      directGain lowRow1 786 793 = 7535961254104372268975821936774098647939760 ∧
      directGain lowRow1 793 800 = 7420166825042736722960698272267180405299970 := by
  rw [direct_gain_small _ _ (by decide : 706 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 714 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 721 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 728 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 736 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 743 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 757 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 771 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 786 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 793 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 800 ≤ 1000)]
  decide +kernel

/-- Score at cutoff 706 after accounting for bases above 694. -/
theorem low_1_score_706 :
    directScore lowRow1 1 706 = 2842066506411201235555161020232748071221226961 := by
  exact direct_score_update (by decide) low_1_score_694 gains.1 (by decide)

/-- Score at cutoff 714 after accounting for bases above 706. -/
theorem low_1_score_714 :
    directScore lowRow1 1 714 = 2859129884153904290868254468250646198995682127 := by
  exact direct_score_update (by decide) low_1_score_706 gains.2.1 (by decide)

/-- Score at cutoff 721 after accounting for bases above 714. -/
theorem low_1_score_721 :
    directScore lowRow1 1 721 = 2875916271633539268458268884864574020473266585 := by
  exact direct_score_update (by decide) low_1_score_714 gains.2.2.1 (by decide)

/-- Score at cutoff 728 after accounting for bases above 721. -/
theorem low_1_score_728 :
    directScore lowRow1 1 728 = 2892485392951243437357219982032166258385492469 := by
  exact direct_score_update (by decide) low_1_score_721 gains.2.2.2.1 (by decide)

/-- Score at cutoff 736 after accounting for bases above 728. -/
theorem low_1_score_736 :
    directScore lowRow1 1 736 = 2908894019089850045969235053831258822505810189 := by
  exact direct_score_update (by decide) low_1_score_728 gains.2.2.2.2.1 (by decide)

/-- Score at cutoff 743 after accounting for bases above 736. -/
theorem low_1_score_743 :
    directScore lowRow1 1 743 = 2941294670471307561291282321184817227803333939 := by
  exact direct_score_update (by decide) low_1_score_736 gains.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 757 after accounting for bases above 743. -/
theorem low_1_score_757 :
    directScore lowRow1 1 757 = 2973035867583946690831156192931972436521304459 := by
  exact direct_score_update (by decide) low_1_score_743 gains.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 771 after accounting for bases above 757. -/
theorem low_1_score_771 :
    directScore lowRow1 1 771 = 3004233036281484415522601159184813824245421979 := by
  exact direct_score_update (by decide) low_1_score_757 gains.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 786 after accounting for bases above 771. -/
theorem low_1_score_786 :
    directScore lowRow1 1 786 = 3019637114405509930581370773319440511124128389 := by
  exact direct_score_update (by decide) low_1_score_771 gains.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 793 after accounting for bases above 786. -/
theorem low_1_score_793 :
    directScore lowRow1 1 793 = 3034709036913718675119322417192988708420007909 := by
  exact direct_score_update (by decide) low_1_score_786 gains.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 800 after accounting for bases above 793. -/
theorem low_1_score_800 :
    directScore lowRow1 1 800 = 3049549370563804148565243813737523069230607849 := by
  exact direct_score_update (by decide) low_1_score_793 gains.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
