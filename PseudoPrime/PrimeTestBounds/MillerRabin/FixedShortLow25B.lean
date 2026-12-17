/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow25A
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow25
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Direct score updates for row 25 at multiplier 3 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains :
    directGain lowRow25 694 706 = 125972052213878170835326569788401948774974 ∧
      directGain lowRow25 706 714 = 124673738812401052143671402988790476083731 ∧
      directGain lowRow25 714 721 = 123080402450560596307832503195340212453455 ∧
      directGain lowRow25 721 728 = 121828727750950195154846427478855136217050 ∧
      directGain lowRow25 728 736 = 120902992132793711865267040839833952308004 ∧
      directGain lowRow25 736 743 = 239372906864849685720729564175730097172255 ∧
      directGain lowRow25 743 757 = 235499761515289384241651339833085197765228 ∧
      directGain lowRow25 757 771 = 232299142126482737609479812084201412177193 ∧
      directGain lowRow25 771 786 = 115004175491045842670983278875441092516256 ∧
      directGain lowRow25 786 793 = 113045233898238686466657837527865776275632 ∧
      directGain lowRow25 793 800 = 111677635710152259552155386799226564217912 := by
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
theorem low_25_score_706 :
    directScore lowRow25 3 706 = 107356743658226488201054816284395232659394129 := by
  exact direct_score_update (by decide) low_25_score_694 gains.1 (by decide)

/-- Score at cutoff 714 after accounting for bases above 706. -/
theorem low_25_score_714 :
    directScore lowRow25 3 714 = 107855438613476092409629501896350394563729053 := by
  exact direct_score_update (by decide) low_25_score_706 gains.2.1 (by decide)

/-- Score at cutoff 721 after accounting for bases above 714. -/
theorem low_25_score_721 :
    directScore lowRow25 3 721 = 108347760223278334794860831909131755413542873 := by
  exact direct_score_update (by decide) low_25_score_714 gains.2.2.1 (by decide)

/-- Score at cutoff 728 after accounting for bases above 721. -/
theorem low_25_score_728 :
    directScore lowRow25 3 728 = 108835075134282135575480217619047175958411073 := by
  exact direct_score_update (by decide) low_25_score_721 gains.2.2.2.1 (by decide)

/-- Score at cutoff 736 after accounting for bases above 728. -/
theorem low_25_score_736 :
    directScore lowRow25 3 736 = 109318687102813310422941285782406511767643089 := by
  exact direct_score_update (by decide) low_25_score_728 gains.2.2.2.2.1 (by decide)

/-- Score at cutoff 743 after accounting for bases above 736. -/
theorem low_25_score_743 :
    directScore lowRow25 3 743 = 110276178730272709165824204039109432156332109 := by
  exact direct_score_update (by decide) low_25_score_736 gains.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 757 after accounting for bases above 743. -/
theorem low_25_score_757 :
    directScore lowRow25 3 757 = 111218177776333866702790809398441772947393021 := by
  exact direct_score_update (by decide) low_25_score_743 gains.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 771 after accounting for bases above 757. -/
theorem low_25_score_771 :
    directScore lowRow25 3 771 = 112147374344839797653228728646778578596101793 := by
  exact direct_score_update (by decide) low_25_score_757 gains.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 786 after accounting for bases above 771. -/
theorem low_25_score_786 :
    directScore lowRow25 3 786 = 112607391046803981023912661762280342966166817 := by
  exact direct_score_update (by decide) low_25_score_771 gains.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 793 after accounting for bases above 786. -/
theorem low_25_score_793 :
    directScore lowRow25 3 793 = 113059571982396935769779293112391806071269345 := by
  exact direct_score_update (by decide) low_25_score_786 gains.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 800 after accounting for bases above 793. -/
theorem low_25_score_800 :
    directScore lowRow25 3 800 = 113506282525237544807987914659588712328140993 := by
  exact direct_score_update (by decide) low_25_score_793 gains.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
