/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow25Prefix
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow25
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Direct score updates for row 25 at multiplier 3 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains :
    directGain lowRow25 595 600 = 144612792850294556125056730023966313138126 ∧
      directGain lowRow25 600 606 = 144205620281398377930999788117155403900097 ∧
      directGain lowRow25 606 613 = 284795319080079377706352798748843817144916 ∧
      directGain lowRow25 613 626 = 281635179457189726096643248775820448160288 ∧
      directGain lowRow25 626 638 = 138312305377032144517574658584844620541214 ∧
      directGain lowRow25 638 644 = 272496699958117545038290703712246148827720 ∧
      directGain lowRow25 644 657 = 269559300637962681662991889921543520666710 ∧
      directGain lowRow25 657 669 = 265951185819781286779669575679821297165720 ∧
      directGain lowRow25 669 682 = 260687325138729660044463800102686247177320 ∧
      directGain lowRow25 682 694 = 256597944160806819122992730520234853154264 := by
  rw [direct_gain_small _ _ (by decide : 600 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 606 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 613 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 626 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 638 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 644 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 657 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 669 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 682 ≤ 1000)]
  rw [direct_gain_small _ _ (by decide : 694 ≤ 1000)]
  decide +kernel

/-- Score at cutoff 600 after accounting for bases above 595. -/
theorem low_25_score_600 :
    directScore lowRow25 3 600 = 98155891929726585042113593228588839437341237 := by
  exact direct_score_update (by decide) low_25_score_595 gains.1 (by decide)

/-- Score at cutoff 606 after accounting for bases above 600. -/
theorem low_25_score_606 :
    directScore lowRow25 3 606 = 98732714410852178553837592381057461052941625 := by
  exact direct_score_update (by decide) low_25_score_600 gains.2.1 (by decide)

/-- Score at cutoff 613 after accounting for bases above 606. -/
theorem low_25_score_613 :
    directScore lowRow25 3 613 = 99871895687172496064663003576052836321521289 := by
  exact direct_score_update (by decide) low_25_score_606 gains.2.2.1 (by decide)

/-- Score at cutoff 626 after accounting for bases above 613. -/
theorem low_25_score_626 :
    directScore lowRow25 3 626 = 100998436405001254969049576571156118114162441 := by
  exact direct_score_update (by decide) low_25_score_613 gains.2.2.2.1 (by decide)

/-- Score at cutoff 638 after accounting for bases above 626. -/
theorem low_25_score_638 :
    directScore lowRow25 3 638 = 101551685626509383547119875205495496596327297 := by
  exact direct_score_update (by decide) low_25_score_626 gains.2.2.2.2.1 (by decide)

/-- Score at cutoff 644 after accounting for bases above 638. -/
theorem low_25_score_644 :
    directScore lowRow25 3 644 = 102641672426341853727273038020344481191638177 := by
  exact direct_score_update (by decide) low_25_score_638 gains.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 657 after accounting for bases above 644. -/
theorem low_25_score_657 :
    directScore lowRow25 3 657 = 103719909628893704453925005580030655274305017 := by
  exact direct_score_update (by decide) low_25_score_644 gains.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 669 after accounting for bases above 657. -/
theorem low_25_score_669 :
    directScore lowRow25 3 669 = 104783714372172829601043683882749940462967897 := by
  exact direct_score_update (by decide) low_25_score_657 gains.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 682 after accounting for bases above 669. -/
theorem low_25_score_682 :
    directScore lowRow25 3 682 = 105826463672727748241221539083160685451677177 := by
  exact direct_score_update (by decide) low_25_score_669 gains.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 694 after accounting for bases above 682. -/
theorem low_25_score_694 :
    directScore lowRow25 3 694 = 106852855449370975517713510005241624864294233 := by
  exact direct_score_update (by decide) low_25_score_682 gains.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
