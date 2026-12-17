/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow46TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow36
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 46 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow46 3469 3499 = 12902130662417284758265661972748460743253632 ∧
    directGain lowRow46 3499 3517 = 12830435162223485708362116067558857550577792 ∧
    directGain lowRow46 3517 3533 = 19157678900255495144330420894154893613823424 ∧
    directGain lowRow46 3533 3559 = 31753787305970362741546326854746718996024512 ∧
    directGain lowRow46 3559 3593 = 25157823942742584085434057668941431365937280 ∧
    directGain lowRow46 3593 3637 = 37310699759182491309953678925359524406524960 ∧
    directGain lowRow46 3637 3691 = 36801692869714860183962036106875003747834516 ∧
    directGain lowRow46 3691 3739 = 42336788465742271379832832893324228064794869 ∧
    directGain lowRow46 3739 3803 = 41578406219763848791383740659964142040244072 ∧
    directGain lowRow46 3803 3863 = 40876295394349920232973268134195987989397271 ∧
    directGain lowRow46 3863 3923 = 45918950766217240276011181442866237852070493 ∧
    directGain lowRow46 3923 3989 = 33982895989009822280277326024042352438025737 ∧
    directGain lowRow46 3989 4027 = 38973069547824644537758240443401732896673316 ∧
    directGain lowRow46 4027 4093 = 38363247719543334064632386619988410707712073 ∧
    directGain lowRow46 4093 4153 = 37772128225156902273374305041197816688910170 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3469) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3499) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3517) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3533) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3559) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3593) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3637) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3691) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3739) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3803) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3863) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3923) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3989) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 4027) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 4093) _]
  decide +kernel

/-- Update the triple score by adding bases above 3469 through 3499. -/
theorem low_46_triple_3499 :
    directScore lowRow46 3 3499 = 21965518620187807117249560499679057279316953129 := by
  exact direct_score_update (by decide)
    low_46_triple_3469 gains0.1 (by decide)

/-- Update the triple score by adding bases above 3499 through 3517. -/
theorem low_46_triple_3517 :
    directScore lowRow46 3 3517 = 22016840360836701060083008963949292709519264297 := by
  exact direct_score_update (by decide)
    low_46_triple_3499 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 3517 through 3533. -/
theorem low_46_triple_3533 :
    directScore lowRow46 3 3533 = 22093471076437723040660330647525912283974557993 := by
  exact direct_score_update (by decide)
    low_46_triple_3517 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 3533 through 3559. -/
theorem low_46_triple_3559 :
    directScore lowRow46 3 3559 = 22220486225661604491626515954944899159958656041 := by
  exact direct_score_update (by decide)
    low_46_triple_3533 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 3559 through 3593. -/
theorem low_46_triple_3593 :
    directScore lowRow46 3 3593 = 22321117521432574827968252185620664885422405161 := by
  exact direct_score_update (by decide)
    low_46_triple_3559 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 3593 through 3637. -/
theorem low_46_triple_3637 :
    directScore lowRow46 3 3637 = 22470360320469304793208066901322102983048505001 := by
  exact direct_score_update (by decide)
    low_46_triple_3593 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 3637 through 3691. -/
theorem low_46_triple_3691 :
    directScore lowRow46 3 3691 = 22617567091948164233943915045749602998039843065 := by
  exact direct_score_update (by decide)
    low_46_triple_3637 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 3691 through 3739. -/
theorem low_46_triple_3739 :
    directScore lowRow46 3 3739 = 22786914245811133319463246377322899910299022541 := by
  exact direct_score_update (by decide)
    low_46_triple_3691 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 3739 through 3803. -/
theorem low_46_triple_3803 :
    directScore lowRow46 3 3803 = 22953227870690188714628781339962756478459998829 := by
  exact direct_score_update (by decide)
    low_46_triple_3739 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 3803 through 3863. -/
theorem low_46_triple_3863 :
    directScore lowRow46 3 3863 = 23116733052267588395560674412499540430417587913 := by
  exact direct_score_update (by decide)
    low_46_triple_3803 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 3863 through 3923. -/
theorem low_46_triple_3923 :
    directScore lowRow46 3 3923 = 23300408855332457356664719138271005381825869885 := by
  exact direct_score_update (by decide)
    low_46_triple_3863 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 3923 through 3989. -/
theorem low_46_triple_3989 :
    directScore lowRow46 3 3989 = 23436340439288496645785828442367174791577972833 := by
  exact direct_score_update (by decide)
    low_46_triple_3923 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 3989 through 4027. -/
theorem low_46_triple_4027 :
    directScore lowRow46 3 4027 = 23592232717479795223936861404140781723164666097 := by
  exact direct_score_update (by decide)
    low_46_triple_3989 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 4027 through 4093. -/
theorem low_46_triple_4093 :
    directScore lowRow46 3 4093 = 23745685708357968560195390950620735365995514389 := by
  exact direct_score_update (by decide)
    low_46_triple_4027 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 4093 through 4153. -/
theorem low_46_triple_4153 :
    directScore lowRow46 3 4153 = 23896774221258596169288888170785526632751155069 := by
  exact direct_score_update (by decide)
    low_46_triple_4093 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

private theorem gains15 :
    directGain lowRow46 4153 4201 = 21315081091731603005265986315489358783306692 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 4153) _]
  decide +kernel

/-- Update the triple score by adding bases above 4153 through 4201. -/
theorem low_46_triple_4201 :
    directScore lowRow46 3 4201 = 23982034545625522581309952116047484067884381837 := by
  exact direct_score_update (by decide)
    low_46_triple_4153 gains15 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
