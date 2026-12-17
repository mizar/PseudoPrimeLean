/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow72TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow36
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 72 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow72 28591 28723 = 42992279592971158970570851980014720744759962 ∧
    directGain lowRow72 28723 28909 = 42704280384924275441172618788928332868338161 ∧
    directGain lowRow72 28909 29101 = 37673180052599729047599241355457287704009348 ∧
    directGain lowRow72 29101 29269 = 42074576790127467439180530152870729058971961 ∧
    directGain lowRow72 29269 29453 = 46400361489696552860762939516138850309004801 ∧
    directGain lowRow72 29453 29671 = 43713774517110257486103559992435827267054084 ∧
    directGain lowRow72 29671 29873 = 36502309398319920980235795475059261461625797 ∧
    directGain lowRow72 29873 30029 = 27198777259637718370185069177478601735288298 ∧
    directGain lowRow72 30029 30161 = 31541824542240564570626738995917201215839516 ∧
    directGain lowRow72 30161 30307 = 31380779428872030078392463799569074638335481 ∧
    directGain lowRow72 30307 30449 = 26746280676168144087197610396893917546985071 ∧
    directGain lowRow72 30449 30559 = 26597846905832171521924538344730501282137353 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 28591) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 28723) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 28909) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 29101) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 29269) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 29453) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 29671) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 29873) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 30029) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 30161) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 30307) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 30449) _]
  decide +kernel

/-- Update the triple score by adding bases above 28591 through 28723. -/
theorem low_72_triple_28723 :
    directScore lowRow72 3 28723 = 53794682626511417132271592197709445606547245475 := by
  exact direct_score_update (by decide)
    low_72_triple_28591 gains0.1 (by decide)

/-- Update the triple score by adding bases above 28723 through 28909. -/
theorem low_72_triple_28909 :
    directScore lowRow72 3 28909 = 53965499748051114234036282672865158938020598119 := by
  exact direct_score_update (by decide)
    low_72_triple_28723 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 28909 through 29101. -/
theorem low_72_triple_29101 :
    directScore lowRow72 3 29101 = 54116192468261513150226679638286988088836635511 := by
  exact direct_score_update (by decide)
    low_72_triple_28909 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 29101 through 29269. -/
theorem low_72_triple_29269 :
    directScore lowRow72 3 29269 = 54284490775422023019983401758898471005072523355 := by
  exact direct_score_update (by decide)
    low_72_triple_29101 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 29269 through 29453. -/
theorem low_72_triple_29453 :
    directScore lowRow72 3 29453 = 54470092221380809231426453516963026406308542559 := by
  exact direct_score_update (by decide)
    low_72_triple_29269 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 29453 through 29671. -/
theorem low_72_triple_29671 :
    directScore lowRow72 3 29671 = 54644947319449250261370867756932769715376758895 := by
  exact direct_score_update (by decide)
    low_72_triple_29453 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 29671 through 29873. -/
theorem low_72_triple_29873 :
    directScore lowRow72 3 29873 = 54790956557042529945291810938833006761223262083 := by
  exact direct_score_update (by decide)
    low_72_triple_29671 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 29873 through 30029. -/
theorem low_72_triple_30029 :
    directScore lowRow72 3 30029 = 54899751666081080818772551215542921168164415275 := by
  exact direct_score_update (by decide)
    low_72_triple_29873 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 30029 through 30161. -/
theorem low_72_triple_30161 :
    directScore lowRow72 3 30161 = 55025918964250043077055058171526589973027773339 := by
  exact direct_score_update (by decide)
    low_72_triple_30029 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 30161 through 30307. -/
theorem low_72_triple_30307 :
    directScore lowRow72 3 30307 = 55151442081965531197368628026724866271581115263 := by
  exact direct_score_update (by decide)
    low_72_triple_30161 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 30307 through 30449. -/
theorem low_72_triple_30449 :
    directScore lowRow72 3 30449 = 55258427204670203773717418468312441941769055547 := by
  exact direct_score_update (by decide)
    low_72_triple_30307 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 30449 through 30559. -/
theorem low_72_triple_30559 :
    directScore lowRow72 3 30559 = 55364818592293532459805116621691363946897604959 := by
  exact direct_score_update (by decide)
    low_72_triple_30449 gains0.2.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
