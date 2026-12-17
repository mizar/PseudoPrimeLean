/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow54TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow36
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 54 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow54 5749 5813 = 30099379905029251607527944300835580637534595 ∧
    directGain lowRow54 5813 5869 = 49680292883384990915389865204283871357431800 ∧
    directGain lowRow54 5869 5953 = 39278339045727503661238641055177484379582644 ∧
    directGain lowRow54 5953 6029 = 24148309307773205379245633513097195813018568 ∧
    directGain lowRow54 6029 6079 = 33476616560510881095087813832880497088744037 ∧
    directGain lowRow54 6079 6143 = 37856761019713359684363765424909057651484358 ∧
    directGain lowRow54 6143 6211 = 32708588852671433187300068611033312396229075 ∧
    directGain lowRow54 6211 6271 = 36970980764329136502198841318116967327637307 ∧
    directGain lowRow54 6271 6343 = 45674999594795578919393053357213283515689387 ∧
    directGain lowRow54 6343 6427 = 45109112375185864382281000378521701723980280 ∧
    directGain lowRow54 6427 6521 = 31057658256053216831789553806615826823535701 ∧
    directGain lowRow54 6521 6581 = 39349428703557342138277474393866033954118048 ∧
    directGain lowRow54 6581 6653 = 21622394155045898662691558193656641699187841 ∧
    directGain lowRow54 6653 6701 = 29977874835739116730305412131962132241057397 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 5749) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 5813) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 5869) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 5953) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 6029) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 6079) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 6143) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 6211) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 6271) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 6343) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 6427) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 6521) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 6581) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 6653) _]
  decide +kernel

/-- Update the triple score by adding bases above 5749 through 5813. -/
theorem low_54_triple_5813 :
    directScore lowRow54 3 5813 = 27109160160590095845433564055688643896223966799 := by
  exact direct_score_update (by decide)
    low_54_triple_5749 gains0.1 (by decide)

/-- Update the triple score by adding bases above 5813 through 5869. -/
theorem low_54_triple_5869 :
    directScore lowRow54 3 5869 = 27307881332123635809095123516505779381653693999 := by
  exact direct_score_update (by decide)
    low_54_triple_5813 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 5869 through 5953. -/
theorem low_54_triple_5953 :
    directScore lowRow54 3 5953 = 27464994688306545823740078080726489319172024575 := by
  exact direct_score_update (by decide)
    low_54_triple_5869 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 5953 through 6029. -/
theorem low_54_triple_6029 :
    directScore lowRow54 3 6029 = 27561587925537638645257060614778878102424098847 := by
  exact direct_score_update (by decide)
    low_54_triple_5953 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 6029 through 6079. -/
theorem low_54_triple_6079 :
    directScore lowRow54 3 6079 = 27695494391779682169637411870110400090779074995 := by
  exact direct_score_update (by decide)
    low_54_triple_6029 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 6079 through 6143. -/
theorem low_54_triple_6143 :
    directScore lowRow54 3 6143 = 27846921435858535608374866931810036321385012427 := by
  exact direct_score_update (by decide)
    low_54_triple_6079 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 6143 through 6211. -/
theorem low_54_triple_6211 :
    directScore lowRow54 3 6211 = 27977755791269221341124067206254169570969928727 := by
  exact direct_score_update (by decide)
    low_54_triple_6143 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 6211 through 6271. -/
theorem low_54_triple_6271 :
    directScore lowRow54 3 6271 = 28125639714326537887132862571526637440280477955 := by
  exact direct_score_update (by decide)
    low_54_triple_6211 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 6271 through 6343. -/
theorem low_54_triple_6343 :
    directScore lowRow54 3 6343 = 28308339712705720202810434784955490574343235503 := by
  exact direct_score_update (by decide)
    low_54_triple_6271 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 6343 through 6427. -/
theorem low_54_triple_6427 :
    directScore lowRow54 3 6427 = 28488776162206463660339558786469577381239156623 := by
  exact direct_score_update (by decide)
    low_54_triple_6343 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 6427 through 6521. -/
theorem low_54_triple_6521 :
    directScore lowRow54 3 6521 = 28613006795230676527666717001696040688533299427 := by
  exact direct_score_update (by decide)
    low_54_triple_6427 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 6521 through 6581. -/
theorem low_54_triple_6581 :
    directScore lowRow54 3 6581 = 28770404510044905896219826899271504824349771619 := by
  exact direct_score_update (by decide)
    low_54_triple_6521 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 6581 through 6653. -/
theorem low_54_triple_6653 :
    directScore lowRow54 3 6653 = 28856894086665089490870593132046131391146522983 := by
  exact direct_score_update (by decide)
    low_54_triple_6581 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 6653 through 6701. -/
theorem low_54_triple_6701 :
    directScore lowRow54 3 6701 = 28976805586008045957791814780573979920110752571 := by
  exact direct_score_update (by decide)
    low_54_triple_6653 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
