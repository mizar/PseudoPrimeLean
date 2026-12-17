/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow83TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow78
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 83 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow83 43117 43331 = 24345981563206991524412312036601662740924315 ∧
    directGain lowRow83 43331 43577 = 24194540694049238620743885861795851647711440 ∧
    directGain lowRow83 43577 43759 = 25488747669774628472401898459631494872239755 ∧
    directGain lowRow83 43759 43969 = 25344315737613813958235212032004850198938265 ∧
    directGain lowRow83 43969 44159 = 29415273703835592024579989410092582273361830 ∧
    directGain lowRow83 44159 44389 = 30641955470915558349046112652184626472344101 ∧
    directGain lowRow83 44389 44641 = 30424515765520571188560079513179672887352988 ∧
    directGain lowRow83 44641 44879 = 31620360019187294122170868087910643421746787 ∧
    directGain lowRow83 44879 45137 = 31409808977645211461324039332857752315940186 ∧
    directGain lowRow83 45137 45377 = 29835815805586190885551175510658883989596358 ∧
    directGain lowRow83 45377 45613 = 26953037257560338453011909023045512793495991 ∧
    directGain lowRow83 45613 45841 = 28125455309391305258053253770443813175777083 ∧
    directGain lowRow83 45841 46061 = 22636551241891477471906191292291811385496267 ∧
    directGain lowRow83 46061 46237 = 22519878094061790283470084210200643445389262 ∧
    directGain lowRow83 46237 46411 = 18462662566153871836774245329925720242261270 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 43117) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 43331) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 43577) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 43759) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 43969) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 44159) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 44389) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 44641) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 44879) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 45137) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 45377) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 45613) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 45841) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 46061) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 46237) _]
  decide +kernel

/-- Update the triple score by adding bases above 43117 through 43331. -/
theorem low_83_triple_43331 :
    directScore lowRow83 3 43331 = 46391298738979655845635668421811699393976821840 := by
  exact direct_score_update (by decide)
    low_83_triple_43117 gains0.1 (by decide)

/-- Update the triple score by adding bases above 43331 through 43577. -/
theorem low_83_triple_43577 :
    directScore lowRow83 3 43577 = 46488076901755852800118643965258882800567667600 := by
  exact direct_score_update (by decide)
    low_83_triple_43331 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 43577 through 43759. -/
theorem low_83_triple_43759 :
    directScore lowRow83 3 43759 = 46590031892434951314008251559097408780056626620 := by
  exact direct_score_update (by decide)
    low_83_triple_43577 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 43759 through 43969. -/
theorem low_83_triple_43969 :
    directScore lowRow83 3 43969 = 46691409155385406569841192407225428180852379680 := by
  exact direct_score_update (by decide)
    low_83_triple_43759 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 43969 through 44159. -/
theorem low_83_triple_44159 :
    directScore lowRow83 3 44159 = 46809070250200748937939512364865798509945827000 := by
  exact direct_score_update (by decide)
    low_83_triple_43969 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 44159 through 44389. -/
theorem low_83_triple_44389 :
    directScore lowRow83 3 44389 = 46931638072084411171335696815474537015835203404 := by
  exact direct_score_update (by decide)
    low_83_triple_44159 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 44389 through 44641. -/
theorem low_83_triple_44641 :
    directScore lowRow83 3 44641 = 47053336135146493456089937133527255707384615356 := by
  exact direct_score_update (by decide)
    low_83_triple_44389 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 44641 through 44879. -/
theorem low_83_triple_44879 :
    directScore lowRow83 3 44879 = 47179817575223242632578620605878898281071602504 := by
  exact direct_score_update (by decide)
    low_83_triple_44641 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 44879 through 45137. -/
theorem low_83_triple_45137 :
    directScore lowRow83 3 45137 = 47305456811133823478423916763210329290335363248 := by
  exact direct_score_update (by decide)
    low_83_triple_44879 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 45137 through 45377. -/
theorem low_83_triple_45377 :
    directScore lowRow83 3 45377 = 47424800074356168241966121465252964826293748680 := by
  exact direct_score_update (by decide)
    low_83_triple_45137 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 45377 through 45613. -/
theorem low_83_triple_45613 :
    directScore lowRow83 3 45613 = 47532612223386409595778169101345146877467732644 := by
  exact direct_score_update (by decide)
    low_83_triple_45377 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 45613 through 45841. -/
theorem low_83_triple_45841 :
    directScore lowRow83 3 45841 = 47645114044623974816810382116426922130170840976 := by
  exact direct_score_update (by decide)
    low_83_triple_45613 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 45841 through 46061. -/
theorem low_83_triple_46061 :
    directScore lowRow83 3 46061 = 47735660249591540726698006881596089375712826044 := by
  exact direct_score_update (by decide)
    low_83_triple_45841 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 46061 through 46237. -/
theorem low_83_triple_46237 :
    directScore lowRow83 3 46237 = 47825739761967787887831887218436891949494383092 := by
  exact direct_score_update (by decide)
    low_83_triple_46061 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 46237 through 46411. -/
theorem low_83_triple_46411 :
    directScore lowRow83 3 46411 = 47899590412232403375178984199756594830463428172 := by
  exact direct_score_update (by decide)
    low_83_triple_46237 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

private theorem gains15 :
    directGain lowRow83 46411 46573 = 21004736526845419136064483661208360711450841 ∧
    directGain lowRow83 46573 46751 = 23524863646933894091626490716351019789826561 ∧
    directGain lowRow83 46751 46933 = 22116477481286175303857942821674287470290408 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 46411) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 46573) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 46751) _]
  decide +kernel

/-- Update the triple score by adding bases above 46411 through 46573. -/
theorem low_83_triple_46573 :
    directScore lowRow83 3 46573 = 47983609358339785051723242134401428273309231536 := by
  exact direct_score_update (by decide)
    low_83_triple_46411 gains15.1 (by decide)

/-- Update the triple score by adding bases above 46573 through 46751. -/
theorem low_83_triple_46751 :
    directScore lowRow83 3 46751 = 48077708812927520628089748097266832352468537780 := by
  exact direct_score_update (by decide)
    low_83_triple_46573 gains15.2.1 (by decide)

/-- Update the triple score by adding bases above 46751 through 46933. -/
theorem low_83_triple_46933 :
    directScore lowRow83 3 46933 = 48166174722852665329305179868553529502349699412 := by
  exact direct_score_update (by decide)
    low_83_triple_46751 gains15.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
