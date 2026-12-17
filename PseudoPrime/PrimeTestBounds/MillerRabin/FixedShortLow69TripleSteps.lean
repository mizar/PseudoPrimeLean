/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow69TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow36
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 69 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow69 20173 20287 = 30950277426524845689376046959659773916735362 ∧
    directGain lowRow69 20287 20389 = 33826396799245672354873007083006818158400464 ∧
    directGain lowRow69 20389 20483 = 30593110111017559708892635838101827031191877 ∧
    directGain lowRow69 20483 20599 = 30403571579954581524178566780661184816235105 ∧
    directGain lowRow69 20599 20707 = 24171834421516501655018143066665557840876304 ∧
    directGain lowRow69 20707 20789 = 33064799146362659440838619091158540430814690 ∧
    directGain lowRow69 20789 20903 = 29864941467071598527040552702578696983126932 ∧
    directGain lowRow69 20903 21001 = 26740798546964793558116747494237492240773151 ∧
    directGain lowRow69 21001 21089 = 29578633500704025745282728529947356923836464 ∧
    directGain lowRow69 21089 21193 = 38208124912165686894182952656596494709234840 ∧
    directGain lowRow69 21193 21323 = 32116722316736600356338195751076435753069474 ∧
    directGain lowRow69 21323 21433 = 31912957398041712040886014094139561784075534 ∧
    directGain lowRow69 21433 21529 = 31716113360546308066899899199569838519587434 ∧
    directGain lowRow69 21529 21661 = 43014911819345563835315731255118084882197551 ∧
    directGain lowRow69 21661 21803 = 39832606592578624686894905701298749303292633 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 20173) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 20287) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 20389) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 20483) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 20599) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 20707) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 20789) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 20903) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 21001) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 21089) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 21193) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 21323) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 21433) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 21529) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 21661) _]
  decide +kernel

/-- Update the triple score by adding bases above 20173 through 20287. -/
theorem low_69_triple_20287 :
    directScore lowRow69 3 20287 = 50496340058835004689579083524670586755631216605 := by
  exact direct_score_update (by decide)
    low_69_triple_20173 gains0.1 (by decide)

/-- Update the triple score by adding bases above 20287 through 20389. -/
theorem low_69_triple_20389 :
    directScore lowRow69 3 20389 = 50631645646031987378998575553002614028264818461 := by
  exact direct_score_update (by decide)
    low_69_triple_20287 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 20389 through 20483. -/
theorem low_69_triple_20483 :
    directScore lowRow69 3 20483 = 50754018086476057617834146096355021336389585969 := by
  exact direct_score_update (by decide)
    low_69_triple_20389 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 20483 through 20599. -/
theorem low_69_triple_20599 :
    directScore lowRow69 3 20599 = 50875632372795875943930860363477666075654526389 := by
  exact direct_score_update (by decide)
    low_69_triple_20483 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 20599 through 20707. -/
theorem low_69_triple_20707 :
    directScore lowRow69 3 20707 = 50972319710481941950550932935744328307018031605 := by
  exact direct_score_update (by decide)
    low_69_triple_20599 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 20707 through 20789. -/
theorem low_69_triple_20789 :
    directScore lowRow69 3 20789 = 51104578907067392588314287412108962468741290365 := by
  exact direct_score_update (by decide)
    low_69_triple_20707 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 20789 through 20903. -/
theorem low_69_triple_20903 :
    directScore lowRow69 3 20903 = 51224038672935678982422449622919277256673798093 := by
  exact direct_score_update (by decide)
    low_69_triple_20789 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 20903 through 21001. -/
theorem low_69_triple_21001 :
    directScore lowRow69 3 21001 = 51331001867123538156654916612896227225636890697 := by
  exact direct_score_update (by decide)
    low_69_triple_20903 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 21001 through 21089. -/
theorem low_69_triple_21089 :
    directScore lowRow69 3 21089 = 51449316401126354259636047527016016653332236553 := by
  exact direct_score_update (by decide)
    low_69_triple_21001 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 21089 through 21193. -/
theorem low_69_triple_21193 :
    directScore lowRow69 3 21193 = 51602148900775017007212779337642402632169175913 := by
  exact direct_score_update (by decide)
    low_69_triple_21089 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 21193 through 21323. -/
theorem low_69_triple_21323 :
    directScore lowRow69 3 21323 = 51730615790041963408638132120646708375181453809 := by
  exact direct_score_update (by decide)
    low_69_triple_21193 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 21323 through 21433. -/
theorem low_69_triple_21433 :
    directScore lowRow69 3 21433 = 51858267619634130256801676177023266622317755945 := by
  exact direct_score_update (by decide)
    low_69_triple_21323 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 21433 through 21529. -/
theorem low_69_triple_21529 :
    directScore lowRow69 3 21529 = 51985132073076315489069275773821545976396105681 := by
  exact direct_score_update (by decide)
    low_69_triple_21433 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 21529 through 21661. -/
theorem low_69_triple_21661 :
    directScore lowRow69 3 21661 = 52157191720353697744410538698842018315924895885 := by
  exact direct_score_update (by decide)
    low_69_triple_21529 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 21661 through 21803. -/
theorem low_69_triple_21803 :
    directScore lowRow69 3 21803 = 52316522146724012243158118321647213313138066417 := by
  exact direct_score_update (by decide)
    low_69_triple_21661 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

private theorem gains15 :
    directGain lowRow69 21803 21943 = 39546750315232985623989045144846225712024492 ∧
    directGain lowRow69 21943 22079 = 42022430507445642611978096376820398646855391 ∧
    directGain lowRow69 22079 22229 = 41751935918492042074969235114320709157776310 ∧
    directGain lowRow69 22229 22381 = 41388646964632849965423892391754707720332380 ∧
    directGain lowRow69 22381 22511 = 32852236600665012402060313334072574327795480 ∧
    directGain lowRow69 22511 22643 = 35327640415535615803773922362182736685426380 ∧
    directGain lowRow69 22643 22769 = 37793324775787027054861399029809431645285530 ∧
    directGain lowRow69 22769 22901 = 32182095484830287218752828381187944640727310 ∧
    directGain lowRow69 22901 23021 = 31946181779973451426317233491836864660558030 ∧
    directGain lowRow69 23021 23131 = 37076919502315679792029600343075862472415340 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 21803) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 21943) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 22079) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 22229) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 22381) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 22511) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 22643) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 22769) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 22901) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 23021) _]
  decide +kernel

/-- Update the triple score by adding bases above 21803 through 21943. -/
theorem low_69_triple_21943 :
    directScore lowRow69 3 21943 = 52474709147984944185654074502226598215986164385 := by
  exact direct_score_update (by decide)
    low_69_triple_21803 gains15.1 (by decide)

/-- Update the triple score by adding bases above 21943 through 22079. -/
theorem low_69_triple_22079 :
    directScore lowRow69 3 22079 = 52642798870014726756101986887733879810573585949 := by
  exact direct_score_update (by decide)
    low_69_triple_21943 gains15.2.1 (by decide)

/-- Update the triple score by adding bases above 22079 through 22229. -/
theorem low_69_triple_22229 :
    directScore lowRow69 3 22229 = 52809806613688694924401863828191162647204691189 := by
  exact direct_score_update (by decide)
    low_69_triple_22079 gains15.2.2.1 (by decide)

/-- Update the triple score by adding bases above 22229 through 22381. -/
theorem low_69_triple_22381 :
    directScore lowRow69 3 22381 = 52975361201547226324263559397758181478086020709 := by
  exact direct_score_update (by decide)
    low_69_triple_22229 gains15.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 22381 through 22511. -/
theorem low_69_triple_22511 :
    directScore lowRow69 3 22511 = 53106770147949886373871800651094471775397202629 := by
  exact direct_score_update (by decide)
    low_69_triple_22381 gains15.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 22511 through 22643. -/
theorem low_69_triple_22643 :
    directScore lowRow69 3 22643 = 53248080709612028837086896340543202722138908149 := by
  exact direct_score_update (by decide)
    low_69_triple_22511 gains15.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 22643 through 22769. -/
theorem low_69_triple_22769 :
    directScore lowRow69 3 22769 = 53399254008715176945306341936662440448720050269 := by
  exact direct_score_update (by decide)
    low_69_triple_22643 gains15.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 22769 through 22901. -/
theorem low_69_triple_22901 :
    directScore lowRow69 3 22901 = 53527982390654498094181353250187192227282959509 := by
  exact direct_score_update (by decide)
    low_69_triple_22769 gains15.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 22901 through 23021. -/
theorem low_69_triple_23021 :
    directScore lowRow69 3 23021 = 53655767117774391899886622184154539685925191629 := by
  exact direct_score_update (by decide)
    low_69_triple_22901 gains15.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 23021 through 23131. -/
theorem low_69_triple_23131 :
    directScore lowRow69 3 23131 = 53804074795783654619054740585526843135814852989 := by
  exact direct_score_update (by decide)
    low_69_triple_23021 gains15.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
