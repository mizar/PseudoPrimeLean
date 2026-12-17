/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow65TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow36
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 65 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow65 14851 14929 = 28044709705040360571860431528452571222033272 ∧
    directGain lowRow65 14929 15017 = 27878471117485318854327256739626293867383256 ∧
    directGain lowRow65 15017 15091 = 24220873925593064515781455899775682804165400 ∧
    directGain lowRow65 15091 15161 = 27549660236542685096435982383834098172820432 ∧
    directGain lowRow65 15161 15241 = 27390211572909874223295607023725168423834184 ∧
    directGain lowRow65 15241 15331 = 44230643194954177237463717340712985013116568 ∧
    directGain lowRow65 15331 15461 = 47251639872069635867864840514682687662361296 ∧
    directGain lowRow65 15461 15601 = 43449185455268427432040802226796493034900624 ∧
    directGain lowRow65 15601 15733 = 49654204577053725720436736479060286375654736 ∧
    directGain lowRow65 15733 15881 = 52454955767111521731641617937604922331402568 ∧
    directGain lowRow65 15881 16033 = 48645422043015029850926303253362758078585128 ∧
    directGain lowRow65 16033 16189 = 54492055736886863395178186979506492946814056 ∧
    directGain lowRow65 16189 16349 = 44357673482680069332006968639949707023649688 ∧
    directGain lowRow65 16349 16487 = 46997020768926254006151727111083866224178646 ∧
    directGain lowRow65 16487 16633 = 40304370451346682797047309557151115746027188 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 14851) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 14929) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 15017) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 15091) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 15161) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 15241) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 15331) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 15461) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 15601) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 15733) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 15881) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 16033) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 16189) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 16349) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 16487) _]
  decide +kernel

/-- Update the triple score by adding bases above 14851 through 14929. -/
theorem low_65_triple_14929 :
    directScore lowRow65 3 14929 = 42873084787433483065873339211610960170328070425 := by
  exact direct_score_update (by decide)
    low_65_triple_14851 gains0.1 (by decide)

/-- Update the triple score by adding bases above 14929 through 15017. -/
theorem low_65_triple_15017 :
    directScore lowRow65 3 15017 = 42984598671903424341290648238569465345797603449 := by
  exact direct_score_update (by decide)
    low_65_triple_14929 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 15017 through 15091. -/
theorem low_65_triple_15091 :
    directScore lowRow65 3 15091 = 43081482167605796599353774062168568077014265049 := by
  exact direct_score_update (by decide)
    low_65_triple_15017 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 15091 through 15161. -/
theorem low_65_triple_15161 :
    directScore lowRow65 3 15161 = 43191680808551967339739517991703904469705546777 := by
  exact direct_score_update (by decide)
    low_65_triple_15091 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 15161 through 15241. -/
theorem low_65_triple_15241 :
    directScore lowRow65 3 15241 = 43301241654843606836632700419798805143400883513 := by
  exact direct_score_update (by decide)
    low_65_triple_15161 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 15241 through 15331. -/
theorem low_65_triple_15331 :
    directScore lowRow65 3 15331 = 43478164227623423545582555289161657083453349785 := by
  exact direct_score_update (by decide)
    low_65_triple_15241 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 15331 through 15461. -/
theorem low_65_triple_15461 :
    directScore lowRow65 3 15461 = 43667170787111702089054014651220387834102794969 := by
  exact direct_score_update (by decide)
    low_65_triple_15331 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 15461 through 15601. -/
theorem low_65_triple_15601 :
    directScore lowRow65 3 15601 = 43840967528932775798782177860127573806242397465 := by
  exact direct_score_update (by decide)
    low_65_triple_15461 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 15601 through 15733. -/
theorem low_65_triple_15733 :
    directScore lowRow65 3 15733 = 44039584347240990701663924806043814951745016409 := by
  exact direct_score_update (by decide)
    low_65_triple_15601 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 15733 through 15881. -/
theorem low_65_triple_15881 :
    directScore lowRow65 3 15881 = 44249404170309436788590491277794234641070626681 := by
  exact direct_score_update (by decide)
    low_65_triple_15733 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 15881 through 16033. -/
theorem low_65_triple_16033 :
    directScore lowRow65 3 16033 = 44443985858481496907994196490807685673384967193 := by
  exact direct_score_update (by decide)
    low_65_triple_15881 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 16033 through 16189. -/
theorem low_65_triple_16189 :
    directScore lowRow65 3 16189 = 44661954081429044361574909238725711645172223417 := by
  exact direct_score_update (by decide)
    low_65_triple_16033 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 16189 through 16349. -/
theorem low_65_triple_16349 :
    directScore lowRow65 3 16349 = 44839384775359764638902937113285510473266822169 := by
  exact direct_score_update (by decide)
    low_65_triple_16189 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 16349 through 16487. -/
theorem low_65_triple_16487 :
    directScore lowRow65 3 16487 = 45027372858435469654927544021729845938163536753 := by
  exact direct_score_update (by decide)
    low_65_triple_16349 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 16487 through 16633. -/
theorem low_65_triple_16633 :
    directScore lowRow65 3 16633 = 45188590340240856386115733259958450401147645505 := by
  exact direct_score_update (by decide)
    low_65_triple_16487 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

private theorem gains15 :
    directGain lowRow65 16633 16759 = 39947291052758669989398687869331780220897518 ∧
    directGain lowRow65 16759 16883 = 30433284335863337535561572940953151755460030 ∧
    directGain lowRow65 16883 16979 = 30223468062240398665410225704812011494682312 ∧
    directGain lowRow65 16979 17053 = 33032510547090445436730008465867454586407624 ∧
    directGain lowRow65 17053 17167 = 26837089173589813324799437097642726696531544 ∧
    directGain lowRow65 17167 17257 = 26663221115392012766233281110267955595366260 ∧
    directGain lowRow65 17257 17341 = 23529415603041462183719287834037711772201144 ∧
    directGain lowRow65 17341 17419 = 29262915489128539531953959743661279434808196 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 16633) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 16759) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 16883) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 16979) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 17053) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 17167) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 17257) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 17341) _]
  decide +kernel

/-- Update the triple score by adding bases above 16633 through 16759. -/
theorem low_65_triple_16759 :
    directScore lowRow65 3 16759 = 45348379504451891066073328011435777522031235577 := by
  exact direct_score_update (by decide)
    low_65_triple_16633 gains15.1 (by decide)

/-- Update the triple score by adding bases above 16759 through 16883. -/
theorem low_65_triple_16883 :
    directScore lowRow65 3 16883 = 45470112641795344416215574303199590129053075697 := by
  exact direct_score_update (by decide)
    low_65_triple_16759 gains15.2.1 (by decide)

/-- Update the triple score by adding bases above 16883 through 16979. -/
theorem low_65_triple_16979 :
    directScore lowRow65 3 16979 = 45591006514044306010877215206018838175031804945 := by
  exact direct_score_update (by decide)
    low_65_triple_16883 gains15.2.2.1 (by decide)

/-- Update the triple score by adding bases above 16979 through 17053. -/
theorem low_65_triple_17053 :
    directScore lowRow65 3 17053 = 45723136556232667792624135239882307993377435441 := by
  exact direct_score_update (by decide)
    low_65_triple_16979 gains15.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 17053 through 17167. -/
theorem low_65_triple_17167 :
    directScore lowRow65 3 17167 = 45830484912927027045923332988272878900163561617 := by
  exact direct_score_update (by decide)
    low_65_triple_17053 gains15.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 17167 through 17257. -/
theorem low_65_triple_17257 :
    directScore lowRow65 3 17257 = 45937137797388595096988266112713950722545026657 := by
  exact direct_score_update (by decide)
    low_65_triple_17167 gains15.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 17257 through 17341. -/
theorem low_65_triple_17341 :
    directScore lowRow65 3 17341 = 46031255459800760945723143264050101569633831233 := by
  exact direct_score_update (by decide)
    low_65_triple_17257 gains15.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 17341 through 17419. -/
theorem low_65_triple_17419 :
    directScore lowRow65 3 17419 = 46148307121757275103850959103024746687373064017 := by
  exact direct_score_update (by decide)
    low_65_triple_17341 gains15.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
