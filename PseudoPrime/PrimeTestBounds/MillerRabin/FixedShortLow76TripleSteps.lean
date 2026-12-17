/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow76TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow36
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 76 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow76 57793 58049 = 31078026869355504929758329871279853124712260 ∧
      directGain lowRow76 58049 58309 = 35141190946768296181972044638459089378140822 ∧
      directGain lowRow76 58309 58579 = 36345387969775011045088736358633149275953602 ∧
      directGain lowRow76 58579 58889 = 29194008554410571162999181124484831073309178 ∧
      directGain lowRow76 58889 59123 = 40077146467278186937258745649373081970197790 ∧
      directGain lowRow76 59123 59453 = 45334071173146013728786246127976221442153772 ∧
      directGain lowRow76 59453 59833 = 47750663981940951168475531158598277294567358 ∧
      directGain lowRow76 59833 60223 = 43301894199375936330126585999669977843690682 ∧
      directGain lowRow76 60223 60589 = 34943164440279502116324591634856825987906390 ∧
      directGain lowRow76 60589 60889 = 40056148397451997232742407680024931206161510 ∧
      directGain lowRow76 60889 61223 = 35825632250604387961657340209048680134914750 ∧
      directGain lowRow76 61223 61519 = 35573817878970052597071673612266145688874200 ∧
      directGain lowRow76 61519 61819 = 36692201337345039829079416651081893386552470 ∧
      directGain lowRow76 61819 62131 = 36453155430147247579364746791581080800190880 ∧
      directGain lowRow76 62131 62423 = 31072396629778293554014780597777521627813390 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 57793) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 58049) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 58309) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 58579) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 58889) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 59123) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 59453) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 59833) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 60223) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 60589) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 60889) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 61223) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 61519) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 61819) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 62131) _]
  decide +kernel

/-- Update the triple score by adding bases above 57793 through 58049. -/
theorem low_76_triple_58049 :
    directScore lowRow76 3 58049 = 60006746296474636359184904861678086512926598629 := by
  exact direct_score_update (by decide) low_76_triple_57793 gains0.1 (by decide)

/-- Update the triple score by adding bases above 58049 through 58309. -/
theorem low_76_triple_58309 :
    directScore lowRow76 3 58309 = 60147311060261709543912793040231922870439161917 := by
  exact direct_score_update (by decide) low_76_triple_58049 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 58309 through 58579. -/
theorem low_76_triple_58579 :
    directScore lowRow76 3 58579 = 60292692612140809588093147985666455467542976325 := by
  exact direct_score_update (by decide) low_76_triple_58309 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 58579 through 58889. -/
theorem low_76_triple_58889 :
    directScore lowRow76 3 58889 = 60409468646358451872745144710164394791836213037 := by
  exact direct_score_update (by decide) low_76_triple_58579 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 58889 through 59123. -/
theorem low_76_triple_59123 :
    directScore lowRow76 3 59123 = 60569777232227564620494179692761887119717004197 := by
  exact direct_score_update (by decide) low_76_triple_58889 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 59123 through 59453. -/
theorem low_76_triple_59453 :
    directScore lowRow76 3 59453 = 60751113516920148675409324677273792005485619285 := by
  exact direct_score_update (by decide) low_76_triple_59123 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 59453 through 59833. -/
theorem low_76_triple_59833 :
    directScore lowRow76 3 59833 = 60942116172847912480083226801908185114663888717 := by
  exact direct_score_update (by decide) low_76_triple_59453 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 59833 through 60223. -/
theorem low_76_triple_60223 :
    directScore lowRow76 3 60223 = 61115323749645416225403733145906865026038651445 := by
  exact direct_score_update (by decide) low_76_triple_59833 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 60223 through 60589. -/
theorem low_76_triple_60589 :
    directScore lowRow76 3 60589 = 61255096407406534233869031512446292329990277005 := by
  exact direct_score_update (by decide) low_76_triple_60223 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 60589 through 60889. -/
theorem low_76_triple_60889 :
    directScore lowRow76 3 60889 = 61415321000996342222800001143166392054814923045 := by
  exact direct_score_update (by decide) low_76_triple_60589 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 60889 through 61223. -/
theorem low_76_triple_61223 :
    directScore lowRow76 3 61223 = 61558623529998759774646630504002586775354582045 := by
  exact direct_score_update (by decide) low_76_triple_60889 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 61223 through 61519. -/
theorem low_76_triple_61519 :
    directScore lowRow76 3 61519 = 61700918801514639985034917198451651358110078845 := by
  exact
    direct_score_update (by decide) low_76_triple_61223 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 61519 through 61819. -/
theorem low_76_triple_61819 :
    directScore lowRow76 3 61819 = 61847687606864020144351234865055978931656288725 := by
  exact
    direct_score_update (by decide) low_76_triple_61519 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 61819 through 62131. -/
theorem low_76_triple_62131 :
    directScore lowRow76 3 62131 = 61993500228584609134668693852222303254857052245 := by
  exact
    direct_score_update (by decide) low_76_triple_61819 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (by decide)

/-- Update the triple score by adding bases above 62131 through 62423. -/
theorem low_76_triple_62423 :
    directScore lowRow76 3 62423 = 62117789815103722308884752974613413341368305805 := by
  exact
    direct_score_update (by decide) low_76_triple_62131 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (by decide)

private theorem gains15 :
    directGain lowRow76 62423 62701 = 32174347387823759193299570550393304172747000 ∧
      directGain lowRow76 62701 62971 = 28160627036622619745889863558790809142612090 ∧
      directGain lowRow76 62971 63211 = 25478640570006171225095901095535189090233680 ∧
      directGain lowRow76 63211 63421 = 26619782581221945728242299600111183193670830 ∧
      directGain lowRow76 63421 63659 = 31559473878846176599388462904364950526287220 ∧
      directGain lowRow76 63659 63929 = 35185521890686094419652446948960976830537580 ∧
      directGain lowRow76 63929 64231 = 28726453351262052253105418682684127666458700 ∧
      directGain lowRow76 64231 64453 = 21127296547448130399414316012538745107865610 ∧
      directGain lowRow76 64453 64663 = 21033104677483596796205969364325337991762640 ∧
      directGain lowRow76 64663 64817 = 14799091825358652424618618029284751345574920 ∧
      directGain lowRow76 64817 64969 = 15983500660321017412671221374833115137848620 ∧
      directGain lowRow76 64969 65101 = 14712599895651603954740508963817999120890250 ∧
      directGain lowRow76 65101 65213 = 15904508922153193044339091372106020252550260 ∧
      directGain lowRow76 65213 65371 = 14639558120820327725380943332001951787593230 ∧
      directGain lowRow76 65371 65497 = 13386575157522234004583990271535783905370500 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 62423) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 62701) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 62971) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 63211) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 63421) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 63659) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 63929) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 64231) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 64453) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 64663) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 64817) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 64969) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 65101) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 65213) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 65371) _]
  decide +kernel

/-- Update the triple score by adding bases above 62423 through 62701. -/
theorem low_76_triple_62701 :
    directScore lowRow76 3 62701 = 62246487204655017345657951256814986558059293805 := by
  exact direct_score_update (by decide) low_76_triple_62423 gains15.1 (by decide)

/-- Update the triple score by adding bases above 62701 through 62971. -/
theorem low_76_triple_62971 :
    directScore lowRow76 3 62971 = 62359129712801507824641510711050149794629742165 := by
  exact direct_score_update (by decide) low_76_triple_62701 gains15.2.1 (by decide)

/-- Update the triple score by adding bases above 62971 through 63211. -/
theorem low_76_triple_63211 :
    directScore lowRow76 3 63211 = 62461044275081532509541894315432290550990676885 := by
  exact direct_score_update (by decide) low_76_triple_62971 gains15.2.2.1 (by decide)

/-- Update the triple score by adding bases above 63211 through 63421. -/
theorem low_76_triple_63421 :
    directScore lowRow76 3 63421 = 62567523405406420292454863513832735283765360205 := by
  exact direct_score_update (by decide) low_76_triple_63211 gains15.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 63421 through 63659. -/
theorem low_76_triple_63659 :
    directScore lowRow76 3 63659 = 62693761300921804998852417365450195085870509085 := by
  exact direct_score_update (by decide) low_76_triple_63421 gains15.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 63659 through 63929. -/
theorem low_76_triple_63929 :
    directScore lowRow76 3 63929 = 62834503388484549376531027153246038993192659405 := by
  exact direct_score_update (by decide) low_76_triple_63659 gains15.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 63929 through 64231. -/
theorem low_76_triple_64231 :
    directScore lowRow76 3 64231 = 62949409201889597585543448827976775503858494205 := by
  exact direct_score_update (by decide) low_76_triple_63929 gains15.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 64231 through 64453. -/
theorem low_76_triple_64453 :
    directScore lowRow76 3 64453 = 63033918388079390107141106092026930484289956645 := by
  exact direct_score_update (by decide) low_76_triple_64231 gains15.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 64453 through 64663. -/
theorem low_76_triple_64663 :
    directScore lowRow76 3 64663 = 63118050806789324494325929969484231836257007205 := by
  exact direct_score_update (by decide) low_76_triple_64453 gains15.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 64663 through 64817. -/
theorem low_76_triple_64817 :
    directScore lowRow76 3 64817 = 63177247174090759104024404441601370841639306885 := by
  exact direct_score_update (by decide) low_76_triple_64663 gains15.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 64817 through 64969. -/
theorem low_76_triple_64969 :
    directScore lowRow76 3 64969 = 63241181176732043173675089327100703302190701365 := by
  exact
    direct_score_update (by decide) low_76_triple_64817 gains15.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 64969 through 65101. -/
theorem low_76_triple_65101 :
    directScore lowRow76 3 65101 = 63300031576314649589494051362955975298674262365 := by
  exact
    direct_score_update (by decide) low_76_triple_64969 gains15.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 65101 through 65213. -/
theorem low_76_triple_65213 :
    directScore lowRow76 3 65213 = 63363649612003262361671407728444399379684463405 := by
  exact
    direct_score_update (by decide) low_76_triple_65101 gains15.2.2.2.2.2.2.2.2.2.2.2.2.1
      (by decide)

/-- Update the triple score by adding bases above 65213 through 65371. -/
theorem low_76_triple_65371 :
    directScore lowRow76 3 65371 = 63422207844486543672572931501772407186834836325 := by
  exact
    direct_score_update (by decide) low_76_triple_65213 gains15.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (by decide)

/-- Update the triple score by adding bases above 65371 through 65497. -/
theorem low_76_triple_65497 :
    directScore lowRow76 3 65497 = 63475754145116632608591267462858550322456318325 := by
  exact
    direct_score_update (by decide) low_76_triple_65371 gains15.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
