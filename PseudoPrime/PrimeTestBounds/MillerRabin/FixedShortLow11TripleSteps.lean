/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow11TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 11 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow11 12503 12553 = 30640896989562963041701600102427779399090592 ∧
    directGain lowRow11 12553 12619 = 34828478930566213658089375499741696950366064 ∧
    directGain lowRow11 12619 12713 = 43247051221844118967866924077790121304158688 ∧
    directGain lowRow11 12713 12809 = 38596775156352939883157094688766132885804608 ∧
    directGain lowRow11 12809 12899 = 34043127845113218262752172182464729252337504 ∧
    directGain lowRow11 12899 12983 = 50674328428883007772866404392554479863174896 ∧
    directGain lowRow11 12983 13103 = 50234982624583343868341661149615872032289536 ∧
    directGain lowRow11 13103 13219 = 53866391183762794729219419693789425928681632 ∧
    directGain lowRow11 13219 13339 = 53280596364237059806703473102795276329266928 ∧
    directGain lowRow11 13339 13469 = 48631902511323753699050380691266861850012200 ∧
    directGain lowRow11 13469 13591 = 40148542849482954152925681514916387101535800 ∧
    directGain lowRow11 13591 13687 = 39763725543956560898549962368078265649453590 ∧
    directGain lowRow11 13687 13781 = 51324486327518640312382729345564432521883960 ∧
    directGain lowRow11 13781 13907 = 54686861372522237030894226181012124098724180 ∧
    directGain lowRow11 13907 14033 = 46403323173366943767770173507243097189141150 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 12503) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 12553) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 12619) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 12713) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 12809) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 12899) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 12983) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 13103) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 13219) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 13339) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 13469) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 13591) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 13687) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 13781) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 13907) _]
  decide +kernel

/-- Update the triple score by adding bases above 12503 through 12553. -/
theorem low_11_triple_12553 :
    directScore lowRow11 3 12553 = 45809768527183037633840904533829443156613951828 := by
  exact direct_score_update (by decide)
    low_11_triple_12503 gains0.1 (by decide)

/-- Update the triple score by adding bases above 12553 through 12619. -/
theorem low_11_triple_12619 :
    directScore lowRow11 3 12619 = 45949082442905302488473262035828409944415416084 := by
  exact direct_score_update (by decide)
    low_11_triple_12553 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 12619 through 12713. -/
theorem low_11_triple_12713 :
    directScore lowRow11 3 12713 = 46122070647792678964344729732139570429632050836 := by
  exact direct_score_update (by decide)
    low_11_triple_12619 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 12713 through 12809. -/
theorem low_11_triple_12809 :
    directScore lowRow11 3 12809 = 46276457748418090723877358110894634961175269268 := by
  exact direct_score_update (by decide)
    low_11_triple_12713 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 12809 through 12899. -/
theorem low_11_triple_12899 :
    directScore lowRow11 3 12899 = 46412630259798543596928366799624493878184619284 := by
  exact direct_score_update (by decide)
    low_11_triple_12809 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 12899 through 12983. -/
theorem low_11_triple_12983 :
    directScore lowRow11 3 12983 = 46615327573514075628019832417194711797637318868 := by
  exact direct_score_update (by decide)
    low_11_triple_12899 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 12983 through 13103. -/
theorem low_11_triple_13103 :
    directScore lowRow11 3 13103 = 46816267504012409003493199061793175285766477012 := by
  exact direct_score_update (by decide)
    low_11_triple_12983 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 13103 through 13219. -/
theorem low_11_triple_13219 :
    directScore lowRow11 3 13219 = 47031733068747460182410076740568332989481203540 := by
  exact direct_score_update (by decide)
    low_11_triple_13103 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 13219 through 13339. -/
theorem low_11_triple_13339 :
    directScore lowRow11 3 13339 = 47244855454204408421636890632979514094798271252 := by
  exact direct_score_update (by decide)
    low_11_triple_13219 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 13339 through 13469. -/
theorem low_11_triple_13469 :
    directScore lowRow11 3 13469 = 47439383064249703436433092155744581542198320052 := by
  exact direct_score_update (by decide)
    low_11_triple_13339 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 13469 through 13591. -/
theorem low_11_triple_13591 :
    directScore lowRow11 3 13591 = 47599977235647635253044794881804247090604463252 := by
  exact direct_score_update (by decide)
    low_11_triple_13469 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 13591 through 13687. -/
theorem low_11_triple_13687 :
    directScore lowRow11 3 13687 = 47759032137823461496638994731276560153202277612 := by
  exact direct_score_update (by decide)
    low_11_triple_13591 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 13687 through 13781. -/
theorem low_11_triple_13781 :
    directScore lowRow11 3 13781 = 47964330083133536057888525648658817883289813452 := by
  exact direct_score_update (by decide)
    low_11_triple_13687 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 13781 through 13907. -/
theorem low_11_triple_13907 :
    directScore lowRow11 3 13907 = 48183077528623625006012102553382866379684710172 := by
  exact direct_score_update (by decide)
    low_11_triple_13781 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 13907 through 14033. -/
theorem low_11_triple_14033 :
    directScore lowRow11 3 14033 = 48368690821317092781083183247411838768441274772 := by
  exact direct_score_update (by decide)
    low_11_triple_13907 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

private theorem gains15 :
    directGain lowRow11 14033 14153 = 38273337750790587391689623175786738076781390 ∧
    directGain lowRow11 14153 14249 = 30350967003824367827218799857080597925854400 ∧
    directGain lowRow11 14249 14323 = 22589231648177860960673958269898593577955980 ∧
    directGain lowRow11 14323 14369 = 14996174577921814660633831286849357162170450 ∧
    directGain lowRow11 14369 14411 = 18662947909189367404903501184976241133173110 ∧
    directGain lowRow11 14411 14461 = 26043536536361649461838592720632270470413630 ∧
    directGain lowRow11 14461 14519 = 14809123332336692057483829028596297919562980 ∧
    directGain lowRow11 14519 14563 = 29491918000376406016029616120355023333997190 ∧
    directGain lowRow11 14563 14633 = 21998187519109434557468579777878323830876560 ∧
    directGain lowRow11 14633 14683 = 18264757143015780291980496997290855109068790 ∧
    directGain lowRow11 14683 14737 = 21810276471838665144127458643811128340734920 ∧
    directGain lowRow11 14737 14783 = 28979151940100217549912023123026829939549918 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 14033) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 14153) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 14249) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 14323) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 14369) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 14411) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 14461) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 14519) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 14563) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 14633) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 14683) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 14737) _]
  decide +kernel

/-- Update the triple score by adding bases above 14033 through 14153. -/
theorem low_11_triple_14153 :
    directScore lowRow11 3 14153 = 48521784172320255130649941740114985720748400332 := by
  exact direct_score_update (by decide)
    low_11_triple_14033 gains15.1 (by decide)

/-- Update the triple score by adding bases above 14153 through 14249. -/
theorem low_11_triple_14249 :
    directScore lowRow11 3 14249 = 48643188040335552601958816939543308112451817932 := by
  exact direct_score_update (by decide)
    low_11_triple_14153 gains15.2.1 (by decide)

/-- Update the triple score by adding bases above 14249 through 14323. -/
theorem low_11_triple_14323 :
    directScore lowRow11 3 14323 = 48733544966928264045801512772622902486763641852 := by
  exact direct_score_update (by decide)
    low_11_triple_14249 gains15.2.2.1 (by decide)

/-- Update the triple score by adding bases above 14323 through 14369. -/
theorem low_11_triple_14369 :
    directScore lowRow11 3 14369 = 48793529665239951304444048097770299915412323652 := by
  exact direct_score_update (by decide)
    low_11_triple_14323 gains15.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 14369 through 14411. -/
theorem low_11_triple_14411 :
    directScore lowRow11 3 14411 = 48868181456876708774063662102510204879945016092 := by
  exact direct_score_update (by decide)
    low_11_triple_14369 gains15.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 14411 through 14461. -/
theorem low_11_triple_14461 :
    directScore lowRow11 3 14461 = 48972355603022155371911016473392733961826670612 := by
  exact direct_score_update (by decide)
    low_11_triple_14411 gains15.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 14461 through 14519. -/
theorem low_11_triple_14519 :
    directScore lowRow11 3 14519 = 49031592096351502140140951789507119153504922532 := by
  exact direct_score_update (by decide)
    low_11_triple_14461 gains15.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 14519 through 14563. -/
theorem low_11_triple_14563 :
    directScore lowRow11 3 14563 = 49149559768353007764205070253988539246840911292 := by
  exact direct_score_update (by decide)
    low_11_triple_14519 gains15.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 14563 through 14633. -/
theorem low_11_triple_14633 :
    directScore lowRow11 3 14633 = 49237552518429445502434944573100052542164417532 := by
  exact direct_score_update (by decide)
    low_11_triple_14563 gains15.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 14633 through 14683. -/
theorem low_11_triple_14683 :
    directScore lowRow11 3 14683 = 49310611547001508623602866561089215962600692692 := by
  exact direct_score_update (by decide)
    low_11_triple_14633 gains15.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 14683 through 14737. -/
theorem low_11_triple_14737 :
    directScore lowRow11 3 14737 = 49397852652888863284179376395664460475963632372 := by
  exact direct_score_update (by decide)
    low_11_triple_14683 gains15.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 14737 through 14783. -/
theorem low_11_triple_14783 :
    directScore lowRow11 3 14783 = 49513769260649264154379024488156567795721832044 := by
  exact direct_score_update (by decide)
    low_11_triple_14737 gains15.2.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
