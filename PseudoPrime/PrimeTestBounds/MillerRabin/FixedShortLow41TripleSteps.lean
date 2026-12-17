/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow41TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow36
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 41 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow41 2377 2399 = 39684150262400532129368926939753897833132932 ∧
    directGain lowRow41 2399 2447 = 46819926924433798448881307113886101674819084 ∧
    directGain lowRow41 2447 2477 = 30697619819270481708920401433959522663682276 ∧
    directGain lowRow41 2477 2531 = 22555276347654002360845979413594737425483509 ∧
    directGain lowRow41 2531 2557 = 37137104150179477880993100633241609781185318 ∧
    directGain lowRow41 2557 2593 = 21921186988789353785522236860890355730185838 ∧
    directGain lowRow41 2593 2621 = 21672826886296807064088510208704265796230908 ∧
    directGain lowRow41 2621 2633 = 7173719075877285187180047259278472028264341 ∧
    directGain lowRow41 2633 2647 = 7133289963576081535640798562703065532646259 ∧
    directGain lowRow41 2647 2659 = 14203528849092478585775997417426609808255129 ∧
    directGain lowRow41 2659 2677 = 21200073711286459164326926410107056940405159 ∧
    directGain lowRow41 2677 2699 = 35053435279679043581647311106776624773783639 ∧
    directGain lowRow41 2699 2731 = 41593989262034804426967419801787992943289575 ∧
    directGain lowRow41 2731 2777 = 34127783806864497214273612287050585566821120 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2377) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2399) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2447) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2477) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2531) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2557) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2593) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2621) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2633) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2647) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2659) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2677) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2699) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2731) _]
  decide +kernel

/-- Update the triple score by adding bases above 2377 through 2399. -/
theorem low_41_triple_2399 :
    directScore lowRow41 3 2399 = 19888605186692120152188442743634838706706766178 := by
  exact direct_score_update (by decide)
    low_41_triple_2377 gains0.1 (by decide)

/-- Update the triple score by adding bases above 2399 through 2447. -/
theorem low_41_triple_2447 :
    directScore lowRow41 3 2447 = 20075884894389855345983967972090383113406042514 := by
  exact direct_score_update (by decide)
    low_41_triple_2399 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 2447 through 2477. -/
theorem low_41_triple_2477 :
    directScore lowRow41 3 2477 = 20198675373666937272819649577826221204060771618 := by
  exact direct_score_update (by decide)
    low_41_triple_2447 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 2477 through 2531. -/
theorem low_41_triple_2531 :
    directScore lowRow41 3 2531 = 20288896479057553282263033495480600153762705654 := by
  exact direct_score_update (by decide)
    low_41_triple_2477 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 2531 through 2557. -/
theorem low_41_triple_2557 :
    directScore lowRow41 3 2557 = 20437444895658271193787005898013566592887446926 := by
  exact direct_score_update (by decide)
    low_41_triple_2531 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 2557 through 2593. -/
theorem low_41_triple_2593 :
    directScore lowRow41 3 2593 = 20525129643613428608929094845457128015808190278 := by
  exact direct_score_update (by decide)
    low_41_triple_2557 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 2593 through 2621. -/
theorem low_41_triple_2621 :
    directScore lowRow41 3 2621 = 20611820951158615837185448886291945078993113910 := by
  exact direct_score_update (by decide)
    low_41_triple_2593 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 2621 through 2633. -/
theorem low_41_triple_2633 :
    directScore lowRow41 3 2633 = 20640515827462124977934169075329058967106171274 := by
  exact direct_score_update (by decide)
    low_41_triple_2621 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 2633 through 2647. -/
theorem low_41_triple_2647 :
    directScore lowRow41 3 2647 = 20669048987316429304076732269579871229236756310 := by
  exact direct_score_update (by decide)
    low_41_triple_2633 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 2647 through 2659. -/
theorem low_41_triple_2659 :
    directScore lowRow41 3 2659 = 20725863102712799218419836259249577668469776826 := by
  exact direct_score_update (by decide)
    low_41_triple_2647 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 2659 through 2677. -/
theorem low_41_triple_2677 :
    directScore lowRow41 3 2677 = 20810663397557945055077143964890005896231397462 := by
  exact direct_score_update (by decide)
    low_41_triple_2659 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 2677 through 2699. -/
theorem low_41_triple_2699 :
    directScore lowRow41 3 2699 = 20950877138676661229403733209317112395326532018 := by
  exact direct_score_update (by decide)
    low_41_triple_2677 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 2699 through 2731. -/
theorem low_41_triple_2731 :
    directScore lowRow41 3 2731 = 21117253095724800447111602888524264367099690318 := by
  exact direct_score_update (by decide)
    low_41_triple_2699 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 2731 through 2777. -/
theorem low_41_triple_2777 :
    directScore lowRow41 3 2777 = 21253764230952258435968697337672466709366974798 := by
  exact direct_score_update (by decide)
    low_41_triple_2731 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
