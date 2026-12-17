/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow81TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow78
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 81 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow81 9209 9277 = 30558459343978695789102250601261236093064600 ∧
    directGain lowRow81 9277 9323 = 30350285004897371971526106598404201389986800 ∧
    directGain lowRow81 9323 9391 = 35173419068389133504363336909627684966475240 ∧
    directGain lowRow81 9391 9461 = 49855390389381779633886498088101927784729000 ∧
    directGain lowRow81 9461 9551 = 59267434006774221521081582242874958268627720 ∧
    directGain lowRow81 9551 9661 = 48709320353085011042678682759761805359033160 ∧
    directGain lowRow81 9661 9769 = 57795783033600852391138744945514232204868920 ∧
    directGain lowRow81 9769 9883 = 66614779139457162771322104483584751235573880 ∧
    directGain lowRow81 9883 10009 = 56358039876181653852789417479157438857521158 ∧
    directGain lowRow81 10009 10111 = 50880618373373633024571539217887458485107738 ∧
    directGain lowRow81 10111 10223 = 54925076235483810559510455605226395252788040 ∧
    directGain lowRow81 10223 10337 = 67737874380221836760294664240970256292433998 ∧
    directGain lowRow81 10337 10477 = 57854394252536802143385552470565137508299074 ∧
    directGain lowRow81 10477 10597 = 43924180721760781076715424604943146386302792 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 9209) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 9277) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 9323) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 9391) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 9461) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 9551) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 9661) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 9769) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 9883) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 10009) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 10111) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 10223) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 10337) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 10477) _]
  decide +kernel

/-- Update the triple score by adding bases above 9209 through 9277. -/
theorem low_81_triple_9277 :
    directScore lowRow81 3 9277 = 40846489278806255365990755440030904142694453485 := by
  exact direct_score_update (by decide)
    low_81_triple_9209 gains0.1 (by decide)

/-- Update the triple score by adding bases above 9277 through 9323. -/
theorem low_81_triple_9323 :
    directScore lowRow81 3 9323 = 40967890418825844853876859866424520948254400685 := by
  exact direct_score_update (by decide)
    low_81_triple_9277 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 9323 through 9391. -/
theorem low_81_triple_9391 :
    directScore lowRow81 3 9391 = 41108584095099401387894313214063031688120301645 := by
  exact direct_score_update (by decide)
    low_81_triple_9323 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 9391 through 9461. -/
theorem low_81_triple_9461 :
    directScore lowRow81 3 9461 = 41308005656656928506429859206415439399259217645 := by
  exact direct_score_update (by decide)
    low_81_triple_9391 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 9461 through 9551. -/
theorem low_81_triple_9551 :
    directScore lowRow81 3 9551 = 41545075392684025392514185535386939232333728525 := by
  exact direct_score_update (by decide)
    low_81_triple_9461 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 9551 through 9661. -/
theorem low_81_triple_9661 :
    directScore lowRow81 3 9661 = 41739912674096365436684900266425986453769861165 := by
  exact direct_score_update (by decide)
    low_81_triple_9551 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 9661 through 9769. -/
theorem low_81_triple_9769 :
    directScore lowRow81 3 9769 = 41971095806230768846249455246208043382589336845 := by
  exact direct_score_update (by decide)
    low_81_triple_9661 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 9769 through 9883. -/
theorem low_81_triple_9883 :
    directScore lowRow81 3 9883 = 42237554922788597497334743664142382387531632365 := by
  exact direct_score_update (by decide)
    low_81_triple_9769 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 9883 through 10009. -/
theorem low_81_triple_10009 :
    directScore lowRow81 3 10009 = 42462987082293324112745901334059012142961716997 := by
  exact direct_score_update (by decide)
    low_81_triple_9883 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 10009 through 10111. -/
theorem low_81_triple_10111 :
    directScore lowRow81 3 10111 = 42666509555786818644844187490930561976902147949 := by
  exact direct_score_update (by decide)
    low_81_triple_10009 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 10111 through 10223. -/
theorem low_81_triple_10223 :
    directScore lowRow81 3 10223 = 42886209860728753887082229313351467557913300109 := by
  exact direct_score_update (by decide)
    low_81_triple_10111 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 10223 through 10337. -/
theorem low_81_triple_10337 :
    directScore lowRow81 3 10337 = 43157161358249641234123407970315348583083036101 := by
  exact direct_score_update (by decide)
    low_81_triple_10223 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 10337 through 10477. -/
theorem low_81_triple_10477 :
    directScore lowRow81 3 10477 = 43388578935259788442696950180197609133116232397 := by
  exact direct_score_update (by decide)
    low_81_triple_10337 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 10477 through 10597. -/
theorem low_81_triple_10597 :
    directScore lowRow81 3 10597 = 43564275658146831567003811878617381718661443565 := by
  exact direct_score_update (by decide)
    low_81_triple_10477 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
