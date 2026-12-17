/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow53TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow36
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 53 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow53 4973 5023 = 45209162051980283209675081859985304176646923 ∧
    directGain lowRow53 5023 5087 = 33478123890874961009895871581588252989464841 ∧
    directGain lowRow53 5087 5147 = 33135675214493079910940084095321951471586739 ∧
    directGain lowRow53 5147 5197 = 32709248106045120435822754904484600742944985 ∧
    directGain lowRow53 5197 5237 = 26966644784930438898146193159075234182450747 ∧
    directGain lowRow53 5237 5297 = 26683631745219164455664347976143501570595486 ∧
    directGain lowRow53 5297 5333 = 21176320338469514660613444177488837417498231 ∧
    directGain lowRow53 5333 5381 = 15743331224862808598031350335506653849502252 ∧
    directGain lowRow53 5381 5407 = 20832965726406188598441557630567676083890760 ∧
    directGain lowRow53 5407 5441 = 31059340688403475383482734813522925893281561 ∧
    directGain lowRow53 5441 5483 = 30801958837959242082418143967675520324153260 ∧
    directGain lowRow53 5483 5531 = 35581040985261646556031841296957299938394770 ∧
    directGain lowRow53 5531 5591 = 30148452271822643386811668431658738020620460 ∧
    directGain lowRow53 5591 5653 = 29725201549149273058930547287845741996926855 ∧
    directGain lowRow53 5653 5701 = 34426847294106010208863501192485150520423515 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 4973) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 5023) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 5087) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 5147) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 5197) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 5237) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 5297) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 5333) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 5381) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 5407) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 5441) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 5483) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 5531) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 5591) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 5653) _]
  decide +kernel

/-- Update the triple score by adding bases above 4973 through 5023. -/
theorem low_53_triple_5023 :
    directScore lowRow53 3 5023 = 26918808675047820619747904134530851458460315616 := by
  exact direct_score_update (by decide)
    low_53_triple_4973 gains0.1 (by decide)

/-- Update the triple score by adding bases above 5023 through 5087. -/
theorem low_53_triple_5087 :
    directScore lowRow53 3 5087 = 27052721170611320463787487620857204470418174980 := by
  exact direct_score_update (by decide)
    low_53_triple_5023 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 5087 through 5147. -/
theorem low_53_triple_5147 :
    directScore lowRow53 3 5147 = 27185263871469292783431247957238492276304521936 := by
  exact direct_score_update (by decide)
    low_53_triple_5087 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 5147 through 5197. -/
theorem low_53_triple_5197 :
    directScore lowRow53 3 5197 = 27316100863893473265174538976856430679276301876 := by
  exact direct_score_update (by decide)
    low_53_triple_5147 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 5197 through 5237. -/
theorem low_53_triple_5237 :
    directScore lowRow53 3 5237 = 27423967443033195020767123749492731616006104864 := by
  exact direct_score_update (by decide)
    low_53_triple_5197 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 5237 through 5297. -/
theorem low_53_triple_5297 :
    directScore lowRow53 3 5297 = 27530701970014071678589781141397305622288486808 := by
  exact direct_score_update (by decide)
    low_53_triple_5237 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 5297 through 5333. -/
theorem low_53_triple_5333 :
    directScore lowRow53 3 5333 = 27615407251367949737232234918107260971958479732 := by
  exact direct_score_update (by decide)
    low_53_triple_5297 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 5333 through 5381. -/
theorem low_53_triple_5381 :
    directScore lowRow53 3 5381 = 27678380576267400971624360319449287587356488740 := by
  exact direct_score_update (by decide)
    low_53_triple_5333 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 5381 through 5407. -/
theorem low_53_triple_5407 :
    directScore lowRow53 3 5407 = 27761712439173025726018126549971558291692051780 := by
  exact direct_score_update (by decide)
    low_53_triple_5381 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 5407 through 5441. -/
theorem low_53_triple_5441 :
    directScore lowRow53 3 5441 = 27885949801926639627552057489225649995265178024 := by
  exact direct_score_update (by decide)
    low_53_triple_5407 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 5441 through 5483. -/
theorem low_53_triple_5483 :
    directScore lowRow53 3 5483 = 28009157637278476595881730065096352076561791064 := by
  exact direct_score_update (by decide)
    low_53_triple_5441 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 5483 through 5531. -/
theorem low_53_triple_5531 :
    directScore lowRow53 3 5531 = 28151481801219523182105857430284181276315370144 := by
  exact direct_score_update (by decide)
    low_53_triple_5483 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 5531 through 5591. -/
theorem low_53_triple_5591 :
    directScore lowRow53 3 5591 = 28272075610306813755653104104010816228397851984 := by
  exact direct_score_update (by decide)
    low_53_triple_5531 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 5591 through 5653. -/
theorem low_53_triple_5653 :
    directScore lowRow53 3 5653 = 28390976416503410847888826293162199196385559404 := by
  exact direct_score_update (by decide)
    low_53_triple_5591 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 5653 through 5701. -/
theorem low_53_triple_5701 :
    directScore lowRow53 3 5701 = 28528683805679834888724280297932139798467253464 := by
  exact direct_score_update (by decide)
    low_53_triple_5653 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
