/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow59TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow36
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 59 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow59 7853 7907 = 36547830325354330551634614076418240121539920 ∧
    directGain lowRow59 7907 7963 = 36266789164888985720206400296152003019838000 ∧
    directGain lowRow59 7963 8039 = 25643290420024326893005207729502074713753856 ∧
    directGain lowRow59 8039 8093 = 35597490451113617368722554301305095542369616 ∧
    directGain lowRow59 8093 8161 = 30301105295668206159330860990534987395350682 ∧
    directGain lowRow59 8161 8209 = 25055674921573415708647785187990229197174690 ∧
    directGain lowRow59 8209 8263 = 34830706296326310389138506663972015841143660 ∧
    directGain lowRow59 8263 8317 = 39499685847909890009863459952518593476388508 ∧
    directGain lowRow59 8317 8389 = 34215801892679755846486341073115101108564218 ∧
    directGain lowRow59 8389 8461 = 33897171114020790386229561082978160726697424 ∧
    directGain lowRow59 8461 8527 = 23987119651716121656727218502333720972300394 ∧
    directGain lowRow59 8527 8573 = 23842501993645279641059885706709520951269438 ∧
    directGain lowRow59 8573 8609 = 18958580893792987766839195323032558674221496 ∧
    directGain lowRow59 8609 8647 = 23582154542209071830064417886072800450673222 ∧
    directGain lowRow59 8647 8699 = 32804617301102220437469023164497248858311092 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 7853) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 7907) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 7963) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 8039) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 8093) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 8161) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 8209) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 8263) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 8317) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 8389) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 8461) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 8527) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 8573) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 8609) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 8647) _]
  decide +kernel

/-- Update the triple score by adding bases above 7853 through 7907. -/
theorem low_59_triple_7907 :
    directScore lowRow59 3 7907 = 36946527961602367345824034449253095754167236993 := by
  exact direct_score_update (by decide)
    low_59_triple_7853 gains0.1 (by decide)

/-- Update the triple score by adding bases above 7907 through 7963. -/
theorem low_59_triple_7963 :
    directScore lowRow59 3 7963 = 37091595118261923288704860050437703766246588993 := by
  exact direct_score_update (by decide)
    low_59_triple_7907 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 7963 through 8039. -/
theorem low_59_triple_8039 :
    directScore lowRow59 3 8039 = 37194168279942020596276880881355712065101604417 := by
  exact direct_score_update (by decide)
    low_59_triple_7963 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 8039 through 8093. -/
theorem low_59_triple_8093 :
    directScore lowRow59 3 8093 = 37336558241746475065751771098560932447271082881 := by
  exact direct_score_update (by decide)
    low_59_triple_8039 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 8093 through 8161. -/
theorem low_59_triple_8161 :
    directScore lowRow59 3 8161 = 37457762662929147890389094542523072396852485609 := by
  exact direct_score_update (by decide)
    low_59_triple_8093 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 8161 through 8209. -/
theorem low_59_triple_8209 :
    directScore lowRow59 3 8209 = 37557985362615441553223685683275033313641184369 := by
  exact direct_score_update (by decide)
    low_59_triple_8161 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 8209 through 8263. -/
theorem low_59_triple_8263 :
    directScore lowRow59 3 8263 = 37697308187800746794780239709930921377005759009 := by
  exact direct_score_update (by decide)
    low_59_triple_8209 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 8263 through 8317. -/
theorem low_59_triple_8317 :
    directScore lowRow59 3 8317 = 37855306931192386354819693549740995750911313041 := by
  exact direct_score_update (by decide)
    low_59_triple_8263 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 8317 through 8389. -/
theorem low_59_triple_8389 :
    directScore lowRow59 3 8389 = 37992170138763105378205638914033456155345569913 := by
  exact direct_score_update (by decide)
    low_59_triple_8317 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 8389 through 8461. -/
theorem low_59_triple_8461 :
    directScore lowRow59 3 8461 = 38127758823219188539750557158365368798252359609 := by
  exact direct_score_update (by decide)
    low_59_triple_8389 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 8461 through 8527. -/
theorem low_59_triple_8527 :
    directScore lowRow59 3 8527 = 38223707301826053026377466032374703682141561185 := by
  exact direct_score_update (by decide)
    low_59_triple_8461 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 8527 through 8573. -/
theorem low_59_triple_8573 :
    directScore lowRow59 3 8573 = 38319077309800634144941705575201541765946638937 := by
  exact direct_score_update (by decide)
    low_59_triple_8527 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 8573 through 8609. -/
theorem low_59_triple_8609 :
    directScore lowRow59 3 8609 = 38394911633375806096009062356493672000643524921 := by
  exact direct_score_update (by decide)
    low_59_triple_8573 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 8609 through 8647. -/
theorem low_59_triple_8647 :
    directScore lowRow59 3 8647 = 38489240251544642383329320028037963202446217809 := by
  exact direct_score_update (by decide)
    low_59_triple_8609 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 8647 through 8699. -/
theorem low_59_triple_8699 :
    directScore lowRow59 3 8699 = 38620458720749051265079196120695952197879462177 := by
  exact direct_score_update (by decide)
    low_59_triple_8647 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

private theorem gains15 :
    directGain lowRow59 8699 8761 = 41883924332932210118882412839095767132525750 ∧
    directGain lowRow59 8761 8839 = 41450491957809971309148913147343057985681914 ∧
    directGain lowRow59 8839 8923 = 31967931103587016881691134048677175800651702 ∧
    directGain lowRow59 8923 8971 = 31662007724941846839287127777704384859559836 ∧
    directGain lowRow59 8971 9043 = 35869770922661177053837090834665771321708480 ∧
    directGain lowRow59 9043 9109 = 26687158575285786147774906813090594100788480 ∧
    directGain lowRow59 9109 9161 = 26463893981262611242076686982357201919704000 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 8699) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 8761) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 8839) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 8923) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 8971) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 9043) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 9109) _]
  decide +kernel

/-- Update the triple score by adding bases above 8699 through 8761. -/
theorem low_59_triple_8761 :
    directScore lowRow59 3 8761 = 38787994418080780105554725772052335266409565177 := by
  exact direct_score_update (by decide)
    low_59_triple_8699 gains15.1 (by decide)

/-- Update the triple score by adding bases above 8761 through 8839. -/
theorem low_59_triple_8839 :
    directScore lowRow59 3 8839 = 38953796385912019990791321424641707498352292833 := by
  exact direct_score_update (by decide)
    low_59_triple_8761 gains15.2.1 (by decide)

/-- Update the triple score by adding bases above 8839 through 8923. -/
theorem low_59_triple_8923 :
    directScore lowRow59 3 8923 = 39081668110326368058318085960836416201554899641 := by
  exact direct_score_update (by decide)
    low_59_triple_8839 gains15.2.2.1 (by decide)

/-- Update the triple score by adding bases above 8923 through 8971. -/
theorem low_59_triple_8971 :
    directScore lowRow59 3 8971 = 39208316141226135445675234471947233740993138985 := by
  exact direct_score_update (by decide)
    low_59_triple_8923 gains15.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 8971 through 9043. -/
theorem low_59_triple_9043 :
    directScore lowRow59 3 9043 = 39351795224916780153890582835285896826279972905 := by
  exact direct_score_update (by decide)
    low_59_triple_8971 gains15.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 9043 through 9109. -/
theorem low_59_triple_9109 :
    directScore lowRow59 3 9109 = 39458543859217923298481682462538259202683126825 := by
  exact direct_score_update (by decide)
    low_59_triple_9043 gains15.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 9109 through 9161. -/
theorem low_59_triple_9161 :
    directScore lowRow59 3 9161 = 39564399435142973743449989210467688010361942825 := by
  exact direct_score_update (by decide)
    low_59_triple_9109 gains15.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
