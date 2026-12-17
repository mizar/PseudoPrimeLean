/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow43TripleInitial
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow36
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Updating the triple test for row 43 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains0 :
    directGain lowRow43 2819 2861 = 46022185158382932515645851145785975805468796 ∧
    directGain lowRow43 2861 2917 = 45184021176672306405351006807999331061905444 ∧
    directGain lowRow43 2917 2971 = 51695204855690357810050459948330275863783455 ∧
    directGain lowRow43 2971 3023 = 36202380252257890967162560305160985485205164 ∧
    directGain lowRow43 3023 3067 = 35696807050157870492962795073751401028844862 ∧
    directGain lowRow43 3067 3109 = 28174964373875869377809497451305398929393582 ∧
    directGain lowRow43 3109 3137 = 20873791376776693908615818239303440075758988 ∧
    directGain lowRow43 3137 3169 = 20586003522686210084432844837174238867311592 ∧
    directGain lowRow43 3169 3191 = 20446706921384614073136871113100468778548342 ∧
    directGain lowRow43 3191 3221 = 27022130768966692288714649162953006596647972 ∧
    directGain lowRow43 3221 3253 = 20050688925819589277822549702115100483796440 ∧
    directGain lowRow43 3253 3271 = 19929907327730998228476235551913810679898764 ∧
    directGain lowRow43 3271 3301 = 13120465178492765029792655787767259861448816 ∧
    directGain lowRow43 3301 3319 = 19595571237522250464037635024382697646597776 ∧
    directGain lowRow43 3319 3343 = 25967128032321739007926269909397071375064792 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2819) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2861) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2917) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 2971) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3023) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3067) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3109) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3137) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3169) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3191) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3221) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3253) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3271) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3301) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3319) _]
  decide +kernel

/-- Update the triple score by adding bases above 2819 through 2861. -/
theorem low_43_triple_2861 :
    directScore lowRow43 3 2861 = 22193121070267876556871598368359802207604320472 := by
  exact direct_score_update (by decide)
    low_43_triple_2819 gains0.1 (by decide)

/-- Update the triple score by adding bases above 2861 through 2917. -/
theorem low_43_triple_2917 :
    directScore lowRow43 3 2917 = 22373857154974565782493002395591799531851942248 := by
  exact direct_score_update (by decide)
    low_43_triple_2861 gains0.2.1 (by decide)

/-- Update the triple score by adding bases above 2917 through 2971. -/
theorem low_43_triple_2971 :
    directScore lowRow43 3 2971 = 22580637974397327213733204235385120635307076068 := by
  exact direct_score_update (by decide)
    low_43_triple_2917 gains0.2.2.1 (by decide)

/-- Update the triple score by adding bases above 2971 through 3023. -/
theorem low_43_triple_3023 :
    directScore lowRow43 3 3023 = 22725447495406358777601854476605764577247896724 := by
  exact direct_score_update (by decide)
    low_43_triple_2971 gains0.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 3023 through 3067. -/
theorem low_43_triple_3067 :
    directScore lowRow43 3 3067 = 22868234723606990259573705656900770181363276172 := by
  exact direct_score_update (by decide)
    low_43_triple_3023 gains0.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 3067 through 3109. -/
theorem low_43_triple_3109 :
    directScore lowRow43 3 3109 = 22980934581102493737084943646705991777080850500 := by
  exact direct_score_update (by decide)
    low_43_triple_3067 gains0.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 3109 through 3137. -/
theorem low_43_triple_3137 :
    directScore lowRow43 3 3137 = 23064429746609600512719406919663205537383886452 := by
  exact direct_score_update (by decide)
    low_43_triple_3109 gains0.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 3137 through 3169. -/
theorem low_43_triple_3169 :
    directScore lowRow43 3 3169 = 23146773760700345353057138299011902492853132820 := by
  exact direct_score_update (by decide)
    low_43_triple_3137 gains0.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 3169 through 3191. -/
theorem low_43_triple_3191 :
    directScore lowRow43 3 3191 = 23228560588385883809349685783464304367967326188 := by
  exact direct_score_update (by decide)
    low_43_triple_3169 gains0.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 3191 through 3221. -/
theorem low_43_triple_3221 :
    directScore lowRow43 3 3221 = 23336649111461750578504544380116116394353918076 := by
  exact direct_score_update (by decide)
    low_43_triple_3191 gains0.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 3221 through 3253. -/
theorem low_43_triple_3253 :
    directScore lowRow43 3 3253 = 23416851867165028935615834578924576796289103836 := by
  exact direct_score_update (by decide)
    low_43_triple_3221 gains0.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 3253 through 3271. -/
theorem low_43_triple_3271 :
    directScore lowRow43 3 3271 = 23496571496475952928529739521132232039008698892 := by
  exact direct_score_update (by decide)
    low_43_triple_3253 gains0.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 3271 through 3301. -/
theorem low_43_triple_3301 :
    directScore lowRow43 3 3301 = 23549053357189923988648910144283301078454494156 := by
  exact direct_score_update (by decide)
    low_43_triple_3271 gains0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 3301 through 3319. -/
theorem low_43_triple_3319 :
    directScore lowRow43 3 3319 = 23627435642140012990505060684380831869040885260 := by
  exact direct_score_update (by decide)
    low_43_triple_3301 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 3319 through 3343. -/
theorem low_43_triple_3343 :
    directScore lowRow43 3 3343 = 23731304154269299946536765764018420154541144428 := by
  exact direct_score_update (by decide)
    low_43_triple_3319 gains0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

private theorem gains15 :
    directGain lowRow43 3343 3373 = 32130286321058920092577167631879609506892512 ∧
    directGain lowRow43 3373 3413 = 25385744851744798645877222296960562293629488 ∧
    directGain lowRow43 3413 3433 = 6278026089381217468394323160414634866667704 ∧
    directGain lowRow43 3433 3449 = 6245263251577544621582499991400693378355792 ∧
    directGain lowRow43 3449 3461 = 12449825447456451627999698006952441195275376 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3343) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3373) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3413) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3433) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 3449) _]
  decide +kernel

/-- Update the triple score by adding bases above 3343 through 3373. -/
theorem low_43_triple_3373 :
    directScore lowRow43 3 3373 = 23859825299553535626907074434545938592568714476 := by
  exact direct_score_update (by decide)
    low_43_triple_3343 gains15.1 (by decide)

/-- Update the triple score by adding bases above 3373 through 3413. -/
theorem low_43_triple_3413 :
    directScore lowRow43 3 3413 = 23961368278960514821490583323733780841743232428 := by
  exact direct_score_update (by decide)
    low_43_triple_3373 gains15.2.1 (by decide)

/-- Update the triple score by adding bases above 3413 through 3433. -/
theorem low_43_triple_3433 :
    directScore lowRow43 3 3433 = 23986480383318039691364160616375439381209903244 := by
  exact direct_score_update (by decide)
    low_43_triple_3413 gains15.2.2.1 (by decide)

/-- Update the triple score by adding bases above 3433 through 3449. -/
theorem low_43_triple_3449 :
    directScore lowRow43 3 3449 = 24011461436324349869850490616341042154723326412 := by
  exact direct_score_update (by decide)
    low_43_triple_3433 gains15.2.2.2.1 (by decide)

/-- Update the triple score by adding bases above 3449 through 3461. -/
theorem low_43_triple_3461 :
    directScore lowRow43 3 3461 = 24061260738114175676362489408368851919504427916 := by
  exact direct_score_update (by decide)
    low_43_triple_3449 gains15.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
