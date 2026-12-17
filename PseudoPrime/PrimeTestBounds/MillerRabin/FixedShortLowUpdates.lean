/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowPrefix
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSmallGain
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Remaining low row zero scores at the selected prime cutoffs -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gain_111 :
    directGain lowRow0 96 111 = 110592874687898888319203840319936161402933064 := by
  rw [direct_gain_small _ _ (by decide : 111 ≤ 1000)]
  decide +kernel

/-- Direct score for multiplier 3 at cutoff 111, updated from 96
by adding the newly covered base contributions. -/
theorem low_zero_score_3_111 :
    directScore lowRow0 3 111 = 4367024557102682340642890732540220753422030461 := by
  exact direct_score_update (by decide) low_zero_scores.1 gain_111 (by decide)

/-- Direct score for multiplier 1 at cutoff 111, updated from 96
by adding the newly covered base contributions. -/
theorem low_zero_score_1_111 :
    directScore lowRow0 1 111 = 1012006289142526523725823802384322376023079061 := by
  exact direct_score_update (by decide) low_zero_scores.2 gain_111 (by decide)

private theorem gain_160 :
    directGain lowRow0 111 160 = 135368489047353323321292876259747510369222154 := by
  rw [direct_gain_small _ _ (by decide : 160 ≤ 1000)]
  decide +kernel

/-- Direct score for multiplier 3 at cutoff 160, updated from 111
by adding the newly covered base contributions. -/
theorem low_zero_score_3_160 :
    directScore lowRow0 3 160 = 4908498513292095633928062237579210794898919077 := by
  exact direct_score_update (by decide) low_zero_score_3_111 gain_160 (by decide)

/-- Direct score for multiplier 1 at cutoff 160, updated from 111
by adding the newly covered base contributions. -/
theorem low_zero_score_1_160 :
    directScore lowRow0 1 160 = 1282743267237233170368409554903817396761523369 := by
  exact direct_score_update (by decide) low_zero_score_1_111 gain_160 (by decide)

private theorem gain_203 :
    directGain lowRow0 160 203 = 112520613941244521291029763167606513027995584 := by
  rw [direct_gain_small _ _ (by decide : 203 ≤ 1000)]
  decide +kernel

/-- Direct score for multiplier 1 at cutoff 203, updated from 160
by adding the newly covered base contributions. -/
theorem low_zero_score_1_203 :
    directScore lowRow0 1 203 = 1507784495119722212950469081239030422817514537 := by
  exact direct_score_update (by decide) low_zero_score_1_160 gain_203 (by decide)

private theorem gain_239 :
    directGain lowRow0 203 239 = 57755930202389627547913064321013300284979503 := by
  rw [direct_gain_small _ _ (by decide : 239 ≤ 1000)]
  decide +kernel

/-- Direct score for multiplier 1 at cutoff 239, updated from 203
by adding the newly covered base contributions. -/
theorem low_zero_score_1_239 :
    directScore lowRow0 1 239 = 1623296355524501468046295209881057023387473543 := by
  exact direct_score_update (by decide) low_zero_score_1_203 gain_239 (by decide)

private theorem gain_280 :
    directGain lowRow0 239 280 = 56300902644214250167610320802911330253111675 := by
  rw [direct_gain_small _ _ (by decide : 280 ≤ 1000)]
  decide +kernel

/-- Direct score for multiplier 1 at cutoff 280, updated from 239
by adding the newly covered base contributions. -/
theorem low_zero_score_1_280 :
    directScore lowRow0 1 280 = 1735898160812929968381515851486879683893696893 := by
  exact direct_score_update (by decide) low_zero_score_1_239 gain_280 (by decide)

private theorem gain_328 :
    directGain lowRow0 280 328 = 46505190797522156563775419987324030812535473 := by
  rw [direct_gain_small _ _ (by decide : 328 ≤ 1000)]
  decide +kernel

/-- Direct score for multiplier 1 at cutoff 328, updated from 280
by adding the newly covered base contributions. -/
theorem low_zero_score_1_328 :
    directScore lowRow0 1 328 = 1828908542407974281509066691461527745518767839 := by
  exact direct_score_update (by decide) low_zero_score_1_280 gain_328 (by decide)

private theorem gain_373 :
    directGain lowRow0 328 373 = 42188473718685374458592125024075150430229138 := by
  rw [direct_gain_small _ _ (by decide : 373 ≤ 1000)]
  decide +kernel

/-- Direct score for multiplier 1 at cutoff 373, updated from 328
by adding the newly covered base contributions. -/
theorem low_zero_score_1_373 :
    directScore lowRow0 1 373 = 1913285489845345030426250941509678046379226115 := by
  exact direct_score_update (by decide) low_zero_score_1_328 gain_373 (by decide)

private theorem gain_422 :
    directGain lowRow0 373 422 = 34589202184785215278247273783054128632173394 := by
  rw [direct_gain_small _ _ (by decide : 422 ≤ 1000)]
  decide +kernel

/-- Direct score for multiplier 1 at cutoff 422, updated from 373
by adding the newly covered base contributions. -/
theorem low_zero_score_1_422 :
    directScore lowRow0 1 422 = 1982463894214915460982745489075786303643572903 := by
  exact direct_score_update (by decide) low_zero_score_1_373 gain_422 (by decide)

private theorem gain_468 :
    directGain lowRow0 422 468 = 32030017095845681505711552324537789045153940 := by
  rw [direct_gain_small _ _ (by decide : 468 ≤ 1000)]
  decide +kernel

/-- Direct score for multiplier 1 at cutoff 468, updated from 422
by adding the newly covered base contributions. -/
theorem low_zero_score_1_468 :
    directScore lowRow0 1 468 = 2046523928406606823994168593724861881733880783 := by
  exact direct_score_update (by decide) low_zero_score_1_422 gain_468 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
