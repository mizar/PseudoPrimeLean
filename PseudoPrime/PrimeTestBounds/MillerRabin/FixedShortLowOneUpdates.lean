/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowOnePrefix
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Incremental scores for the second low row -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gain_239 :
    directGain lowRow1 203 239 = 144345395268120183252176523718378749011300004 := by
  rw [direct_gain_small _ _ (by decide : 239 ≤ 1000)]
  decide +kernel

/-- Score at cutoff 239 after adding the covered prime powers since 203. -/
theorem low_one_scores_239 :
    directScore lowRow1 3 239 = 6339674290162267472041774045510798668328021575 ∧
      directScore lowRow1 1 239 = 758352985883040112255112119391837548522493383 := by
  have h := low_one_scores
  exact
    ⟨direct_score_update (by decide) h.1 gain_239 (by decide),
      direct_score_update (by decide) h.2 gain_239 (by decide)⟩

private theorem gain_280 :
    directGain lowRow1 239 280 = 152234012692053933678947953279587334038418807 := by
  rw [direct_gain_small _ _ (by decide : 280 ≤ 1000)]
  decide +kernel

/-- Score at cutoff 280 after adding the covered prime powers since 239. -/
theorem low_one_scores_280 :
    directScore lowRow1 3 280 = 6948610340930483206757565858629148004481696803 ∧
      directScore lowRow1 1 280 = 1062821011267147979613008025951012216599330997 := by
  have h := low_one_scores_239
  exact
    ⟨direct_score_update (by decide) h.1 gain_280 (by decide),
      direct_score_update (by decide) h.2 gain_280 (by decide)⟩

private theorem gain_328 :
    directGain lowRow1 280 328 = 136704209377196674865446568816041951502710222 := by
  rw [direct_gain_small _ _ (by decide : 328 ≤ 1000)]
  decide +kernel

/-- Score at cutoff 328 after adding the covered prime powers since 280. -/
theorem low_one_scores_328 :
    directScore lowRow1 3 328 = 7495427178439269906219352133893315810492537691 ∧
      directScore lowRow1 1 328 = 1336229430021541329343901163583096119604751441 := by
  have h := low_one_scores_280
  exact
    ⟨direct_score_update (by decide) h.1 gain_328 (by decide),
      direct_score_update (by decide) h.2 gain_328 (by decide)⟩

private theorem gain_373 :
    directGain lowRow1 328 373 = 137288250068367783405425398006489199491496093 := by
  rw [direct_gain_small _ _ (by decide : 373 ≤ 1000)]
  decide +kernel

/-- Score at cutoff 373 after adding the covered prime powers since 328. -/
theorem low_one_scores_373 :
    directScore lowRow1 3 373 = 8044580178712741039841053725919272608458522063 ∧
      directScore lowRow1 1 373 = 1610805930158276896154751959596074518587743627 := by
  have h := low_one_scores_328
  exact
    ⟨direct_score_update (by decide) h.1 gain_373 (by decide),
      direct_score_update (by decide) h.2 gain_373 (by decide)⟩

private theorem gain_422 :
    directGain lowRow1 373 422 = 122855428649571114769521923516020181654468765 := by
  rw [direct_gain_small _ _ (by decide : 422 ≤ 1000)]
  decide +kernel

/-- Score at cutoff 422 after adding the covered prime powers since 373. -/
theorem low_one_scores_422 :
    directScore lowRow1 3 422 = 8536001893311025498919141419983353335076397123 ∧
      directScore lowRow1 1 422 = 1856516787457419125693795806628114881896681157 := by
  have h := low_one_scores_373
  exact
    ⟨direct_score_update (by decide) h.1 gain_422 (by decide),
      direct_score_update (by decide) h.2 gain_422 (by decide)⟩

private theorem gain_468 :
    directGain lowRow1 422 468 = 124069678163787123395241696926912210249493580 := by
  rw [direct_gain_small _ _ (by decide : 468 ≤ 1000)]
  decide +kernel

/-- Score at cutoff 468 after adding the covered prime powers since 422. -/
theorem low_one_scores_468 :
    directScore lowRow1 3 468 = 9032280605966173992500108207691002176074371443 ∧
      directScore lowRow1 1 468 = 2104656143784993372484279200481939302395668317 := by
  have h := low_one_scores_422
  exact
    ⟨direct_score_update (by decide) h.1 gain_468 (by decide),
      direct_score_update (by decide) h.2 gain_468 (by decide)⟩

private theorem gain_506 :
    directGain lowRow1 468 506 = 63131605634569830835990433105210024079421992 := by
  rw [direct_gain_small _ _ (by decide : 506 ≤ 1000)]
  decide +kernel

/-- Score at cutoff 506 after adding the covered prime powers since 468. -/
theorem low_one_scores_506 :
    directScore lowRow1 3 506 = 9284807028504453315844069940111842272392059411 ∧
      directScore lowRow1 1 506 = 2230919355054133034156260066692359350554512301 := by
  have h := low_one_scores_468
  exact
    ⟨direct_score_update (by decide) h.1 gain_506 (by decide),
      direct_score_update (by decide) h.2 gain_506 (by decide)⟩

private theorem gain_527 :
    directGain lowRow1 506 527 = 35987296525309847783805474469070329772375010 := by
  rw [direct_gain_small _ _ (by decide : 527 ≤ 1000)]
  decide +kernel

/-- Score at cutoff 527 after adding the covered prime powers since 506. -/
theorem low_one_scores_527 :
    directScore lowRow1 3 527 = 9428756214605692706979291837988123591481559451 ∧
      directScore lowRow1 1 527 = 2302893948104752729723871015630500010099262321 := by
  have h := low_one_scores_506
  exact
    ⟨direct_score_update (by decide) h.1 gain_527 (by decide),
      direct_score_update (by decide) h.2 gain_527 (by decide)⟩

private theorem gain_556 :
    directGain lowRow1 527 556 = 22804709766723716621212388715795067378112508 := by
  rw [direct_gain_small _ _ (by decide : 556 ≤ 1000)]
  decide +kernel

/-- Score at cutoff 556 after adding the covered prime powers since 527. -/
theorem low_one_scores_556 :
    directScore lowRow1 3 556 = 9519975053672587573464141392851303860994009483 ∧
      directScore lowRow1 1 556 = 2348503367638200162966295793062090144855487337 := by
  have h := low_one_scores_527
  exact
    ⟨direct_score_update (by decide) h.1 gain_556 (by decide),
      direct_score_update (by decide) h.2 gain_556 (by decide)⟩

private theorem gain_568 :
    directGain lowRow1 556 568 = 22129477881608295542719044315138219223789068 := by
  rw [direct_gain_small _ _ (by decide : 568 ≤ 1000)]
  decide +kernel

/-- Score at cutoff 568 after adding the covered prime powers since 556. -/
theorem low_one_scores_568 :
    directScore lowRow1 3 568 = 9608492965199020755635017570111856737889165755 ∧
      directScore lowRow1 1 568 = 2392762323401416754051733881692366583303065473 := by
  have h := low_one_scores_556
  exact
    ⟨direct_score_update (by decide) h.1 gain_568 (by decide),
      direct_score_update (by decide) h.2 gain_568 (by decide)⟩

private theorem gain_577 :
    directGain lowRow1 568 577 = 32444101886896353251016508298773288138757982 := by
  rw [direct_gain_small _ _ (by decide : 577 ≤ 1000)]
  decide +kernel

/-- Score at cutoff 577 after adding the covered prime powers since 568. -/
theorem low_one_scores_577 :
    directScore lowRow1 3 577 = 9738269372746606168639083603306949890444197683 ∧
      directScore lowRow1 1 577 = 2457650527175209460553766898289913159580581437 := by
  have h := low_one_scores_568
  exact
    ⟨direct_score_update (by decide) h.1 gain_577 (by decide),
      direct_score_update (by decide) h.2 gain_577 (by decide)⟩

private theorem gain_591 :
    directGain lowRow1 577 591 = 10527643719630400737284486807349605514731697 := by
  rw [direct_gain_small _ _ (by decide : 591 ≤ 1000)]
  decide +kernel

/-- Score at cutoff 591 after adding the covered prime powers since 577. -/
theorem low_one_scores_591 :
    directScore lowRow1 3 591 = 9780379947625127771588221550536348312503124471 ∧
      directScore lowRow1 1 591 = 2478705814614470262028335871904612370610044831 := by
  have h := low_one_scores_577
  exact
    ⟨direct_score_update (by decide) h.1 gain_591 (by decide),
      direct_score_update (by decide) h.2 gain_591 (by decide)⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
