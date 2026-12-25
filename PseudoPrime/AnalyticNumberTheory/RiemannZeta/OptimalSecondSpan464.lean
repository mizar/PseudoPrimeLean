/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced10
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced22
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced442
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced454
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced464
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortGeometry
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalMixedBand
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondChirpChecks
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondInitial
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondSpan46
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondSpan94
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondSpan142
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondSpan190
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondSpan238
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondSpan286
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondSpan334
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondSpan382
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondSpan430

/-! # Completion of the 465 blocks on the second grid -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The last 34 rotations follow by appending an empty tail to the final two-step
check and prepending eight four-step runs. -/
theorem second_checked_431_464 : SecondGridTail secondState430 34 := by
  have h462 := second_extend_464 (k := 0) power_tail_zero
  have h454 := second_extend_458 (second_extend_462 h462)
  have h442 := second_extend_446 (second_extend_450 (second_extend_454 h454))
  exact second_extend_434 (second_extend_438 (second_extend_442 h442))

/-- Combine all runs after snapshot 46 in decreasing order of their endpoints. -/
private theorem second_after_46 : SecondGridTail secondState46 418 := by
  have h334 := second_span_335_382 (second_span_383_430 second_checked_431_464)
  have h238 := second_span_239_286 (second_span_287_334 h334)
  have h142 := second_span_143_190 (second_span_191_238 h238)
  exact second_span_47_94 (second_span_95_142 h142)

/-- All 464 rotations use the same power table.
Prepend the shorter validated runs to the complete suffix after snapshot 46. -/
theorem second_all_rotations : SecondGridTail secondState0 464 := by
  have h22 := second_span_23_46 second_after_46
  have h10 := second_extend_14 (second_extend_18 (second_extend_22 h22))
  exact second_extend_4 (second_extend_8 (second_extend_10 h10))

/-- For 5500 certified centers, the seed checks, initial block and
all 464 rotations give the second band of the optimal estimate. -/
theorem second_band_of_centers (hc : CertifiedCenters 5500) :
    ChirpBand 5500 465 3809 19300 950 200 7.426 35279000 := by
  simpa only [Rat.cast_ofNat] using
    power_band_of_checks (r := 3809) (x := fun i ↦ optimalCenter i.val) (K := 465) (by decide)
      (by decide) rfl (short_boxes_full hc) second_chirp_checks second_bin_check
      second_initial_check second_state_zero second_all_rotations

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
