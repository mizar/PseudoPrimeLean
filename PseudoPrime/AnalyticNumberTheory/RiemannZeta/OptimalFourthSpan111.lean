/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthReduced16
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthReduced31
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthReduced46
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthReduced56
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthReduced71
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthReduced86
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthReduced101
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthReduced111
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortGeometry1335
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalMixedBand
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthChirpChecks
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthInitial
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat1536Tests

/-! # Complete fourth grid from the certified prefix -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Prepend the eleven five-step runs from step 57 through step 111.
Each pair of adjacent checks uses the same record at their common boundary. -/
private theorem fourth_span_111 {k : ℕ} (h : FourthGridTail fourthState111 k) :
    FourthGridTail fourthState56 (k + 55) := by
  have h96 := fourth_extend_101 (fourth_extend_106 (fourth_extend_111 h))
  have h81 := fourth_extend_86 (fourth_extend_91 (fourth_extend_96 h96))
  have h66 := fourth_extend_71 (fourth_extend_76 (fourth_extend_81 h81))
  exact fourth_extend_61 (fourth_extend_66 h66)

/-- Prepend the first six steps and ten five-step runs through step 56.
Each pair of adjacent checks uses the same record at their common boundary. -/
private theorem fourth_span_56 {k : ℕ} (h : FourthGridTail fourthState56 k) :
    FourthGridTail fourthState0 (k + 56) := by
  have h41 := fourth_extend_46 (fourth_extend_51 (fourth_extend_56 h))
  have h26 := fourth_extend_31 (fourth_extend_36 (fourth_extend_41 h41))
  have h11 := fourth_extend_16 (fourth_extend_21 (fourth_extend_26 h26))
  exact fourth_extend_6 (fourth_extend_11 h11)

/-- Prepend the two groups of runs to the empty suffix after rotation 111.
This verifies all 111 rotations from the starting rows. -/
theorem fourth_checked_1_111 : FourthGridTail fourthState0 111 := by
  exact fourth_span_56 (fourth_span_111 (k := 0) power_tail_zero)

/-- The verified 1335 boxes, initial block and all 111 rotations
establish the fourth band without any additional endpoint or grid assumptions. -/
theorem fourth_chirp_band : ChirpBand 1335 112 1146 20400 905 1200 5.059 2659000 := by
  have hc : CertifiedCenters 1335 := fun i hi =>
    short_prefix_1536 i (hi.trans_le (by decide : 1335 ≤ 1536))
  simpa only [Rat.cast_ofNat] using
    power_band_of_checks (r := 1146) (x := fun i ↦ optimalCenter i.val) (K := 112) (by decide)
      (by decide) rfl (short_boxes_1335 hc) fourth_chirp_checks fourth_bin_check
      fourth_initial_check fourth_state_zero fourth_checked_1_111

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
