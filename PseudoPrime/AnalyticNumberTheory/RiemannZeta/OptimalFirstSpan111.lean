/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstReduced16
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstReduced31
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstReduced46
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstReduced56
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstReduced71
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstReduced86
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstReduced101
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstReduced111
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortGeometry3500
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalMixedBand
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstChirpChecks
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstInitial

/-! # Complete first grid from the certified prefix -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Prepend the eleven five-step runs from step 57 through step 111.
Each pair of adjacent checks uses the same record at their common boundary. -/
private theorem first_span_111 {k : ℕ} (h : FirstGridTail firstState111 k) :
    FirstGridTail firstState56 (k + 55) := by
  have h96 := first_extend_101 (first_extend_106 (first_extend_111 h))
  have h81 := first_extend_86 (first_extend_91 (first_extend_96 h96))
  have h66 := first_extend_71 (first_extend_76 (first_extend_81 h81))
  exact first_extend_61 (first_extend_66 h66)

/-- Prepend the first six steps and ten five-step runs through step 56.
Each pair of adjacent checks uses the same record at their common boundary. -/
private theorem first_span_56 {k : ℕ} (h : FirstGridTail firstState56 k) :
    FirstGridTail firstState0 (k + 56) := by
  have h41 := first_extend_46 (first_extend_51 (first_extend_56 h))
  have h26 := first_extend_31 (first_extend_36 (first_extend_41 h41))
  have h11 := first_extend_16 (first_extend_21 (first_extend_26 h26))
  exact first_extend_6 (first_extend_11 h11)

/-- Prepend the two groups of runs to the empty suffix after rotation 111.
This verifies all 111 rotations from the starting rows. -/
theorem first_checked_1_111 : FirstGridTail firstState0 111 := by
  exact first_span_56 (first_span_111 (k := 0) power_tail_zero)

/-- Given the first 3500 certified centers, assemble the initial block
and the 111 checked rotations into the first band. -/
theorem first_band_of_centers (hc : CertifiedCenters 3500) :
    ChirpBand 3500 112 2562 20600 899 21 6.612 15373000 := by
  simpa only [Rat.cast_ofNat] using
    power_band_of_checks (r := 2562) (x := fun i ↦ optimalCenter i.val) (K := 112) (by decide)
      (by decide) rfl (short_boxes_3500 hc) first_chirp_checks first_bin_check first_initial_check
      first_state_zero first_checked_1_111

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
