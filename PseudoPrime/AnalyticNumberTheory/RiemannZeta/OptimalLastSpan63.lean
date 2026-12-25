/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastReduced14
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastReduced26
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastReduced38
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastReduced50
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastReduced63
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastBand
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalMixedBand
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastChirpChecks
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastInitial

/-! # All 64 blocks of the last grid -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Supply all 53 checks after rotation ten. First apply the final five steps to
the empty tail, then prepend twelve four-step checks at their shared boundaries. -/
theorem last_checked_11_63 : LastGridTail lastState10 53 := by
  have h58 := last_extend_63 (k := 0) power_tail_zero
  have h46 := last_extend_50 (last_extend_54 (last_extend_58 h58))
  have h34 := last_extend_38 (last_extend_42 (last_extend_46 h46))
  have h22 := last_extend_26 (last_extend_30 (last_extend_34 h34))
  exact last_extend_14 (last_extend_18 (last_extend_22 h22))

/-- The first 480 certified centers suffice for the last band. Use the initial
block, two runs of five steps and the other 53 verified rotations. -/
theorem last_chirp_band : ChirpBand 480 64 504 19600 938 1600 3.677 426000 := by
  simpa only [Rat.cast_ofNat] using
    power_band_of_checks (r := 504) (x := fun i ↦ optimalCenter i.val) (K := 64) (by decide)
      (by decide) rfl phase_boxes_last last_chirp_checks last_bin_check last_initial_check
      last_state_zero (last_extend_5 (last_extend_10 last_checked_11_63))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
