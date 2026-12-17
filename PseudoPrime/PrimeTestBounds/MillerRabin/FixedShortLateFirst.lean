/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidKnot
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix38
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow38

/-! # The first corrected cut of the late range -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem covered_sum :
    midRow48.midSum true 1210 455 = 1696562695667684102695025177362268172690719689728 := by
  decide +kernel

private theorem free_sum :
    midRow48.midSum false 1666 433 = -188899644771833346701541781659985320055859546240 := by
  decide +kernel

private theorem floor_cut : (⌊Real.exp (↑(1666 : ℕ) / 100)⌋₊ : ℝ) ≤ 17193000 := by
  have h :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 17193000 24 16 (1666 / 100) 17 = true by
          decide +kernel)).1
  simp only [Rat.cast_div, Rat.cast_ofNat] at h
  apply (Nat.floor_le (Real.exp_pos _).le).trans
  rw [Nat.cast_ofNat]
  exact (Real.le_log_iff_exp_le (by norm_num only)).mp h

/-- At log cutoff 16.66 row 48 gives a strict signed mass comparison
through height 8000.33. Use the corrected RH envelope at this knot. -/
theorem late_first_cut (hrh : RiemannHypothesis) : SignedMassAbove 8000.33 17193000 := by
  have hz := corrected_cell hrh (by norm_num only : (15.395 : ℝ) ≤ 16.66) le_rfl le_rfl
  rw [fixedPsiLogFloor, ite_eq_left le_rfl] at hz
  have ht : (16.66 : ℝ) = ↑(1666 : ℕ) / 100 := by norm_num only
  rw [ht] at hz
  apply
    mid_row_48_valid.at_cut (by decide +kernel) hrh 1666 455 433 (by decide) (by decide) floor_cut
      hz (mid_48_prefix (by norm_num only))
  dsimp only
  rw [covered_sum, free_sum]
  have ha : midRow48.lag 1210 = 271927188452350416582420 := by decide +kernel
  have hb : midRow48.lag 1666 = 249073031521638585735978 := by decide +kernel
  have hc : midRow48.tailNode 3 1666 = -249073031521638585735978 := by decide +kernel
  have hp : midRow48.midSlope true 1210 = 231363246297458912860200 := by decide +kernel
  have hq : midRow48.midSlope true (1210 + 455) = -629189908245811228433100 := by decide +kernel
  have hr : midRow48.midSlope false 1666 = 209729969415270409477700 := by decide +kernel
  have hs : midRow48.midSlope false 2099 = 9791286547864900 := by decide +kernel
  have hw : midRow48.W = 999654264832111895783760 := by decide +kernel
  have hg : midRow48.G = -3880382904748767814864983 := by decide +kernel
  rw [ha, hb, hc, hp, hq, hr, hs, hw, hg]
  norm_num only [gammaScale, abs_eq_max_neg, min_def, max_def, ite_true]

/-- The lower cutoff at 8000 already exceeds 17193000. Monotonicity
extends the knot comparison across this closed interval. -/
theorem late_first_span (hrh : RiemannHypothesis) : MassSpan SignedMassAbove 8000 8000.33 := by
  have hx := fixedShort_at_rat (m := 17193000) (by decide : (0 : ℚ) < 8000) 10 (by decide +kernel)
  norm_num only at hx
  intro L hl hu
  exact (late_first_cut hrh).cell (by norm_num only) hl hu hx

end PseudoPrime.PrimeTestBounds.MillerRabin
