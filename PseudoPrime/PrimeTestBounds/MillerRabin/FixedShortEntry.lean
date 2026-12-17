/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowerBlock
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMovingCut
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortRowTransfer

/-! # Corrected free tail with recovered powers -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem four_million_le : 4000000 ≤ ⌊Real.exp 21⌋₊ := by
  apply Nat.le_floor
  have h : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  rw [show (21 : ℝ) = (21 : ℕ) * (1 : ℝ) by norm_num only, Real.exp_natCast_mul]
  exact
    le_trans (by norm_num only : ((4000000 : ℕ) : ℝ) ≤ (5 / 2 : ℝ) ^ 21)
      (pow_le_pow_left₀ (by norm_num only) h 21)

private theorem free_anchor (x : ℝ) :
    min (0.018 * x) (0.0312 * x) ≤ -(2 * correctedPsiError 12.1 * x) := by
  rcases le_total 0 x with h | h
  · exact
      (min_le_left _ _).trans
        (by linarith only [mul_le_mul_of_nonneg_right correctedPsiError_anchor.2 h])
  exact
    (min_le_right _ _).trans
      (by linarith only [mul_le_mul_of_nonpos_right correctedPsiError_anchor.1 h])

namespace ShortRow

/-- For a complete row, the integral over the free spline from 12.1
to 21 uses the corrected error and the two outer slopes. -/
theorem Valid.free_integral {w : ShortRow} (hw : w.Valid) (hl : w.s * w.n = 2100)
    (hrh : RiemannHypothesis) :
    (w.midSum false 1210 889 : ℝ) / gammaScale / w.W +
          min (0.018 * w.free 12.1) (0.0312 * w.free 12.1) -
        0.049 *
          (|2 * ((w.midSlope false 1210 : ℝ) / w.W) - w.free 12.1| +
            |2 * ((w.midSlope false 2099 : ℝ) / w.W)|) ≤
      logCellMass w.free 12.1 21 := by
  have h := hw.mid_sum hl hrh false 1210 889 le_rfl (by decide)
  rw [hw.mid_free, show (↑(1210 : ℕ) : ℝ) / 100 = 12.1 by norm_num only,
    show ((↑(1210 + 889 : ℕ) : ℝ) + 1) / 100 = 21 by norm_num only] at h
  have he :=
    h.endpoints (integratedPsiError_corrected hrh le_rfl).le
      (integratedPsiError_corrected hrh (by norm_num only)).le
  have hend : w.free 21 = 0 := by
    rw [← free_eq hw,
      show (21 : ℝ) = (w.s * w.n : ℕ) * (1 / 100 : ℝ) by
        rw [hl]; norm_num only]
    exact cellSpline_unknown_end (by norm_num only) _ _
  rw [hend, sub_zero, mul_zero, shiftedPsiError_corrected,
    show 1210 + 889 = (2099 : ℕ) by decide] at he
  linarith only [he, free_anchor (w.free 12.1)]

/-- At a cutoff inside the direct prefix, add the certified power
block to the free integral. The remaining strict margin gives the
signed mass comparison used by the fixed-short criterion. -/
theorem Valid.entry {w : ShortRow} (hw : w.Valid) (hl : w.s * w.n = 2100) (hrh : RiemannHypothesis)
    {X B P : ℝ} {q : ℚ} (hx : 2000 ≤ X) (hp : P ≤ signedPairMass w.test X 179872)
    (hc : PowerBlock w 179871 4000000 q)
    (hm :
      2 * B + 3 * ((w.G : ℝ) / w.W) <
        P + q + (w.midSum false 1210 889 : ℝ) / gammaScale / w.W +
            min (0.018 * w.free 12.1) (0.0312 * w.free 12.1) -
          0.049 *
            (|2 * ((w.midSlope false 1210 : ℝ) / w.W) - w.free 12.1| +
              |2 * ((w.midSlope false 2099 : ℝ) / w.W)|)) :
    SignedMassAbove B X := by
  have hlog : (w.s * w.n : ℕ) * (1 / 100 : ℝ) ≤ Real.log (⌊Real.exp 21⌋₊ + 1 : ℕ) := by
    apply (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (Nat.succ_pos _))).mpr
    rw [Nat.cast_succ,
      show (w.s * w.n : ℕ) * (1 / 100 : ℝ) = 21 by
        rw [hl]; norm_num only]
    exact (Nat.lt_floor_add_one _).le
  have ht :=
    signed_tail_credit w.test w.free hx (by norm_num only : (12.1 : ℝ) ≤ 21)
      (by
        intro u hu
        have hu' : 0 ≤ u := le_trans (by norm_num only) hu.1.le
        rw [← free_eq hw, hw.test_eq hu']
        exact cellSpline_unknown_le (by norm_num only) hu' _ _)
  rw [hw.prefix X (⌊Real.exp 21⌋₊ + 1)] at ht
  refine
    signedMassAbove_of_grid (by norm_num only) hw.mass_pos (Nat.succ_pos _) hlog
      ((hw.margin hm).trans_le (le_trans ?_ ht))
  linarith only [hp, (hc.extend four_million_le).2, hw.free_integral hl hrh]

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
