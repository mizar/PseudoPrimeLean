/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogShiftCoefficient
import PseudoPrime.PrimeTestBounds.MillerRabin.LocalEvenNumerics
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiShiftCorrections

/-! # The half-logarithm factor bounds for the adopted coefficients -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The certified radius-eight correction permits the shift 3.2. -/
private theorem correction_eight :
    (16 / 5 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection 8 := by
  linarith only [local_even_correction_eight]

/-- Join the common low cells and the shifted intervals for the two
factor classes which admit half-logarithm localization. -/
private theorem half_log_prefix_pair {c v : ℚ} {b d : ℝ} (hc : (4 / 25 : ℚ) ≤ c) (hb : 8 ≤ b)
    (hd0 : 0 ≤ d) (hd20 : 2 * d ≤ 20) (hd : d < LLS.PaperStatements.fullEndpointEvenGapCorrection b)
    (hcut : b ^ 2 ≤ (c : ℝ) * 20 ^ 2) (hlin : (1 / 2 - d / (v : ℝ)) ^ 2 ≤ (c : ℝ)) :
    BoundOn FourFactors c 8 v ∧ BoundOn ThreeNonUKT c 8 v := by
  have hc0 : (0 : ℝ) ≤ c := Rat.cast_nonneg.mpr ((by norm_num only : 0 ≤ (4 / 25 : ℚ)).trans hc)
  exact
    ⟨(four_bound_eight_to_twenty.weaken hc).join
        (BoundOn.half_log_shift four_half_log hc0 hb hd0 hd20 hd hcut hlin) le_rfl,
      (three_nonuniform_8_to20.weaken hc).join
        (BoundOn.half_log_shift three_nonuniform_half_log hc0 hb hd0 hd20 hd hcut hlin) le_rfl⟩

/-- The four-factor and nonuniform triple classes satisfy coefficient 0.17
on the closed logarithmic interval [8, 27.4] under GRH. -/
public theorem half_log_prefix_274 :
    BoundOn FourFactors (17 / 100) 8 (137 / 5) ∧ BoundOn ThreeNonUKT (17 / 100) 8 (137 / 5) := by
  exact
    half_log_prefix_pair (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      correction_eight (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])

/-- The four-factor and nonuniform triple classes satisfy coefficient 0.18
on the closed logarithmic interval [8, 30.6] under GRH. -/
public theorem half_log_prefix_306 :
    BoundOn FourFactors (9 / 50) 8 (153 / 5) ∧ BoundOn ThreeNonUKT (9 / 50) 8 (153 / 5) := by
  exact
    half_log_prefix_pair (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      correction_eight (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])

/-- The four-factor and nonuniform triple classes satisfy coefficient 0.2
on the closed logarithmic interval [8, 34.6] under GRH. -/
public theorem half_log_prefix_346 :
    BoundOn FourFactors (1 / 5) 8 (173 / 5) ∧ BoundOn ThreeNonUKT (1 / 5) 8 (173 / 5) := by
  exact
    half_log_prefix_pair (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      correction_eight (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])

/-- The four-factor and nonuniform triple classes satisfy coefficient 0.21
on the closed logarithmic interval [8, 46.6] under GRH. -/
public theorem half_log_prefix_466 :
    BoundOn FourFactors (21 / 100) 8 (233 / 5) ∧ BoundOn ThreeNonUKT (21 / 100) 8 (233 / 5) := by
  exact
    half_log_prefix_pair (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      correction_eight (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])

/-- The four-factor and nonuniform triple classes satisfy coefficient 0.23
on the closed logarithmic interval [8, 120] under GRH. -/
public theorem half_log_prefix_120 :
    BoundOn FourFactors (23 / 100) 8 (120) ∧ BoundOn ThreeNonUKT (23 / 100) 8 (120) := by
  exact
    half_log_prefix_pair (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      correction_eight (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])

/-- The four-factor and nonuniform triple classes satisfy coefficient 0.235
on the closed logarithmic interval [8, 220] under GRH. -/
public theorem half_log_prefix_220 :
    BoundOn FourFactors (47 / 200) 8 (220) ∧ BoundOn ThreeNonUKT (47 / 200) 8 (220) := by
  exact
    half_log_prefix_pair (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      local_correction_9432 (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])

/-- The four-factor and nonuniform triple classes satisfy coefficient 0.24
on the closed logarithmic interval [8, 342] under GRH. -/
public theorem half_log_prefix_342 :
    BoundOn FourFactors (6 / 25) 8 (342) ∧ BoundOn ThreeNonUKT (6 / 25) 8 (342) := by
  exact
    half_log_prefix_pair (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      local_correction_9432 (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])

/-- The four-factor and nonuniform triple classes satisfy coefficient 0.245
on the closed logarithmic interval [8, 423] under GRH. -/
public theorem half_log_prefix_423 :
    BoundOn FourFactors (49 / 200) 8 (423) ∧ BoundOn ThreeNonUKT (49 / 200) 8 (423) := by
  exact
    half_log_prefix_pair (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      correction_eight (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])

/-- The four-factor and nonuniform triple classes satisfy coefficient 0.249
on the closed logarithmic interval [8, 513] under GRH. -/
public theorem half_log_prefix_513 :
    BoundOn FourFactors (249 / 1000) 8 (513) ∧ BoundOn ThreeNonUKT (249 / 1000) 8 (513) := by
  exact
    half_log_prefix_pair (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      correction_eight (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])

end PseudoPrime.PrimeTestBounds.MillerRabin
