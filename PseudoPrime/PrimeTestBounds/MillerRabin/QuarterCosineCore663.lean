/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterThetaPoly663
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCosineXi656
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterAuxSlope663
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCosineSplit656
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCosineXi656

/-! # Symmetric cosine core with the six section 137 frequencies -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The six-frequency combination of symmetric half-point residues for
three characters contributes at least 3.64059393. Use the two shifted
pole sums to evaluate the quadratic and linear parts simultaneously. -/
theorem quarter_aux_residue_lower_663 :
    (3.64059393 : ℝ) ≤
      3 * ((11 / 10 : ℝ) ^ 5 / ((11 / 10 : ℝ) ^ 2 - 1 / 4) ^ 3) *
        quarterAuxMix663 (fun s ↦ quarterAuxResidue656 (s : ℝ)) := by
  have hf (i : Fin 6) : (quarterFreq663 i : ℝ) = 21 / 8 - 2 * (halfArg i : ℝ) := by
    simp only [halfArg, Rat.cast_div, Rat.cast_neg, Rat.cast_sub, Rat.cast_ofNat]
    ring
  have h :=
    quarter_residue_lower_of_sums (fun i ↦ (quarterCoeff663 i : ℝ)) (fun i ↦ (quarterFreq663 i : ℝ))
      (fun i ↦ (halfArg i : ℝ)) hf half_neg_box_663.2 half_pos_box_663.2 (by norm_num only)
      (by norm_num only)
  unfold quarterAuxMix663
  simp only [Rat.cast_sub]
  linarith only [h]

/-- The signed contribution of the common xi terms is at most 72 millionths,
using the uniform one-millionth bound at each frequency. -/
theorem quarter_six_xi_cap_663 (hRH : RiemannHypothesis) :
    |3 * quarterAuxMix663 (fun s ↦ quarterCosineXi656 |(s : ℝ)|)| ≤ 0.000072 := by
  have h :=
    mix_error (fun s ↦ quarterCosineXi656 |(s : ℝ)|) (fun _ ↦ 0)
      (fun i ↦ by
        simpa only [sub_zero] using
          quarter_xi_cosine_abs_656 hRH (abs_nonneg (quarterFreq663 i : ℝ)))
      (fun i j ↦ by
        simpa only [sub_zero] using
          quarter_xi_cosine_abs_656 hRH
            (abs_nonneg ((quarterFreq663 i - quarterFreq663 j : ℚ) : ℝ)))
  simp only [quarterAuxMix663, mul_zero, Finset.sum_const_zero, zero_div, sub_zero] at h
  rw [abs_mul, abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 3)]
  unfold quarterAuxMix663
  linarith only [h]

private theorem mix_linear (f g k : ℚ → ℝ) (a b c : ℝ) :
    quarterAuxMix663 (fun s ↦ a * f s + b * g s + c * k s) =
      a * quarterAuxMix663 f + b * quarterAuxMix663 g + c * quarterAuxMix663 k := by
  unfold quarterAuxMix663
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ a, mul_left_comm _ b,
    mul_left_comm _ c]
  simp only [← Finset.mul_sum]
  ring

/-- The symmetric cosine core for six frequencies is bounded by its
conductor term minus the certified net residue gain, including the xi error. -/
theorem quarter_cosine_core_cap_663 (hRH : RiemannHypothesis) (r : ℝ) :
    quarterAuxMix663 (fun s ↦ quarterCosineCore656 (4 * r) (s : ℝ)) ≤
      quarterAuxMix663 quarterConductorProfile663 * r - 3.64052193 := by
  let M : ℝ := (11 / 10) ^ 5 / ((11 / 10 : ℝ) ^ 2 - 1 / 4) ^ 3
  have he (s : ℚ) :
    quarterCosineCore656 (4 * r) (s : ℝ) =
      3 * quarterCosineXi656 |(s : ℝ)| + (-3 * M) * quarterAuxResidue656 (s : ℝ) +
        r * quarterConductorProfile663 s := by
    have hp := quarter_cosine_pole_pair_656 |(s : ℝ)|
    dsimp only at hp
    unfold quarterCosineCore656 quarterAuxResidue656 M
    dsimp only
    rw [quarter_conductor_profile_eq_663, symmetric_profile_value (inv_pos.mpr (Real.exp_pos _)),
      symmetric_profile_value (inv_pos.mpr (Real.exp_pos _))]
    simp only [Real.log_inv, Real.log_exp, abs_neg, abs_abs]
    linear_combination -3 * hp
  rw [funext he, mix_linear]
  have hx := (abs_le.mp (quarter_six_xi_cap_663 hRH)).2
  have hp := quarter_aux_residue_lower_663
  dsimp only [M]
  linarith only [hx, hp]

end PseudoPrime.PrimeTestBounds.MillerRabin
