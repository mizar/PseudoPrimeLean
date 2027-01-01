/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineHeightBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSampleData
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplinePoleCertificate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Rat.Cast.Order

/-! # Weighted height bounds on the cubic and rounded decay grids -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The last piece has index 41 on the exponent grid. Monotonicity
bounds every input to the eighth power by a nonnegative integer. -/
private theorem weight_index_le {k : ℕ} (hk : k < 518) : refinedWeightIndex k ≤ 41 := by
  have h := Nat.sub_le_sub_right (Nat.mul_le_mul_left 5 (Nat.le_of_lt_succ hk)) 1253
  exact (Nat.div_le_div_right h (c := 32)).trans (by decide)

/-- The rounded grid index covers the end of its cubic piece. The
remainder modulo 32 is at most 31, including at a grid boundary. -/
private theorem weight_index_covers (k : ℕ) : 5 * k ≤ 32 * refinedWeightIndex k + 1284 := by
  have hr := Nat.mod_lt (5 * k - 1253) (by decide : 0 < 32)
  have hs : 5 * k ≤ 5 * k - 1253 + 1253 := Nat.sub_le_iff_le_add.mp le_rfl
  unfold refinedWeightIndex
  linarith only [hs, Nat.le_of_lt_succ hr, Nat.div_add_mod (5 * k - 1253) 32]

/-- For each admissible sample the grid index divided by 25 bounds
its exponent, by the right endpoint of the interpolation coordinate. -/
private theorem weight_exponent_le {i : ℕ} (hi : 0 < i) (hm : i ≤ 66560) :
    (i : ℝ) / 20480 - 13 / 8 ≤ (refinedWeightIndex (refinedCubicPieceIndex i) : ℝ) / 25 := by
  let k := refinedCubicPieceIndex i
  have hx : 2 * (i : ℤ) - 1 - 256 * k ≤ 3 * 256 := (refined_piece_position hi hm).2
  have hu : 2 * (i : ℝ) - 1 - 256 * k ≤ 3 * 256 := by exact_mod_cast hx
  have he : 5 * (k : ℝ) ≤ 32 * (refinedWeightIndex k : ℝ) + 1284 := by
    exact_mod_cast weight_index_covers k
  linarith only [hu, he]

/-- Dividing down in the knot units suffices: multiplying by 1000
and normalizing by 10^15 leaves the required eighth-power bound. -/
private theorem weight_limit_le {k : ℕ} (hk : k < 518) :
    1000 * (refinedWeightLimit k : ℝ) / 10 ^ 15 ≤
      2 * (1 - ((refinedWeightIndex k : ℝ) / 25) / 8) ^ 8 := by
  have he := (weight_index_le hk).trans (by decide : 41 ≤ 200)
  have h₀ : refinedWeightLimit k * 1280000 ≤ (200 - refinedWeightIndex k) ^ 8 :=
    Nat.div_mul_le_self _ _
  have h : (refinedWeightLimit k : ℝ) * 1280000 ≤ ((200 - refinedWeightIndex k : ℕ) : ℝ) ^ 8 := by
    exact_mod_cast h₀
  rw [Nat.cast_sub he, Nat.cast_ofNat] at h
  calc
    _ = 2 * ((refinedWeightLimit k : ℝ) * 1280000 / 200 ^ 8) := by ring
    _ ≤ 2 * ((200 - (refinedWeightIndex k : ℝ)) ^ 8 / 200 ^ 8) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (by norm_num only)) (by norm_num only)
    _ = _ := by
      rw [← div_pow]
      congr 2
      ring

/-- The weighted part of the joint certificate bounds the rounded
sample. The upper interpolation limit reserved an entire knot unit. -/
private theorem weighted_sample_abs {i : ℕ} (hi : 0 < i) (hm : i ≤ 66560) :
    |(refinedSplineSample i : ℝ)| ≤ 1000 * (refinedWeightLimit (refinedCubicPieceIndex i) : ℝ) := by
  let r : ℤ := refinedWeightLimit (refinedCubicPieceIndex i)
  have h := refined_cubic_limits hi hm
  have hz : ¬(i = 0 ∨ 289280 ≤ i) := not_or.mpr ⟨hi.ne', Nat.not_le.mpr (hm.trans_lt (by decide))⟩
  rw [refinedSplineSample, ite_eq_right hz, ite_eq_left hm]
  have ha : |refinedCubicSample i| ≤ 1000 * r := by
    apply abs_le.mpr
    constructor
    · linarith only [h.1, le_max_right (-15000000000 : ℤ) (-r)]
    · linarith only [h.2, min_le_right (1010000000000 : ℤ) (r - 1)]
  dsimp only [r] at ha
  exact_mod_cast ha

/-- The elementary upper bound on exp(E / 8), raised to the eighth
power, cancels the allowance for a sample with exponent at most E. -/
private theorem weighted_of_end_bound {u E H : ℝ} (hE₀ : 0 ≤ E) (hE₁ : E < 8) (hu : u ≤ E)
    (hH : |H| ≤ 2 * (1 - E / 8) ^ 8) : |H| * Real.exp u ≤ 2 := by
  have ht : 0 < 1 - E / 8 := by linarith only [hE₁]
  have ht' : 0 < (1 - E / 8) ^ 8 := pow_pos ht _
  have hex :=
    Real.exp_bound_div_one_sub_of_interval (div_nonneg hE₀ (by norm_num only))
      (show E / 8 < 1 by linarith only [hE₁])
  have hE : Real.exp E ≤ ((1 - E / 8) ^ 8)⁻¹ := by
    have hm := pow_le_pow_left₀ (Real.exp_pos (E / 8)).le hex 8
    rw [← Real.exp_natCast_mul,
      show (8 : ℕ) * (E / 8) = E by
        norm_num only; ring,
      one_div, inv_pow] at hm
    exact hm
  calc
    _ ≤ (2 * (1 - E / 8) ^ 8) * ((1 - E / 8) ^ 8)⁻¹ :=
      mul_le_mul hH ((Real.exp_le_exp.mpr hu).trans hE) (Real.exp_pos u).le
        (mul_nonneg (by norm_num only) ht'.le)
    _ = 2 := mul_inv_cancel_right₀ ht'.ne' 2

/-- The rounded heights in the cubic region obey the exponential weight at their grid points. -/
theorem refined_weighted_cubic_sample {i : ℕ} (hi : 0 < i) (hmax : i ≤ 66560) :
    |(refinedSplineSample i : ℝ) / 10 ^ 15| * Real.exp ((i : ℝ) / 20480 - 13 / 8) ≤ 2 := by
  have hk : refinedCubicPieceIndex i < 518 := by
    unfold refinedCubicPieceIndex
    rw [show refinedKnots.size = 521 by decide +kernel]
    exact (min_le_right _ _).trans_lt (by decide)
  have he : (refinedWeightIndex (refinedCubicPieceIndex i) : ℝ) ≤ 41 := by
    exact_mod_cast weight_index_le hk
  refine
    weighted_of_end_bound (div_nonneg (Nat.cast_nonneg _) (by norm_num only))
      (by linarith only [he]) (weight_exponent_le hi hmax) ?_
  rw [abs_div, abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 10 ^ 15)]
  exact
    (div_le_div_of_nonneg_right (weighted_sample_abs hi hmax) (by norm_num only)).trans
      (weight_limit_le hk)

private theorem decay_ratio_le_exp : (40959 / 40961 : ℝ) ≤ Real.exp (-(1 / 20480 : ℝ)) := by
  have h := (refined_pole_ratio_contains false).1
  norm_num only [refinedPoleRatio, refinedPoleScale, Bool.false_eq_true, ite_false] at h
  exact
    (by norm_num only : (40959 / 40961 : ℝ) ≤ 99995117306707349319 / 100000000000000000000).trans h

private theorem rounded_decay_abs (a : ℤ) :
    |(refinedDecaySample a : ℝ)| ≤ (40959 / 40961 : ℝ) * |(a : ℝ)| + 1 / 2 := by
  have h := refined_round_error_le (40959 * a) (d := 40961) (by decide)
  have hr : |(refinedDecaySample a : ℝ) - (40959 / 40961 : ℝ) * (a : ℝ)| ≤ 1 / 2 := by
    have hb : |(refinedDecaySample a : ℚ) - (40959 / 40961 : ℚ) * (a : ℚ)| ≤ 1 / 2 := by
      simpa only [refinedDecaySample, Int.cast_mul, Int.cast_ofNat, Nat.cast_ofNat, mul_div_assoc,
        mul_comm] using h
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_intCast,
      Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hb
  calc
    _ =
        |(refinedDecaySample a : ℝ) - (40959 / 40961 : ℝ) * (a : ℝ) +
            (40959 / 40961 : ℝ) * (a : ℝ)| :=
      congrArg abs (sub_add_cancel _ _).symm
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 40959 / 40961)]
      have hs := add_le_add_right hr ((40959 / 40961 : ℝ) * |(a : ℝ)|)
      linarith only [hs]

private theorem decay_iterate_abs (n : ℕ) :
    |(((refinedDecaySample^[n]) refinedBridgeSample : ℤ) : ℝ)| ≤
      304696347018533 * Real.exp (-(n : ℝ) / 20480) + 10241 := by
  induction n with
  | zero =>
    have hb : refinedBridgeSample = 304696347018533 := by decide +kernel
    rw [Function.iterate_zero_apply, hb]
    norm_num only [Int.cast_ofNat, abs_of_nonneg, Nat.cast_zero, neg_zero, zero_div, Real.exp_zero,
      mul_one]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hr := rounded_decay_abs ((refinedDecaySample^[n]) refinedBridgeSample)
    have hstep := mul_le_mul_of_nonneg_left ih (by norm_num only : (0 : ℝ) ≤ 40959 / 40961)
    have hex :
      (40959 / 40961 : ℝ) * (304696347018533 * Real.exp (-(n : ℝ) / 20480)) ≤
        304696347018533 * Real.exp (-(↑(n + 1) : ℝ) / 20480) := by
      calc
        _ ≤ Real.exp (-(1 / 20480 : ℝ)) * (304696347018533 * Real.exp (-(n : ℝ) / 20480)) :=
          mul_le_mul_of_nonneg_right decay_ratio_le_exp
            (mul_nonneg (by norm_num only) (Real.exp_pos (-(n : ℝ) / 20480)).le)
        _ = (304696347018533 : ℝ) * (Real.exp (-(1 / 20480 : ℝ)) * Real.exp (-(n : ℝ) / 20480)) :=
          by ring
        _ = _ := by
          rw [← Real.exp_add, Nat.cast_succ]
          congr 2
          ring
    exact hr.trans (by linarith only [hstep, hex])

/-- The accumulated rounding allowance in the decay region is uniformly bounded.
The leading term decays at the exact exponential rate of the weight. -/
theorem refined_decay_sample_exp_bound {i : ℕ} (hi : 66561 ≤ i) (hmax : i < 289280) :
    |(refinedSplineSample i : ℝ)| ≤
      304696347018533 * Real.exp (-((i : ℝ) - 66561) / 20480) + 10241 := by
  have hz : ¬(i = 0 ∨ 289280 ≤ i) :=
    not_or.mpr ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 66561) hi), Nat.not_le.mpr hmax⟩
  rw [refinedSplineSample, ite_eq_right hz, ite_eq_right (Nat.not_le.mpr hi)]
  have h := decay_iterate_abs (i - 66561)
  simpa only [Nat.cast_sub hi, Nat.cast_ofNat] using h

/-- The weighted rounded samples in the decay region are bounded by 2.1. -/
theorem refined_weighted_decay_sample {i : ℕ} (hi : 66561 ≤ i) (hmax : i < 289280) :
    |(refinedSplineSample i : ℝ) / 10 ^ 15| * Real.exp ((i : ℝ) / 20480 - 13 / 8) ≤ 2.1 := by
  let b : ℝ := 66561 / 20480 - 13 / 8
  let t : ℝ := (i : ℝ) / 20480 - 13 / 8
  let v : ℝ := -((i : ℝ) - 66561) / 20480
  have hstart : (304696347018533 / 10 ^ 15 : ℝ) * Real.exp b ≤ 2 := by
    have hb :=
      weighted_of_end_bound (E := b) (u := b) (H := 304696347018533 / 10 ^ 15)
        (by norm_num only [b]) (by norm_num only [b]) le_rfl (by norm_num only [b])
    rw [abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 304696347018533 / 10 ^ 15)] at hb
    exact hb
  have hlarge : Real.exp t ≤ 3 ^ 13 := by
    have hir : (i : ℝ) ≤ 289280 := by exact_mod_cast hmax.le
    calc
      Real.exp t ≤ Real.exp 13 :=
        Real.exp_le_exp.mpr
          (by
            dsimp only [t]; linarith only [hir])
      _ = (Real.exp 1) ^ 13 := by
        rw [← Real.exp_natCast_mul]
        norm_num only
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hErr : (10241 / 10 ^ 15 : ℝ) * Real.exp t ≤ 0.1 :=
    (mul_le_mul_of_nonneg_left hlarge (by norm_num only)).trans (by norm_num only)
  have habs :
    |(refinedSplineSample i : ℝ) / 10 ^ 15| ≤
      (304696347018533 / 10 ^ 15) * Real.exp v + 10241 / 10 ^ 15 := by
    rw [abs_div, abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 10 ^ 15)]
    have hd :=
      div_le_div_of_nonneg_right (refined_decay_sample_exp_bound hi hmax)
        (by norm_num only : (0 : ℝ) ≤ 10 ^ 15)
    convert hd using 1
    dsimp only [v]
    ring
  have hsum : v + t = b := by
    dsimp only [v, t, b]; ring
  calc
    _ ≤ ((304696347018533 / 10 ^ 15) * Real.exp v + 10241 / 10 ^ 15) * Real.exp t :=
      mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
    _ = (304696347018533 / 10 ^ 15) * Real.exp b + (10241 / 10 ^ 15) * Real.exp t := by
      rw [add_mul, mul_assoc, ← Real.exp_add, hsum]
    _ ≤ _ := (add_le_add hstart hErr).trans (by norm_num only)

/-- Every knot satisfies the weighted height bound, including the zero endpoints. -/
theorem refined_weighted_sample (i : ℕ) :
    |(refinedSplineSample i : ℝ) / 10 ^ 15| * Real.exp ((i : ℝ) / 20480 - 13 / 8) ≤ 2.1 := by
  by_cases hz : i = 0 ∨ 289280 ≤ i
  · rw [refinedSplineSample, ite_eq_left hz]
    norm_num only [Int.cast_zero, zero_div, abs_zero, zero_mul]
  by_cases hc : i ≤ 66560
  · have hi : 0 < i := Nat.pos_of_ne_zero fun he ↦ hz (Or.inl he)
    exact (refined_weighted_cubic_sample hi hc).trans (by norm_num only)
  · exact
      refined_weighted_decay_sample (Nat.lt_of_not_ge hc) (Nat.lt_of_not_ge (fun h ↦ hz (Or.inr h)))

/-- The checked weighted heights give the global Appendix A remainder bound
once the boundary controls fix the jump. -/
theorem refined_remainder_certified_of_boundary
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    ∀ u : ℝ, |refinedAppendixRemainder u| ≤ 150 * Real.exp (-u / 2) :=
  refined_remainder_le_of_weighted_samples hcontrols refined_weighted_sample

end PseudoPrime.PrimeTestBounds.MillerRabin
