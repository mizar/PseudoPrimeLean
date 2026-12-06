/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineHeightBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineHeightBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplinePoleCertificate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Rat.Cast.Order

/-! # Weighted height bounds on the cubic and rounded decay grids -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin

private def refinedSampleWeightEnd (k : ℕ) : ℚ :=
  max 0 ((256 * ((k : ℚ) + 3) + 3) / 40960 - 13 / 8)

private def refinedSampleWeightedCap (k : ℕ) : ℚ :=
  2 * 10 ^ 15 * (1 - refinedSampleWeightEnd k / 16) ^ 16 - 1 / 2

private def refinedWeightedControlCap (k : ℕ) : Prop :=
  let r := refinedCubicControls k 0 3
  let c := refinedSampleWeightedCap k
  |r.1| ≤ c ∧ |r.2.1| ≤ c ∧ |r.2.2.1| ≤ c ∧ |r.2.2.2| ≤ c

private instance (k : ℕ) : Decidable (refinedWeightedControlCap k) := by
  unfold refinedWeightedControlCap
  infer_instance

set_option maxRecDepth 4096 in
private theorem weightedControlCap0 : ∀ i : Fin 32, refinedWeightedControlCap (0 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem weightedControlCap32 : ∀ i : Fin 32, refinedWeightedControlCap (32 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem weightedControlCap64 : ∀ i : Fin 32, refinedWeightedControlCap (64 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem weightedControlCap96 : ∀ i : Fin 32, refinedWeightedControlCap (96 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem weightedControlCap128 : ∀ i : Fin 32, refinedWeightedControlCap (128 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem weightedControlCap160 : ∀ i : Fin 32, refinedWeightedControlCap (160 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem weightedControlCap192 : ∀ i : Fin 32, refinedWeightedControlCap (192 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem weightedControlCap224 : ∀ i : Fin 32, refinedWeightedControlCap (224 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem weightedControlCap256 : ∀ i : Fin 32, refinedWeightedControlCap (256 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem weightedControlCap288 : ∀ i : Fin 32, refinedWeightedControlCap (288 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem weightedControlCap320 : ∀ i : Fin 32, refinedWeightedControlCap (320 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem weightedControlCap352 : ∀ i : Fin 32, refinedWeightedControlCap (352 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem weightedControlCap384 : ∀ i : Fin 32, refinedWeightedControlCap (384 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem weightedControlCap416 : ∀ i : Fin 32, refinedWeightedControlCap (416 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem weightedControlCap448 : ∀ i : Fin 32, refinedWeightedControlCap (448 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem weightedControlCap480 : ∀ i : Fin 32, refinedWeightedControlCap (480 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem weightedControlCap512 : ∀ i : Fin 6, refinedWeightedControlCap (512 + i.val) := by
  decide +kernel

private theorem allWeightedControlCaps (k : ℕ) (hk : k < 518) : refinedWeightedControlCap k := by
  have hr : (0 ≤ k ∧ k < 32) ∨
      (32 ≤ k ∧ k < 64) ∨
      (64 ≤ k ∧ k < 96) ∨
      (96 ≤ k ∧ k < 128) ∨
      (128 ≤ k ∧ k < 160) ∨
      (160 ≤ k ∧ k < 192) ∨
      (192 ≤ k ∧ k < 224) ∨
      (224 ≤ k ∧ k < 256) ∨
      (256 ≤ k ∧ k < 288) ∨
      (288 ≤ k ∧ k < 320) ∨
      (320 ≤ k ∧ k < 352) ∨
      (352 ≤ k ∧ k < 384) ∨
      (384 ≤ k ∧ k < 416) ∨
      (416 ≤ k ∧ k < 448) ∨
      (448 ≤ k ∧ k < 480) ∨
      (480 ≤ k ∧ k < 512) ∨
      (512 ≤ k ∧ k < 518) := by omega
  rcases hr with ⟨hl, hu⟩
    | ⟨hl, hu⟩
    | ⟨hl, hu⟩
    | ⟨hl, hu⟩
    | ⟨hl, hu⟩
    | ⟨hl, hu⟩
    | ⟨hl, hu⟩
    | ⟨hl, hu⟩
    | ⟨hl, hu⟩
    | ⟨hl, hu⟩
    | ⟨hl, hu⟩
    | ⟨hl, hu⟩
    | ⟨hl, hu⟩
    | ⟨hl, hu⟩
    | ⟨hl, hu⟩
    | ⟨hl, hu⟩
    | ⟨hl, hu⟩
  · exact (show 0 + (k - 0) = k by omega) ▸
      weightedControlCap0 ⟨k - 0, by omega⟩
  · exact (show 32 + (k - 32) = k by omega) ▸
      weightedControlCap32 ⟨k - 32, by omega⟩
  · exact (show 64 + (k - 64) = k by omega) ▸
      weightedControlCap64 ⟨k - 64, by omega⟩
  · exact (show 96 + (k - 96) = k by omega) ▸
      weightedControlCap96 ⟨k - 96, by omega⟩
  · exact (show 128 + (k - 128) = k by omega) ▸
      weightedControlCap128 ⟨k - 128, by omega⟩
  · exact (show 160 + (k - 160) = k by omega) ▸
      weightedControlCap160 ⟨k - 160, by omega⟩
  · exact (show 192 + (k - 192) = k by omega) ▸
      weightedControlCap192 ⟨k - 192, by omega⟩
  · exact (show 224 + (k - 224) = k by omega) ▸
      weightedControlCap224 ⟨k - 224, by omega⟩
  · exact (show 256 + (k - 256) = k by omega) ▸
      weightedControlCap256 ⟨k - 256, by omega⟩
  · exact (show 288 + (k - 288) = k by omega) ▸
      weightedControlCap288 ⟨k - 288, by omega⟩
  · exact (show 320 + (k - 320) = k by omega) ▸
      weightedControlCap320 ⟨k - 320, by omega⟩
  · exact (show 352 + (k - 352) = k by omega) ▸
      weightedControlCap352 ⟨k - 352, by omega⟩
  · exact (show 384 + (k - 384) = k by omega) ▸
      weightedControlCap384 ⟨k - 384, by omega⟩
  · exact (show 416 + (k - 416) = k by omega) ▸
      weightedControlCap416 ⟨k - 416, by omega⟩
  · exact (show 448 + (k - 448) = k by omega) ▸
      weightedControlCap448 ⟨k - 448, by omega⟩
  · exact (show 480 + (k - 480) = k by omega) ▸
      weightedControlCap480 ⟨k - 480, by omega⟩
  · exact (show 512 + (k - 512) = k by omega) ▸
      weightedControlCap512 ⟨k - 512, by omega⟩

private theorem weighted_of_end_bound {u E H : ℝ} (hE₀ : 0 ≤ E) (hE₁ : E < 16) (hu : u ≤ E)
    (hH : |H| ≤ 2 * (1 - E / 16) ^ 16) :
    |H| * Real.exp u ≤ 2 := by
  have ht : 0 < 1 - E / 16 := by linarith only [hE₁]
  have ht' : 0 < (1 - E / 16) ^ 16 := pow_pos ht _
  have hex := Real.exp_bound_div_one_sub_of_interval
    (div_nonneg hE₀ (by norm_num only)) (show E / 16 < 1 by linarith only [hE₁])
  have hE : Real.exp E ≤ ((1 - E / 16) ^ 16)⁻¹ := by
    have hm := pow_le_pow_left₀ (Real.exp_pos (E / 16)).le hex 16
    rw [← Real.exp_natCast_mul, show (16 : ℕ) * (E / 16) = E by norm_num only; ring,
      one_div, inv_pow] at hm
    exact hm
  calc
    _ ≤ (2 * (1 - E / 16) ^ 16) * ((1 - E / 16) ^ 16)⁻¹ :=
      mul_le_mul hH ((Real.exp_le_exp.mpr hu).trans hE) (Real.exp_pos u).le
        (mul_nonneg (by norm_num only) ht'.le)
    _ = 2 := mul_inv_cancel_right₀ ht'.ne' 2



/-- The rounded heights in the cubic region obey the exponential weight at their grid points. -/
theorem refined_weighted_cubic_sample {i : ℕ} (hi : 0 < i) (hmax : i ≤ 66560) :
    |(refinedSplineSample i : ℝ) / 10 ^ 15| * Real.exp ((i : ℝ) / 20480 - 13 / 8) ≤ 2 := by
  let k := refinedCubicPieceIndex i
  let x : ℚ := (2 * (i : ℚ) - 1) / 256 - k
  let E := refinedSampleWeightEnd k
  have hk : k < 518 := by
    unfold k refinedCubicPieceIndex
    rw [show refinedKnots.size = 521 by decide +kernel]
    exact (min_le_right _ _).trans_lt (by decide)
  obtain ⟨hx₀, hx₁⟩ := refined_sample_piece_coordinate hi hmax
  have hua : (i : ℚ) / 20480 - 13 / 8 ≤ E := by
    refine le_trans ?_ (le_max_right _ _)
    change (2 * (i : ℚ) - 1) / 256 - k ≤ 3 at hx₁
    linarith only [hx₁]
  have hE₀ : 0 ≤ E := le_max_left _ _
  have hE₁ : E < 16 := by
    have hkr : (k : ℚ) ≤ 517 := by exact_mod_cast (Nat.le_of_lt_succ hk)
    apply max_lt (by norm_num only)
    linarith only [hkr]
  have hC := allWeightedControlCaps k hk
  unfold refinedWeightedControlCap at hC
  obtain ⟨ha, hb, hc, hd⟩ := hC
  have hv := refined_cubic_piece_bounds (k := k) (lo := -refinedSampleWeightedCap k)
    (hi := refinedSampleWeightedCap k) (by norm_num only : (0 : ℚ) < 3) hx₀ hx₁
    ⟨⟨(abs_le.mp ha).1, (abs_le.mp hb).1, (abs_le.mp hc).1, (abs_le.mp hd).1⟩,
      ⟨(abs_le.mp ha).2, (abs_le.mp hb).2, (abs_le.mp hc).2, (abs_le.mp hd).2⟩⟩
  have hval : |refinedCubicValue i| ≤ refinedSampleWeightedCap k := by
    rw [refined_cubic_value_eq_piece]
    exact abs_le.mpr hv
  have hraw : |(refinedSplineSample i : ℚ)| ≤ 2 * 10 ^ 15 * (1 - E / 16) ^ 16 := by
    calc
      _ = |(refinedSplineSample i : ℚ) - refinedCubicValue i + refinedCubicValue i| :=
        congrArg abs (sub_add_cancel _ _).symm
      _ ≤ |(refinedSplineSample i : ℚ) - refinedCubicValue i| + |refinedCubicValue i| :=
        abs_add_le _ _
      _ ≤ _ := by
        have hsum := add_le_add (refined_sample_cubic_error_le hi hmax) hval
        dsimp only [refinedSampleWeightedCap, E] at hsum ⊢
        linarith only [hsum]
  have hreal : |(refinedSplineSample i : ℝ)| ≤
      2 * 10 ^ 15 * (1 - (E : ℝ) / 16) ^ 16 := by exact_mod_cast hraw
  have hur : (i : ℝ) / 20480 - 13 / 8 ≤ (E : ℝ) := by
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hua
  refine weighted_of_end_bound (E := (E : ℝ)) (u := (i : ℝ) / 20480 - 13 / 8)
    (by exact_mod_cast hE₀)
    (by exact_mod_cast hE₁) hur ?_
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 10 ^ 15)]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 10 ^ 15)).mpr
  convert hreal using 1
  ring

private theorem decay_ratio_le_exp :
    (40959 / 40961 : ℝ) ≤ Real.exp (-(1 / 20480 : ℝ)) := by
  have h := (refined_pole_ratio_contains false).1
  norm_num only [refinedPoleRatio, refinedPoleScale, Bool.false_eq_true, ite_false] at h
  exact (by norm_num only :
    (40959 / 40961 : ℝ) ≤ 99995117306707349319 / 100000000000000000000).trans h

private theorem rounded_decay_abs (a : ℤ) :
    |(refinedDecaySample a : ℝ)| ≤ (40959 / 40961 : ℝ) * |(a : ℝ)| + 1 / 2 := by
  have h := refined_round_error_le (40959 * a) (d := 40961) (by decide)
  have hr :
      |(refinedDecaySample a : ℝ) - (40959 / 40961 : ℝ) * (a : ℝ)| ≤ 1 / 2 := by
    have hb : |(refinedDecaySample a : ℚ) - (40959 / 40961 : ℚ) * (a : ℚ)| ≤ 1 / 2 := by
      simpa only [refinedDecaySample, Int.cast_mul, Int.cast_ofNat, Nat.cast_ofNat, mul_div_assoc,
        mul_comm] using h
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_intCast,
      Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hb
  calc
    _ = |(refinedDecaySample a : ℝ) - (40959 / 40961 : ℝ) * (a : ℝ) +
        (40959 / 40961 : ℝ) * (a : ℝ)| := congrArg abs (sub_add_cancel _ _).symm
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
    norm_num only [Int.cast_ofNat, abs_of_nonneg, Nat.cast_zero, neg_zero, zero_div,
      Real.exp_zero, mul_one]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hr := rounded_decay_abs ((refinedDecaySample^[n]) refinedBridgeSample)
    have hstep := mul_le_mul_of_nonneg_left ih (by norm_num only : (0 : ℝ) ≤ 40959 / 40961)
    have hex : (40959 / 40961 : ℝ) * (304696347018533 * Real.exp (-(n : ℝ) / 20480)) ≤
        304696347018533 * Real.exp (-(↑(n + 1) : ℝ) / 20480) := by
      calc
        _ ≤ Real.exp (-(1 / 20480 : ℝ)) * (304696347018533 * Real.exp (-(n : ℝ) / 20480)) :=
          mul_le_mul_of_nonneg_right decay_ratio_le_exp
            (mul_nonneg (by norm_num only) (Real.exp_pos (-(n : ℝ) / 20480)).le)
        _ = (304696347018533 : ℝ) *
            (Real.exp (-(1 / 20480 : ℝ)) * Real.exp (-(n : ℝ) / 20480)) := by
          ring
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
  rw [refinedSplineSample, ite_eq_right (by omega), ite_eq_right (by omega)]
  have h := decay_iterate_abs (i - 66561)
  simpa only [Nat.cast_sub hi, Nat.cast_ofNat] using h

/-- The weighted rounded samples in the decay region are bounded by 2.1. -/
theorem refined_weighted_decay_sample {i : ℕ} (hi : 66561 ≤ i) (hmax : i < 289280) :
    |(refinedSplineSample i : ℝ) / 10 ^ 15| *
      Real.exp ((i : ℝ) / 20480 - 13 / 8) ≤ 2.1 := by
  let b : ℝ := 66561 / 20480 - 13 / 8
  let t : ℝ := (i : ℝ) / 20480 - 13 / 8
  let v : ℝ := -((i : ℝ) - 66561) / 20480
  have hstart : (304696347018533 / 10 ^ 15 : ℝ) * Real.exp b ≤ 2 := by
    have hb := weighted_of_end_bound (E := b) (u := b)
      (H := 304696347018533 / 10 ^ 15) (by norm_num only [b]) (by norm_num only [b])
      le_rfl (by norm_num only [b])
    rw [abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 304696347018533 / 10 ^ 15)] at hb
    exact hb
  have hlarge : Real.exp t ≤ 3 ^ 13 := by
    have hir : (i : ℝ) ≤ 289280 := by exact_mod_cast hmax.le
    calc
      Real.exp t ≤ Real.exp 13 := Real.exp_le_exp.mpr (by dsimp only [t]; linarith only [hir])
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
    have hd := div_le_div_of_nonneg_right (refined_decay_sample_exp_bound hi hmax)
      (by norm_num only : (0 : ℝ) ≤ 10 ^ 15)
    convert hd using 1
    dsimp only [v]
    ring
  have hsum : v + t = b := by dsimp only [v, t, b]; ring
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
  · exact refined_weighted_decay_sample (by omega) (by omega)

/-- The checked weighted heights give the global Appendix A remainder bound
once the boundary controls fix the jump. -/
theorem refined_remainder_certified_of_boundary
    (hcontrols : refinedSplineControls 66559 =
      (63133706173457548083536370178480405, 63135521918439741270570670135080546,
        63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    ∀ u : ℝ, |refinedAppendixRemainder u| ≤ 150 * Real.exp (-u / 2) :=
  refined_remainder_le_of_weighted_samples hcontrols refined_weighted_sample

end PseudoPrime.PrimeTestBounds.MillerRabin
