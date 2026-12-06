/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedRemainderBound
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples

/-! # Uniform bounds for the integer spline heights and convolution -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin

private def refinedControlCap (k : ℕ) : Prop :=
  let r := refinedCubicControls k 0 3
  |r.1| ≤ 1900000000000000 ∧ |r.2.1| ≤ 1900000000000000 ∧
    |r.2.2.1| ≤ 1900000000000000 ∧ |r.2.2.2| ≤ 1900000000000000

private instance (k : ℕ) : Decidable (refinedControlCap k) := by
  unfold refinedControlCap
  infer_instance


private theorem refined_sample_piece_coordinate {i : ℕ} (hi : 0 < i) (hmax : i ≤ 66560) :
    (2 * (i : ℚ) - 1) / 256 - refinedCubicPieceIndex i ∈ Set.Icc (0 : ℚ) 3 := by
  have hs : refinedCubicPieceIndex i = min ((i + 127) / 128 - 2) 517 := by
    unfold refinedCubicPieceIndex
    rw [show refinedKnots.size = 521 by decide +kernel]
  rw [hs]
  have hl : 256 * min ((i + 127) / 128 - 2) 517 + 1 ≤ 2 * i := by omega
  have hr : 2 * i ≤ 256 * min ((i + 127) / 128 - 2) 517 + 769 := by omega
  have hL : (256 : ℚ) * (min ((i + 127) / 128 - 2) 517 : ℕ) + 1 ≤ 2 * i := by exact_mod_cast hl
  have hR : (2 : ℚ) * i ≤ 256 * (min ((i + 127) / 128 - 2) 517 : ℕ) + 769 := by exact_mod_cast hr
  exact ⟨by linarith only [hL], by linarith only [hR]⟩

set_option maxRecDepth 4096 in
private theorem controlCap0 : ∀ i : Fin 32, refinedControlCap (0 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem controlCap32 : ∀ i : Fin 32, refinedControlCap (32 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem controlCap64 : ∀ i : Fin 32, refinedControlCap (64 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem controlCap96 : ∀ i : Fin 32, refinedControlCap (96 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem controlCap128 : ∀ i : Fin 32, refinedControlCap (128 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem controlCap160 : ∀ i : Fin 32, refinedControlCap (160 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem controlCap192 : ∀ i : Fin 32, refinedControlCap (192 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem controlCap224 : ∀ i : Fin 32, refinedControlCap (224 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem controlCap256 : ∀ i : Fin 32, refinedControlCap (256 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem controlCap288 : ∀ i : Fin 32, refinedControlCap (288 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem controlCap320 : ∀ i : Fin 32, refinedControlCap (320 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem controlCap352 : ∀ i : Fin 32, refinedControlCap (352 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem controlCap384 : ∀ i : Fin 32, refinedControlCap (384 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem controlCap416 : ∀ i : Fin 32, refinedControlCap (416 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem controlCap448 : ∀ i : Fin 32, refinedControlCap (448 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem controlCap480 : ∀ i : Fin 32, refinedControlCap (480 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem controlCap512 : ∀ i : Fin 6, refinedControlCap (512 + i.val) := by
  decide +kernel

private theorem allControlCaps (k : ℕ) (hk : k < 518) : refinedControlCap k := by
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
      controlCap0 ⟨k - 0, by omega⟩
  · exact (show 32 + (k - 32) = k by omega) ▸
      controlCap32 ⟨k - 32, by omega⟩
  · exact (show 64 + (k - 64) = k by omega) ▸
      controlCap64 ⟨k - 64, by omega⟩
  · exact (show 96 + (k - 96) = k by omega) ▸
      controlCap96 ⟨k - 96, by omega⟩
  · exact (show 128 + (k - 128) = k by omega) ▸
      controlCap128 ⟨k - 128, by omega⟩
  · exact (show 160 + (k - 160) = k by omega) ▸
      controlCap160 ⟨k - 160, by omega⟩
  · exact (show 192 + (k - 192) = k by omega) ▸
      controlCap192 ⟨k - 192, by omega⟩
  · exact (show 224 + (k - 224) = k by omega) ▸
      controlCap224 ⟨k - 224, by omega⟩
  · exact (show 256 + (k - 256) = k by omega) ▸
      controlCap256 ⟨k - 256, by omega⟩
  · exact (show 288 + (k - 288) = k by omega) ▸
      controlCap288 ⟨k - 288, by omega⟩
  · exact (show 320 + (k - 320) = k by omega) ▸
      controlCap320 ⟨k - 320, by omega⟩
  · exact (show 352 + (k - 352) = k by omega) ▸
      controlCap352 ⟨k - 352, by omega⟩
  · exact (show 384 + (k - 384) = k by omega) ▸
      controlCap384 ⟨k - 384, by omega⟩
  · exact (show 416 + (k - 416) = k by omega) ▸
      controlCap416 ⟨k - 416, by omega⟩
  · exact (show 448 + (k - 448) = k by omega) ▸
      controlCap448 ⟨k - 448, by omega⟩
  · exact (show 480 + (k - 480) = k by omega) ▸
      controlCap480 ⟨k - 480, by omega⟩
  · exact (show 512 + (k - 512) = k by omega) ▸
      controlCap512 ⟨k - 512, by omega⟩

private theorem refined_cubic_sample_coarse {i : ℕ} (hi : 0 < i) (hmax : i ≤ 66560) :
    |refinedSplineSample i| ≤ 2000000000000000 := by
  let k := refinedCubicPieceIndex i
  let x : ℚ := (2 * (i : ℚ) - 1) / 256 - k
  have hk : k < 518 := by
    unfold k refinedCubicPieceIndex
    rw [show refinedKnots.size = 521 by decide +kernel]
    exact (min_le_right _ _).trans_lt (by decide)
  obtain ⟨hx₀, hx₁⟩ := refined_sample_piece_coordinate hi hmax
  have hC := allControlCaps k hk
  unfold refinedControlCap at hC
  obtain ⟨ha, hb, hc, hd⟩ := hC
  have hv := refined_cubic_piece_bounds (k := k) (lo := -1900000000000000)
    (hi := 1900000000000000) (by norm_num only : (0 : ℚ) < 3) hx₀ hx₁
    ⟨⟨(abs_le.mp ha).1, (abs_le.mp hb).1, (abs_le.mp hc).1, (abs_le.mp hd).1⟩,
      ⟨(abs_le.mp ha).2, (abs_le.mp hb).2, (abs_le.mp hc).2, (abs_le.mp hd).2⟩⟩
  have hval : |refinedCubicValue i| ≤ 1900000000000000 := by
    rw [refined_cubic_value_eq_piece]
    exact abs_le.mpr hv
  have he := refined_sample_cubic_error_le hi hmax
  have hs : |(refinedSplineSample i : ℚ)| ≤ 2000000000000000 := by
    calc
      _ = |(refinedSplineSample i : ℚ) - refinedCubicValue i + refinedCubicValue i| :=
        congrArg abs (sub_add_cancel _ _).symm
      _ ≤ |(refinedSplineSample i : ℚ) - refinedCubicValue i| + |refinedCubicValue i| :=
        abs_add_le _ _
      _ ≤ _ := (add_le_add he hval).trans (by norm_num only)
  exact_mod_cast hs

private theorem refined_decay_sample_coarse {a : ℤ} (ha : |a| ≤ 2000000000000000) :
    |refinedDecaySample a| ≤ 2000000000000000 := by
  unfold refinedDecaySample
  apply refined_round_abs_le (by decide : 0 < 40961)
  all_goals
    norm_num only at ⊢
    linarith only [(abs_le.mp ha).1, (abs_le.mp ha).2]



/-- Every stored height has absolute value at most twice the sample scale.
Bernstein bounds cover the cubic region, and rounded decay preserves the bound. -/
theorem refined_spline_sample_coarse (i : ℕ) : |refinedSplineSample i| ≤ 2000000000000000 := by
  by_cases hzero : i = 0 ∨ 289280 ≤ i
  · rw [refinedSplineSample, ite_eq_left hzero]
    norm_num only
  by_cases hc : i ≤ 66560
  · have hi : 0 < i := Nat.pos_of_ne_zero fun h ↦ hzero (Or.inl h)
    exact refined_cubic_sample_coarse hi hc
  rw [refinedSplineSample, ite_eq_right hzero, ite_eq_right hc]
  have h (n : ℕ) : |(refinedDecaySample^[n]) refinedBridgeSample| ≤ 2000000000000000 := by
    induction n with
    | zero => decide +kernel
    | succ n ih => rw [Function.iterate_succ_apply']; exact refined_decay_sample_coarse ih
  exact h _

/-- The certified height bound controls every integer convolution coefficient. -/
theorem refined_conv_coeff_coarse (k : ℕ) :
    |refinedSplineConvCoeff k| ≤ 1157116000000000000000000000000000000 := by
  have h := refined_conv_coeff_abs_le k (by norm_num only : (0 : ℤ) ≤ 2000000000000000)
    refined_spline_sample_coarse
  exact h.trans (by norm_num only)

/-- The global weighted remainder bound reduces to the weighted knot heights
once the boundary control values, which fix the jump, are known. -/
theorem refined_remainder_le_of_weighted_samples
    (hcontrols : refinedSplineControls 66559 =
      (63133706173457548083536370178480405, 63135521918439741270570670135080546,
        63137337658093746726095595679475616, 63139153392409262845109844402159978))
    (hSample : ∀ i : ℕ, |(refinedSplineSample i : ℝ) / 10 ^ 15| *
      Real.exp ((i : ℝ) / 20480 - 13 / 8) ≤ 2.1) :
    ∀ u : ℝ, |refinedAppendixRemainder u| ≤ 150 * Real.exp (-u / 2) := by
  obtain ⟨h₀,h₁⟩ := refined_appendix_jump_bounds hcontrols
  exact refined_remainder_bound_of_weighted refined_conv_coeff_coarse h₀.le
    (h₁.le.trans (by norm_num only)) (refined_spline_linear_weighted_le hSample)

end PseudoPrime.PrimeTestBounds.MillerRabin
