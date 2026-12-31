/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveSigns
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveSigns
import PseudoPrime.PrimeTestBounds.MillerRabin.PackedLaneSums
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedLaneMask
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedPolynomial
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineHeightBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedGuardedBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedGuardedWindows
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedDigitBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedSignChecks
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedSignSweep
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Packed coefficients for negative parent intervals -/

noncomputable section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check that each coefficient in the negative range is at least `-2 ^ 114`. -/
private theorem lower_mask :
    laneSigns (centered + (2 ^ 127 + 2 ^ 114) * laneRepunit 578560) 0 66562 =
      (2 ^ 127) * laneRepunit 66562 := by
  exact
    sweep_set (checked_blocks_fit lower_guard_fit)
      (adjusted_digits_eq coefficient_blocks_eq _ lower_guard_fit) 0 66562 (by decide +kernel)

/-- Check that each coefficient in the negative range is less than `2 ^ 114`. -/
private theorem upper_mask :
    laneSigns (centered + (2 ^ 127 - 2 ^ 114) * laneRepunit 578560) 0 66562 = 0 := by
  exact
    sweep_clear (checked_blocks_fit upper_guard_fit)
      (adjusted_digits_eq coefficient_blocks_eq _ upper_guard_fit) 0 66562 (by decide +kernel)

/-- Read the two bounds on a negative-range coefficient from the masks. -/
private theorem negative_bound {i : ℕ} (hi : i < 66562) :
    -(2 : ℤ) ^ 114 ≤ refinedSplineConvCoeff i ∧ refinedSplineConvCoeff i < 2 ^ 114 := by
  have hlo :=
    set_at (word := centered + (2 ^ 127 + 2 ^ 114) * laneRepunit 578560) (start := 0) (count :=
      66562) (j := i) lower_mask (Nat.zero_le i) hi
  have hhi :=
    clear_at (word := centered + (2 ^ 127 - 2 ^ 114) * laneRepunit 578560) (start := 0) (count :=
      66562) (j := i) upper_mask (Nat.zero_le i) hi
  have hl := coeff_bit ((2 ^ 127) + (2 ^ 114)) (hi.trans (by decide)) (by decide) (by decide)
  have hu := coeff_bit ((2 ^ 127) - (2 ^ 114)) (hi.trans (by decide)) (by decide) (by decide)
  constructor
  · have hh := hl.mp hlo
    rwa [show (2 ^ 127 : ℤ) - (((2 ^ 127) + (2 ^ 114) : ℕ) : ℤ) = -(2 : ℤ) ^ 114 by decide] at hh
  · rw [show (2 ^ 127 : ℤ) - (((2 ^ 127) - (2 ^ 114) : ℕ) : ℤ) = (2 : ℤ) ^ 114 by decide] at hu
    exact lt_of_not_ge fun h ↦ Bool.noConfusion (hhi.symm.trans (hu.mpr h))

/-- Identify the guarded word with the individual guarded coefficients. -/
private theorem negative_guard_pack :
    centered + 2 ^ 127 * laneRepunit 578560 =
      Nat.ofDigits (2 ^ 128)
        (List.ofFn fun i : Fin 578560 ↦ ((2 : ℤ) ^ 127 + refinedSplineConvCoeff i).toNat) := by
  apply Int.ofNat_inj.mp
  refine (coeff_guard_eval (2 ^ 127)).trans ?_
  symm
  simpa only [Nat.cast_pow, Nat.cast_ofNat, refined_sample_poly_square_coeff] using
    signed_poly_pack_eval (refinedSamplePoly ^ 2)
      (refined_sample_square_degree.trans_lt (by decide : 578556 < 578560)) (g := 2 ^ 127)
      (fun i _ ↦ by
        rw [refined_sample_poly_square_coeff]
        exact (lane_add_guard_fits (refined_conv_coeff_coarse i) (by decide) (by decide)).1)

public section

/-- The sign bit of each raw convolution coefficient in a contiguous interval. -/
def refinedNegCoeffMask (start count : ℕ) : ℕ :=
  laneSigns (centered + 2 ^ 127 * laneRepunit 578560) start count

/-- The sign bit of each forward second difference in a contiguous interval. -/
def refinedNegDeltaMask (start count : ℕ) : ℕ :=
  laneSigns (guardedDifferences centered) (start + 2) count

/-- The bounded digit-sum residue computes an ordinary signed coefficient sum. -/
def refinedNegPackedSum (start count : ℕ) : ℤ :=
  let digits :=
    ((centered + 2 ^ 127 * laneRepunit 578560) >>> (128 * start)) &&& (2 ^ (128 * count) - 1)
  (((digits % (2 ^ 128 - 1) : ℕ) : ℤ) - (count : ℤ) * (2 ^ 127 - 2 ^ 114)) % (2 ^ 128 - 1) -
    (count : ℤ) * 2 ^ 114

/-- Extract one original coefficient from a checked guarded digit. -/
def refinedNegPackedCoeff (j : ℕ) : ℤ :=
  ((((centered + 2 ^ 127 * laneRepunit 578560) >>> (128 * j)) % 2 ^ 128 : ℕ) : ℤ) - 2 ^ 127

/-- Guarded digits compute the actual coefficients. -/
theorem refined_neg_packed_coeff_eq {j : ℕ} (hj : j < 578560) :
    refinedNegPackedCoeff j = refinedSplineConvCoeff j := by
  have hf (i : ℕ) :=
    lane_add_guard_fits (refined_conv_coeff_coarse i)
      (by decide : (1157116000000000000000000000000000000 : ℤ) ≤ 2 ^ 127)
      (by decide : (2 : ℤ) ^ 127 + 1157116000000000000000000000000000000 < 2 ^ 128)
  have h :=
    signed_poly_lane (refined_sample_square_degree.trans_lt (by decide)) hj
      (fun i _ ↦ by
        rw [refined_sample_poly_square_coeff]; exact hf i)
      (coeff_guard_eval (2 ^ 127))
  rw [refined_sample_poly_square_coeff] at h
  unfold refinedNegPackedCoeff
  rw [h]
  simp only [Nat.cast_pow, Nat.cast_ofNat, add_sub_cancel_left]

/-- Short windows of the signed convolution sum exactly by modular extraction. -/
theorem refined_neg_packed_sum_eq {start count : ℕ} (he : start + count ≤ 66562)
    (hn : count ≤ 4096) :
    refinedNegPackedSum start count =
      ∑ k ∈ Finset.range count, refinedSplineConvCoeff (start + k) := by
  let f (i : Fin 578560) := ((2 : ℤ) ^ 127 + refinedSplineConvCoeff i).toNat
  let c (i : Fin count) := refinedSplineConvCoeff (start + i)
  let g : ℤ := 2 ^ 127 - 2 ^ 114
  let shifted (i : Fin count) : ℤ := 2 ^ 114 + c i
  have hfit (i : ℕ) :=
    lane_add_guard_fits (refined_conv_coeff_coarse i)
      (by decide : (1157116000000000000000000000000000000 : ℤ) ≤ 2 ^ 127)
      (by decide : (2 : ℤ) ^ 127 + 1157116000000000000000000000000000000 < 2 ^ 128)
  have hd (i : Fin 578560) : f i < 2 ^ 128 := by
    apply Int.ofNat_lt.mp
    rw [show (f i : ℤ) = (2 : ℤ) ^ 127 + refinedSplineConvCoeff i from
        Int.toNat_of_nonneg (hfit i).1]
    exact (hfit i).2
  have hguard (i : Fin count) : g + shifted i = 2 ^ 127 + c i := by
    dsimp only [g, shifted]
    ring
  have hb (i : Fin count) := negative_bound ((Nat.add_lt_add_left i.isLt start).trans_le he)
  have hlo : 0 ≤ ∑ i, shifted i :=
    Finset.sum_nonneg
      (fun i _ ↦ by
        have h : -(2 : ℤ) ^ 114 ≤ c i := (hb i).1
        dsimp only [shifted]
        linarith only [h])
  have hsum : (∑ i, shifted i) ≤ (count : ℤ) * (2 ^ 114 + 2 ^ 114) := by
    calc
      _ ≤ ∑ _i : Fin count, ((2 : ℤ) ^ 114 + 2 ^ 114) :=
        Finset.sum_le_sum (fun i _ ↦ add_le_add (le_refl _) (hb i).2.le)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (count : ℤ) ≤ 4096 := by exact_mod_cast hn
  have hhi : (∑ i, shifted i) < 2 ^ 128 - 1 :=
    (hsum.trans (mul_le_mul_of_nonneg_right hn' (by decide))).trans_lt (by decide)
  have hw :=
    guarded_lane_sum shifted g
      (fun i ↦ by
        rw [hguard]; exact (hfit _).1)
      hlo hhi
  unfold refinedNegPackedSum
  dsimp only
  rw [negative_guard_pack, packed_lane_window f hd (he.trans (by decide)), Finset.sum_range]
  have h : (∑ i, shifted i) - (count : ℤ) * 2 ^ 114 = ∑ i, c i := by
    simp only [shifted, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, add_sub_cancel_left]
  simpa only [f, c, hguard, g] using congrArg (· - (count : ℤ) * 2 ^ 114) hw |>.trans h

/-- The target mask for a window whose lanes all have the chosen sign. -/
def refinedNegSignMask (s : Bool) (count : ℕ) : ℕ :=
  if s then 2 ^ 127 * laneRepunit count else 0

/-- A uniform coefficient mask proves every sign in its interval. -/
theorem refined_neg_coeff_mask {start count j : ℕ} {s : Bool}
    (h : refinedNegCoeffMask start count = refinedNegSignMask s count) (hs : start ≤ j)
    (he : j < start + count) (hj : j < 578560) :
    0 ≤ (if s then (1 : ℤ) else -1) * refinedSplineConvCoeff j := by
  have hb := coeff_bit (2 ^ 127) hj (by decide) (by decide)
  rw [show (2 : ℤ) ^ 127 - (((2 : ℕ) ^ 127 : ℕ) : ℤ) = 0 by decide] at hb
  cases s
  · have h0 :=
      clear_at (word := centered + 2 ^ 127 * laneRepunit 578560) (start := start) (count := count)
        (j := j) h hs he
    have hn : refinedSplineConvCoeff j < 0 :=
      lt_of_not_ge fun hh ↦ Bool.noConfusion (h0.symm.trans (hb.mpr hh))
    simpa only [Bool.false_eq_true, ite_false, neg_one_mul] using neg_nonneg.mpr hn.le
  · have h1 :=
      set_at (word := centered + 2 ^ 127 * laneRepunit 578560) (start := start) (count := count)
        (j := j) h hs he
    simpa only [ite_true, one_mul] using hb.mp h1

/-- A uniform difference mask proves each second-difference sign in its interval. -/
theorem refined_neg_delta_mask {start count j : ℕ} {s : Bool}
    (h : refinedNegDeltaMask start count = refinedNegSignMask s count) (hs : start ≤ j)
    (he : j < start + count) (hj : j + 2 < 578562) :
    0 ≤
      (if s then (1 : ℤ) else -1) *
        (refinedSplineConvCoeff j - 2 * refinedSplineConvCoeff (j + 1) +
          refinedSplineConvCoeff (j + 2)) := by
  rw [← refined_second_diff_coeff]
  have hb := diff_bit hj
  have hs' := Nat.add_le_add_right hs 2
  have he' : j + 2 < start + 2 + count := by
    rw [Nat.add_right_comm start 2 count]
    exact Nat.add_lt_add_right he 2
  cases s
  · have h0 :=
      clear_at (word := guardedDifferences centered) (start := start + 2) (count := count) (j :=
        j + 2) h hs' he'
    have hn : refinedSecondDiffPoly.coeff (j + 2) < 0 :=
      lt_of_not_ge fun hh ↦ Bool.noConfusion (h0.symm.trans (hb.mpr hh))
    simpa only [Bool.false_eq_true, ite_false, neg_one_mul] using neg_nonneg.mpr hn.le
  · have h1 :=
      set_at (word := guardedDifferences centered) (start := start + 2) (count := count) (j :=
        j + 2) h hs' he'
    simpa only [ite_true, one_mul] using hb.mp h1

end

end PseudoPrime.PrimeTestBounds.MillerRabin
