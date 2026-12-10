/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineNorm
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleOverlapTicks
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineHeightBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleScalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Certified absolute mass on the middle correlation overlap -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem overlap_controls_cast (k : ℕ) :
    let b := overlapControls6 k
    refinedCubicControls k 0 3 =
      ⟨(b.1 : ℚ) * (1000 / 6), (b.2.1 : ℚ) * (1000 / 6), (b.2.2.1 : ℚ) * (1000 / 6),
        (b.2.2.2 : ℚ) * (1000 / 6)⟩ := by
  dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals
    norm_num only [refinedCubicControls, overlapControls6, refinedCubicPiece]
    push_cast only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_ofNat]
    ring

private theorem overlap_control_le {k : ℕ} {n : ℤ} (hn : n.natAbs ≤ overlapPieceCap6 k) :
    |(n : ℚ) * (1000 / 6)| ≤ (overlapPieceCap6 k : ℚ) * (1000 / 6) := by
  have hcast : (n.natAbs : ℚ) = |(n : ℚ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [abs_mul, abs_of_nonneg (by norm_num only : (0 : ℚ) ≤ 1000 / 6), ← hcast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by norm_num only)

private theorem overlap_cubic_cap (k : ℕ) {x : ℚ} (hx : x ∈ Set.Icc (0 : ℚ) 3) :
    |refinedCubicPiece k x| ≤ (overlapPieceCap6 k : ℚ) * (1000 / 6) := by
  let b := refinedCubicControls k 0 3
  have h₁ : |b.1| ≤ (overlapPieceCap6 k : ℚ) * (1000 / 6) := by
    dsimp only [b]
    rw [overlap_controls_cast]
    exact overlap_control_le ((le_max_left _ _).trans (le_max_left _ _))
  have h₂ : |b.2.1| ≤ (overlapPieceCap6 k : ℚ) * (1000 / 6) := by
    dsimp only [b]
    rw [overlap_controls_cast]
    exact overlap_control_le ((le_max_right _ _).trans (le_max_left _ _))
  have h₃ : |b.2.2.1| ≤ (overlapPieceCap6 k : ℚ) * (1000 / 6) := by
    dsimp only [b]
    rw [overlap_controls_cast]
    exact overlap_control_le ((le_max_left _ _).trans (le_max_right _ _))
  have h₄ : |b.2.2.2| ≤ (overlapPieceCap6 k : ℚ) * (1000 / 6) := by
    dsimp only [b]
    rw [overlap_controls_cast]
    exact overlap_control_le ((le_max_right _ _).trans (le_max_right _ _))
  exact
    abs_le.mpr
      (refined_cubic_piece_bounds (by norm_num only) hx.1 hx.2
        ⟨⟨(abs_le.mp h₁).1, (abs_le.mp h₂).1, (abs_le.mp h₃).1, (abs_le.mp h₄).1⟩,
          ⟨(abs_le.mp h₁).2, (abs_le.mp h₂).2, (abs_le.mp h₃).2, (abs_le.mp h₄).2⟩⟩)

private theorem overlap_round_cap (j : ℕ) :
    ((max (overlapPieceCap6 (j - 2)) (overlapPieceCap6 (j - 1)) : ℕ) : ℚ) * (1000 / 6) + 1 / 2 ≤
      (overlapCap j : ℚ) * 10 ^ 8 := by
  let n := max (overlapPieceCap6 (j - 2)) (overlapPieceCap6 (j - 1))
  have h : 1000 * n + 3 ≤ 600000000 * overlapCap j := by
    have hv := Nat.mod_add_div (1000 * n + 600000002) 600000000
    have hm : (1000 * n + 600000002) % 600000000 ≤ 599999999 :=
      Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    change 1000 * n + 3 ≤ 600000000 * ((1000 * n + 600000002) / 600000000)
    linarith only [hv, hm]
  have h' : 1000 * (n : ℚ) + 3 ≤ 600000000 * (overlapCap j : ℚ) := by exact_mod_cast h
  change (n : ℚ) * (1000 / 6) + 1 / 2 ≤ _
  linarith only [h']

private theorem overlap_piece_index {i j : ℕ} (hlo : j * 128 ≤ i) (hhi : i ≤ (j + 1) * 128)
    (hi : i ≤ 65536) : refinedCubicPieceIndex i = j - 2 ∨ refinedCubicPieceIndex i = j - 1 := by
  rw [refined_cubic_index_of_prefix hi]
  have hL : j ≤ (i + 127) / 128 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (hlo.trans (Nat.le_add_right i 127))
  have hU : (i + 127) / 128 < j + 2 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr (by linarith only [hhi])
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hU) with h | h
  · exact Or.inr (by rw [h, Nat.succ_sub_succ_eq_sub])
  · exact Or.inl (congrArg (fun n : ℕ ↦ n - 2) (le_antisymm (Nat.lt_succ_iff.mp h) hL))

private theorem overlap_sample_le {i j : ℕ} (hj : j < 420) (hlo : j * 128 ≤ i)
    (hhi : i ≤ (j + 1) * 128) :
    |(refinedSplineSample i : ℝ) / 10 ^ 15| ≤ (overlapCap j : ℝ) / 10 ^ 7 := by
  by_cases hz : i = 0
  · simp only [hz, refined_spline_start_zero, Int.cast_zero, zero_div, abs_zero]
    exact div_nonneg (Nat.cast_nonneg _) (by norm_num only)
  have hi := Nat.pos_of_ne_zero hz
  have hmax : i ≤ 65536 := hhi.trans (by linarith only [hj])
  let k := refinedCubicPieceIndex i
  have hk : overlapPieceCap6 k ≤ max (overlapPieceCap6 (j - 2)) (overlapPieceCap6 (j - 1)) := by
    rcases overlap_piece_index hlo hhi hmax with h | h
    · rw [show k = j - 2 from h]
      exact le_max_left _ _
    · rw [show k = j - 1 from h]
      exact le_max_right _ _
  have hcoord := refined_sample_piece_coordinate hi (hmax.trans (by decide))
  have hc := overlap_cubic_cap k hcoord
  rw [← refined_cubic_value_eq_piece] at hc
  have hround := refined_sample_cubic_error_le hi (hmax.trans (by decide))
  have hr : |(refinedSplineSample i : ℚ)| ≤ (overlapCap j : ℚ) * 10 ^ 8 := by
    have hK :=
      mul_le_mul_of_nonneg_right
        (show
          (overlapPieceCap6 k : ℚ) ≤ (max (overlapPieceCap6 (j - 2)) (overlapPieceCap6 (j - 1)) : ℕ)
          by exact_mod_cast hk)
        (by norm_num only : (0 : ℚ) ≤ 1000 / 6)
    have hadd :=
      (abs_add_le ((refinedSplineSample i : ℚ) - refinedCubicValue i) (refinedCubicValue i))
    rw [sub_add_cancel] at hadd
    linarith only [hK, hc, hround, overlap_round_cap j, hadd]
  have hreal : |(refinedSplineSample i : ℝ)| ≤ (overlapCap j : ℝ) * 10 ^ 8 := by exact_mod_cast hr
  rw [abs_div, abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 10 ^ 15)]
  apply (div_le_iff₀ (by norm_num only : (0 : ℝ) < 10 ^ 15)).mpr
  convert hreal using 1
  ring

private theorem overlap_weight_ratio : Real.exp (-(1 / 8 : ℝ)) ≤ 883 / 1000 := by
  have h₀ : (-(1 / 8 : ℝ)) ≤ 0 := by norm_num only
  exact
    mid_exp_upper (x := -(1 / 8 : ℝ))
      (by
        rw [abs_of_nonpos h₀]; norm_num only)
      (by
        rw [midExpError, abs_of_nonpos h₀]
        norm_num only [midExp24, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial])

private theorem overlap_weight_start : Real.exp (13 / 8 : ℝ) ≤ 5.1 := by
  have h :=
    mid_exp_upper (x := 13 / 16) (u := 2.258) (by norm_num only)
      (by
        rw [midExpError, abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 13 / 16)]
        norm_num only [midExp24, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial])
  calc
    _ = Real.exp ((2 : ℕ) * (13 / 16 : ℝ)) := congrArg Real.exp (by norm_num only)
    _ = Real.exp (13 / 16 : ℝ) ^ 2 := Real.exp_natCast_mul 2 _
    _ ≤ (2.258 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_nonneg _) h 2
    _ ≤ _ := by norm_num only

private theorem overlap_coarse_weight_le (j : ℕ) :
    Real.exp ((13 / 8 : ℝ) - (j : ℝ) / 8) ≤ (overlapWeight j : ℝ) / 10 ^ 8 := by
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_div, sub_zero]
    exact overlap_weight_start.trans_eq (by norm_num only [overlapWeight, Nat.cast_ofNat])
  | succ j
    ih =>
    have hr : 883 * overlapWeight j ≤ 1000 * overlapWeight (j + 1) := by
      have hv := Nat.mod_add_div (883 * overlapWeight j + 999) 1000
      have hm : (883 * overlapWeight j + 999) % 1000 ≤ 999 :=
        Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      dsimp only [overlapWeight]
      linarith only [hv, hm]
    have hr' : (883 : ℝ) * (overlapWeight j : ℝ) ≤ 1000 * (overlapWeight (j + 1) : ℝ) := by
      exact_mod_cast hr
    rw [Nat.cast_succ,
      show (13 / 8 : ℝ) - ((j : ℝ) + 1) / 8 = (13 / 8 - (j : ℝ) / 8) + -(1 / 8) by ring,
      Real.exp_add]
    exact
      (mul_le_mul ih overlap_weight_ratio (Real.exp_nonneg _)
            (div_nonneg (Nat.cast_nonneg _) (by norm_num only))).trans
        (by linarith only [hr'])

private theorem overlap_weight_le (j : ℕ) :
    Real.exp ((13 / 8 : ℝ) - (j : ℝ) / 160) ≤ (overlapWeight (j / 20) : ℝ) / 10 ^ 8 := by
  have h : (((j / 20 : ℕ) : ℝ) * 20) ≤ (j : ℝ) := by exact_mod_cast Nat.div_mul_le_self j 20
  exact (Real.exp_le_exp.mpr (by linarith only [h])).trans (overlap_coarse_weight_le _)

private theorem overlap_height_le {j : ℕ} (hj : j < 420) {v : ℝ}
    (hv : v ∈ Set.Ioo ((j : ℝ) / 80 - 13 / 4) (((j + 1 : ℕ) : ℝ) / 80 - 13 / 4)) :
    |refinedSplineLinear v| ≤ (overlapCap j : ℝ) / 10 ^ 7 := by
  let z : ℝ := 10240 * (v + 13 / 4)
  have hlo' : (j : ℝ) * 128 ≤ z := by
    dsimp only [z]; linarith only [hv.1]
  have hhi' : z < (((j + 1) * 128 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    dsimp only [z]
    linarith only [hv.2]
  have hz : 0 ≤ z := (mul_nonneg (Nat.cast_nonneg _) (by norm_num only)).trans hlo'
  let i := ⌊z⌋₊
  let t := z - i
  have hlo : j * 128 ≤ i :=
    (Nat.le_floor_iff hz).mpr (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hlo')
  have hhi : i < (j + 1) * 128 := (Nat.floor_lt hz).mpr hhi'
  have hi : i < 289280 := hhi.trans_le (by linarith only [hj])
  have ht₀ : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hz)
  have ht₁ : t ≤ 1 :=
    (sub_le_iff_le_add.mpr (by simpa only [add_comm] using (Nat.lt_floor_add_one z).le))
  have hcoord : ((i : ℝ) + t) / 10240 - 13 / 4 = v := by
    dsimp only [t, z]
    ring
  have ha := overlap_sample_le hj hlo hhi.le
  have hb := overlap_sample_le hj (hlo.trans (Nat.le_succ _)) hhi
  have hcell := refined_spline_linear_cell hi ht₀ ht₁
  rw [hcoord] at hcell
  rw [hcell]
  let A : ℝ := (refinedSplineSample i : ℝ) / 10 ^ 15
  let B : ℝ := (refinedSplineSample (i + 1) : ℝ) / 10 ^ 15
  rw [show
      ((1 - t) * (refinedSplineSample i : ℝ) + t * (refinedSplineSample (i + 1) : ℝ)) / 10 ^ 15 =
        (1 - t) * A + t * B
      by
      dsimp only [A, B]; ring]
  have h₀ := abs_add_le ((1 - t) * A) (t * B)
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht₁), abs_of_nonneg ht₀] at h₀
  exact
    h₀.trans
      ((add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht₁))
            (mul_le_mul_of_nonneg_left hb ht₀)).trans_eq
        (by ring))

/-- A prefix of the certified heights bounds the integral of any continuous
nonnegative weight controlled on each open cell by an integer tick. -/
private theorem overlap_mass_of_ticks {w : ℝ → ℝ} {tick : ℕ → ℕ} {M U : ℝ} {count : ℕ}
    (hcount : count ≤ 420) (hU : (count : ℝ) / 80 - 13 / 4 = U) (hcw : Continuous w)
    (hn : ∀ v, 0 ≤ w v)
    (ht :
      ∀ (j : ℕ),
        j < count →
          ∀ v ∈ Set.Ioo ((j : ℝ) / 80 - 13 / 4) (((j + 1 : ℕ) : ℝ) / 80 - 13 / 4),
            w v ≤ (tick j : ℝ) / 10 ^ 8)
    (hB : ((∑ j ∈ Finset.range count, overlapCap j * tick j : ℕ) : ℝ) ≤ M * (80 * 10 ^ 15)) :
    (∫ v in Set.Icc (-(13 / 4) : ℝ) U, |refinedSplineLinear v| * w v) ≤ M := by
  let a (j : ℕ) : ℝ := (j : ℝ) / 80 - 13 / 4
  let f (v : ℝ) := |refinedSplineLinear v| * w v
  have hc : Continuous f := continuous_refined_spline_linear.abs.mul hcw
  have hsum :=
    intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (a := a) (n :=
      count) (fun j _ ↦ hc.intervalIntegrable (a j) (a (j + 1)))
  have hcell (j : ℕ) (hj : j < count) :
    (∫ v in a j..a (j + 1), f v) ≤ ((overlapCap j * tick j : ℕ) : ℝ) / (80 * 10 ^ 15) := by
    let B : ℝ := (overlapCap j : ℝ) / 10 ^ 7 * ((tick j : ℝ) / 10 ^ 8)
    have hab : a j ≤ a (j + 1) := by
      simp only [a, Nat.cast_succ]; linarith only
    calc
      _ ≤ ∫ _ in a j..a (j + 1), B := by
        apply
          intervalIntegral.integral_mono_on_of_le_Ioo hab (hc.intervalIntegrable _ _)
            intervalIntegrable_const
        intro v hv
        exact
          mul_le_mul (overlap_height_le (hj.trans_le hcount) hv) (ht j hj v hv) (hn v)
            (div_nonneg (Nat.cast_nonneg _) (by norm_num only))
      _ = _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul, Nat.cast_mul]
        simp only [a, B, Nat.cast_succ]
        ring
  have hab : (-(13 / 4) : ℝ) ≤ U := by linarith only [hU, Nat.cast_nonneg (α := ℝ) count]
  change (∫ v in Set.Icc (-(13 / 4) : ℝ) U, f v) ≤ _
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have ha₀ : a 0 = -(13 / 4 : ℝ) := by norm_num only [a]
  rw [← ha₀, ← hU, ← hsum]
  calc
    _ ≤ ∑ j ∈ Finset.range count, ((overlapCap j * tick j : ℕ) : ℝ) / (80 * 10 ^ 15) :=
      Finset.sum_le_sum (fun j hj ↦ hcell j (Finset.mem_range.mp hj))
    _ ≤ _ := by
      rw [← Finset.sum_div, ← Nat.cast_sum]
      exact (div_le_iff₀ (by norm_num only)).mpr hB

/-- On the overlap of the shifted correlation, the absolute spline mass
with the negative half-weight is at most 2.1. -/
theorem refined_mid_overlap_mass_certified :
    (∫ v in Set.Icc (-(13 / 4) : ℝ) 2, |refinedSplineLinear v| * Real.exp (-v / 2)) ≤ 2.1 := by
  refine
    overlap_mass_of_ticks (count := 420) (tick := fun j ↦ overlapWeight (j / 20)) (by decide)
      (by norm_num only) (Real.continuous_exp.comp (continuous_neg.div_const 2))
      (fun _ ↦ Real.exp_nonneg _) ?_ ?_
  · intro j _ v hv
    exact (Real.exp_le_exp.mpr (by linarith only [hv.1])).trans (overlap_weight_le j)
  · have h :
      ((∑ j ∈ Finset.range 420, overlapCap j * overlapWeight (j / 20) : ℕ) : ℝ) ≤
        168000000000000000 := by
      exact_mod_cast overlap_ticks_le
    exact h.trans_eq (by norm_num only)

/-- With the negative half-weight, shorter overlap intervals have smaller
certified masses. The three cutoffs are used when the correlation argument
is at least 24, 25, or 26, respectively. -/
theorem refined_overlap_prefix_masses :
    (∫ v in Set.Icc (-(13 / 4) : ℝ) 1, |refinedSplineLinear v| * Real.exp (-v / 2)) ≤ 1.575 ∧
      (∫ v in Set.Icc (-(13 / 4) : ℝ) 0, |refinedSplineLinear v| * Real.exp (-v / 2)) ≤ 0.75625 ∧
      (∫ v in Set.Icc (-(13 / 4) : ℝ) (-1), |refinedSplineLinear v| * Real.exp (-v / 2)) ≤
        0.0375 := by
  have h (k : ℕ) {U M : ℝ} (hk : k ≤ 420) (hU : (k : ℝ) / 80 - 13 / 4 = U)
    (hB :
      ((∑ j ∈ Finset.range k, overlapCap j * overlapWeight (j / 20) : ℕ) : ℝ) ≤
        M * (80 * 10 ^ 15)) :
    (∫ v in Set.Icc (-(13 / 4) : ℝ) U, |refinedSplineLinear v| * Real.exp (-v / 2)) ≤ M :=
    overlap_mass_of_ticks hk hU (Real.continuous_exp.comp (continuous_neg.div_const 2))
      (fun _ ↦ Real.exp_nonneg _)
      (fun j _ _ hv ↦ (Real.exp_le_exp.mpr (by linarith only [hv.1])).trans (overlap_weight_le j))
      hB
  refine
    ⟨h 340 (by decide) (by norm_num only) ?_, h 260 (by decide) (by norm_num only) ?_,
      h 180 (by decide) (by norm_num only) ?_⟩
  · rw [show (1.575 : ℝ) * (80 * 10 ^ 15) = 126000000000000000 by norm_num only]
    exact_mod_cast overlap_prefix_ticks_le.2.2
  · rw [show (0.75625 : ℝ) * (80 * 10 ^ 15) = 60500000000000000 by norm_num only]
    exact_mod_cast overlap_prefix_ticks_le.2.1
  · rw [show (0.0375 : ℝ) * (80 * 10 ^ 15) = 3000000000000000 by norm_num only]
    exact_mod_cast overlap_prefix_ticks_le.1

/-- At the right edge of each block, the positive half-weight equals
one of the exponential weights already certified in reverse order. -/
private theorem overlap_positive_weight_le {j : ℕ} (hj : j < 420) {v : ℝ}
    (hv : v ≤ ((j + 1 : ℕ) : ℝ) / 80 - 13 / 4) :
    Real.exp (v / 2) ≤ (overlapWeight (25 - j / 20) : ℝ) / 10 ^ 8 := by
  have hk : j / 20 ≤ 25 := (Nat.div_le_div_right hj.le).trans (by decide : 420 / 20 ≤ 25)
  have hh : j + 1 ≤ (j / 20 + 1) * 20 := by
    calc
      _ = (j % 20 + 1) + 20 * (j / 20) := by rw [add_right_comm, Nat.mod_add_div]
      _ ≤ 20 + 20 * (j / 20) :=
        Nat.add_le_add_right (Nat.succ_le_of_lt (Nat.mod_lt j (by decide))) _
      _ = _ := by ring
  have hh' : (j : ℝ) + 1 ≤ ((j / 20 : ℕ) + (1 : ℝ)) * 20 := by exact_mod_cast hh
  refine (Real.exp_le_exp.mpr ?_).trans (overlap_coarse_weight_le (25 - j / 20))
  rw [Nat.cast_sub hk, Nat.cast_ofNat]
  have hv' := hv
  rw [Nat.cast_succ] at hv'
  linarith only [hv', hh']

/-- The same cells give absolute spline mass at most 3.54 with the
positive half-weight, used when one convolution factor is in the decay tail. -/
theorem refined_mid_positive_mass_certified :
    (∫ v in Set.Icc (-(13 / 4) : ℝ) 2, |refinedSplineLinear v| * Real.exp (v / 2)) ≤ 3.54 := by
  refine
    overlap_mass_of_ticks (count := 420) (tick := fun j ↦ overlapWeight (25 - j / 20)) (by decide)
      (by norm_num only) (Real.continuous_exp.comp (continuous_id.div_const 2))
      (fun _ ↦ Real.exp_nonneg _) ?_ ?_
  · intro j hj v hv
    exact overlap_positive_weight_le hj hv.2.le
  · have h :
      ((∑ j ∈ Finset.range 420, overlapCap j * overlapWeight (25 - j / 20) : ℕ) : ℝ) ≤
        283200000000000000 := by
      exact_mod_cast overlap_positive_ticks_le
    exact h.trans_eq (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
