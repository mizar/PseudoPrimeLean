/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineZetaGamma
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineClipEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Appendix A remainder bound from integer spline heights -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem refined_weighted_sample_near
    (hSample :
      ∀ i : ℕ, |(refinedSplineSample i : ℝ) / 10 ^ 15| * Real.exp ((i : ℝ) / 20480 - 13 / 8) ≤ 2.1)
    (i : ℕ) {u : ℝ} (hu : u / 2 ≤ (i : ℝ) / 20480 - 13 / 8 + 1 / 20480) :
    |(refinedSplineSample i : ℝ) / 10 ^ 15| * Real.exp (u / 2) ≤ 2.2 := by
  have hs : Real.exp (1 / 20480 : ℝ) ≤ 1.01 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num only) (by norm_num only)).trans
      (by norm_num only)
  calc
    _ ≤ |(refinedSplineSample i : ℝ) / 10 ^ 15| * Real.exp ((i : ℝ) / 20480 - 13 / 8 + 1 / 20480) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) (abs_nonneg _)
    _ =
        (|(refinedSplineSample i : ℝ) / 10 ^ 15| * Real.exp ((i : ℝ) / 20480 - 13 / 8)) *
          Real.exp (1 / 20480) :=
      by rw [Real.exp_add, mul_assoc]
    _ ≤ (2.1 : ℝ) * 1.01 := mul_le_mul (hSample i) hs (Real.exp_pos _).le (by norm_num only)
    _ ≤ _ := by norm_num only

/-- The weighted absolute value of the actual linear spline is at most 2.2
on the real line. Between grid points, each endpoint weight changes by at
most the exponential of half a grid step. -/
theorem refined_spline_linear_weighted_le
    (hSample :
      ∀ i : ℕ, |(refinedSplineSample i : ℝ) / 10 ^ 15| * Real.exp ((i : ℝ) / 20480 - 13 / 8) ≤ 2.1)
    (u : ℝ) : |refinedSplineLinear u| * Real.exp (u / 2) ≤ 2.2 := by
  by_cases hz : u ≤ -13 / 4 ∨ 25 ≤ u
  · rw [refined_spline_linear_zero hz, abs_zero, zero_mul]
    norm_num only
  let z : ℝ := 10240 * (u + 13 / 4)
  have hz₀ : 0 ≤ z := by
    dsimp only [z]; push Not at hz; linarith only [hz.1]
  have hz₁ : z < 289280 := by
    dsimp only [z]; push Not at hz; linarith only [hz.2]
  let i := ⌊z⌋₊
  let t := z - i
  have hi : i < 289280 := (Nat.floor_lt hz₀).mpr hz₁
  have ht₀ : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hz₀)
  have ht₁ : t ≤ 1 :=
    (sub_le_iff_le_add.mpr (by simpa only [add_comm] using (Nat.lt_floor_add_one z).le))
  have hcoord : ((i : ℝ) + t) / 10240 - 13 / 4 = u := by
    dsimp only [t, z]
    ring
  have hparam : u / 2 = ((i : ℝ) + t) / 20480 - 13 / 8 := by linarith only [hcoord]
  have ha := refined_weighted_sample_near hSample i (u := u) (by linarith only [hparam, ht₁])
  have hb :=
    refined_weighted_sample_near hSample (i + 1) (u := u)
      (by
        rw [Nat.cast_succ]
        linarith only [hparam, ht₁])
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
  calc
    _ ≤ ((1 - t) * |A| + t * |B|) * Real.exp (u / 2) :=
      mul_le_mul_of_nonneg_right h₀ (Real.exp_pos _).le
    _ = (1 - t) * (|A| * Real.exp (u / 2)) + t * (|B| * Real.exp (u / 2)) := by ring
    _ ≤ (1 - t) * 2.2 + t * 2.2 :=
      add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht₁))
        (mul_le_mul_of_nonneg_left hb ht₀)
    _ = _ := by ring

private theorem cubic_bernstein_ge_const {a b c d L x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (ha : L ≤ a)
    (hb : L ≤ b) (hc : L ≤ c) (hd : L ≤ d) : L ≤ cubicBernstein a b c d x := by
  have hy := sub_nonneg.mpr hx.2
  have h₁ := mul_le_mul_of_nonneg_left ha (pow_nonneg hy 3)
  have h₂ :=
    mul_le_mul_of_nonneg_left hb
      (mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 3) hx.1) (sq_nonneg (1 - x)))
  have h₃ :=
    mul_le_mul_of_nonneg_left hc
      (mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 3) (sq_nonneg x)) hy)
  have h₄ := mul_le_mul_of_nonneg_left hd (pow_nonneg hx.1 3)
  rw [show L = (1 - x) ^ 3 * L + 3 * x * (1 - x) ^ 2 * L + 3 * x ^ 2 * (1 - x) * L + x ^ 3 * L from
      by ring]
  exact add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄

private theorem refined_clip_subcell_coarse {j : ℕ} {x y t C : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hC : 0 ≤ C)
    (h :
      let q := refinedSplineControls j
      |(q.1 : ℝ)| ≤ C ∧ |(q.2.1 : ℝ)| ≤ C ∧ |(q.2.2.1 : ℝ)| ≤ C ∧ |(q.2.2.2 : ℝ)| ≤ C) :
    -C / (6 * 10240 * (10 ^ 15) ^ 2) ≤ refinedSplineClipSubcell j x y t := by
  rcases he : refinedSplineControls j with ⟨a, b, c, d⟩
  rw [he] at h
  obtain ⟨ha, hb, hc, hd⟩ := h
  have hc' (u : ℝ) (hu : |u| ≤ C) : -C ≤ splineLowerControl u := by
    exact le_min (abs_le.mp hu).1 (by linarith only [(abs_le.mp hu).2, hC])
  let s := (1 - t) * x + t * y
  have h₀ : 0 ≤ s := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx.1) (mul_nonneg ht.1 hy.1)
  have h₁ : s ≤ 1 := by
    have hsum :=
      add_le_add (mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hy.2 ht.1)
    simpa only [mul_one, sub_add_cancel] using hsum
  have hl := cubic_bernstein_ge_const ⟨h₀, h₁⟩ (hc' a ha) (hc' b hb) (hc' c hc) (hc' d hd)
  have hr := (cubic_bernstein_refined_lower (a : ℝ) b c d x y t hx hy ht).1
  simp only [refinedSplineClipSubcell, he]
  exact div_le_div_of_nonneg_right (hl.trans hr) (by norm_num only)

private theorem refined_coarse_controls (j : ℕ)
    (hcoeff : ∀ k : ℕ, |refinedSplineConvCoeff k| ≤ 1157116000000000000000000000000000000) :
    let q := refinedSplineControls j
    |(q.1 : ℝ)| ≤ 6942696000000000000000000000000000000 ∧
      |(q.2.1 : ℝ)| ≤ 6942696000000000000000000000000000000 ∧
      |(q.2.2.1 : ℝ)| ≤ 6942696000000000000000000000000000000 ∧
      |(q.2.2.2 : ℝ)| ≤ 6942696000000000000000000000000000000 := by
  let f (i : ℕ) := if i < 3 then 0 else refinedSplineConvCoeff (i - 3)
  have hf (i : ℕ) : |(f i : ℝ)| ≤ 1157116000000000000000000000000000000 := by
    have hi : |f i| ≤ 1157116000000000000000000000000000000 := by
      unfold f
      split
      · norm_num only
      · exact hcoeff _
    exact_mod_cast hi
  have h := refined_spline_controls_eq j
  change
    refinedSplineControls j =
      (f j + 4 * f (j + 1) + f (j + 2), 4 * f (j + 1) + 2 * f (j + 2),
        2 * f (j + 1) + 4 * f (j + 2), f (j + 1) + 4 * f (j + 2) + f (j + 3)) at h
  rw [h]
  norm_num only [Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    linarith only [(abs_le.mp (hf j)).1, (abs_le.mp (hf j)).2, (abs_le.mp (hf (j + 1))).1,
      (abs_le.mp (hf (j + 1))).2, (abs_le.mp (hf (j + 2))).1, (abs_le.mp (hf (j + 2))).2,
      (abs_le.mp (hf (j + 3))).1, (abs_le.mp (hf (j + 3))).2]

/-- On the negative half-line, the clipped polynomial remains between the
certified constant lower bound and zero, which gives the gamma majorant. -/
theorem refined_remainder_neg_bound
    (hcoeff : ∀ k : ℕ, |refinedSplineConvCoeff k| ≤ 1157116000000000000000000000000000000) {u : ℝ}
    (hu : u < 0) : |refinedAppendixRemainder u| ≤ 150 * Real.exp (-u / 2) := by
  rw [refinedAppendixRemainder, ite_eq_right hu.not_ge, sub_zero]
  let e : ℝ := 155 / 10 ^ 8
  let K := refinedSplineClipKernel refinedGainCells.toFinset e u
  change |K| ≤ _
  have hK₁ : K ≤ 0 := by
    have hclip := refined_spline_clip_kernel_le (fine := refinedGainCells.toFinset) (e := e) hu
    let a := refinedSplineTranslatedKernel e u
    by_cases ha : a ≤ 0
    · exact hclip.trans ((min_le_left a (-a / 3)).trans ha)
    · exact hclip.trans ((min_le_right a (-a / 3)).trans (by linarith only [not_le.mp ha]))
  have hK₀ : -114 ≤ K := by
    dsimp only [K]
    rw [refinedSplineClipKernel, ite_eq_right hu.not_ge]
    let z : ℝ := 10240 * (u - e + 13 / 2)
    by_cases hz : z ∈ Set.Ico (0 : ℝ) 578560
    · simp only [← show z = 10240 * (u - e + 13 / 2) from rfl, ite_eq_left hz]
      let j := ⌊z⌋₊
      let s := z - j
      let n : ℕ := if j ∈ refinedGainCells.toFinset then 128 else 1
      let k := ⌊(n : ℝ) * s⌋₊
      have hs₀ : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le hz.1)
      have hs₁ : s < 1 :=
        sub_lt_iff_lt_add.mpr (by simpa only [add_comm] using Nat.lt_floor_add_one z)
      have hn : 0 < n := by
        by_cases h : j ∈ refinedGainCells.toFinset <;> norm_num only [n, h, ite_true, ite_false]
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hns : 0 ≤ (n : ℝ) * s := mul_nonneg hn'.le hs₀
      have hk : k < n :=
        (Nat.floor_lt hns).mpr (by simpa only [mul_one] using mul_lt_mul_of_pos_left hs₁ hn')
      have hb : ((k : ℝ) + 1) / n ≤ 1 :=
        (div_le_iff₀ hn').mpr
          (by
            simpa only [one_mul, Nat.cast_succ] using
              (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt hk))
      have ha : (k : ℝ) / n ≤ ((k : ℝ) + 1) / n :=
        div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hn'.le
      have ht₀ : 0 ≤ (n : ℝ) * s - k := sub_nonneg.mpr (Nat.floor_le hns)
      have ht₁ : (n : ℝ) * s - k ≤ 1 :=
        (sub_lt_iff_lt_add.mpr
            (by simpa only [add_comm] using Nat.lt_floor_add_one ((n : ℝ) * s))).le
      have hx := div_nonneg (Nat.cast_nonneg k) hn'.le
      have hlo :=
        refined_clip_subcell_coarse ⟨hx, ha.trans hb⟩ ⟨hx.trans ha, hb⟩ ⟨ht₀, ht₁⟩
          (by norm_num only) (refined_coarse_controls j hcoeff)
      exact
        (by norm_num only :
              (-114 : ℝ) ≤
                -6942696000000000000000000000000000000 / (6 * 10240 * (10 ^ 15) ^ 2)).trans
          hlo
    · have hnot : ¬10240 * (u - e + 13 / 2) ∈ Set.Ico (0 : ℝ) 578560 := hz
      simp only [ite_eq_right hnot]
      norm_num only
  have he : 1 ≤ Real.exp (-u / 2) := Real.one_le_exp (by linarith only [hu])
  rw [abs_of_nonpos hK₁]
  calc
    -K ≤ 114 := by linarith only [hK₀]
    _ ≤ 150 * Real.exp (-u / 2) := by nlinarith only [he]

/-- The weighted majorant holds globally once the nonnegative-side spline
and jump estimates have been supplied. The negative side uses the certified cubic controls. -/
theorem refined_remainder_bound_of_weighted
    (hcoeff : ∀ k : ℕ, |refinedSplineConvCoeff k| ≤ 1157116000000000000000000000000000000)
    (hj₀ : 0 ≤ refinedAppendixJump) (hj : refinedAppendixJump ≤ 2)
    (h : ∀ v : ℝ, |refinedSplineLinear v| * Real.exp (v / 2) ≤ 2.2) :
    ∀ u : ℝ, |refinedAppendixRemainder u| ≤ 150 * Real.exp (-u / 2) := by
  intro u
  rcases le_or_gt 0 u with hu | hu
  · exact refined_remainder_nonneg_bound hu hj₀ hj h
  · exact refined_remainder_neg_bound hcoeff hu

end PseudoPrime.PrimeTestBounds.MillerRabin
