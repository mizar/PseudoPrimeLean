/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedFourierBudgetCertificate
import PseudoPrime.AnalyticNumberTheory.General.CosinePartition
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNonnegCosine
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCosineDerivativeBound
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedReflectedCosine
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBoundaryCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixCosine
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellBounds
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixMassBound

/-! # Reflected Appendix A Fourier bounds with a cutoff inside a positive cell -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Split a finite cosine partition at zero. The omitted part contributes
its integrated curvature with weight one. -/
private theorem cosine_integral_partition_at_zero {n : ℕ} {a : ℕ → ℝ} {f : ℝ → ℝ} {d q : ℕ → ℝ → ℝ}
    {t : ℝ} (ha : Monotone a) (ha₀ : a 0 ≤ 0) (han : 0 ≤ a (n + 1)) (hf : Continuous f)
    (hd : ∀ j < n + 1, Continuous (d j)) (hq : ∀ j < n + 1, Continuous (q j))
    (hfd : ∀ j < n + 1, ∀ x ∈ Set.Ioo (a j) (a (j + 1)), HasDerivAt f (d j x) x)
    (hdq : ∀ j < n + 1, ∀ x ∈ Set.Ioo (a j) (a (j + 1)), HasDerivAt (d j) (q j x) x)
    (hj : ∀ j < n, d j (a (j + 1)) = d (j + 1) (a (j + 1))) :
    t ^ 2 * (∫ x in (0 : ℝ)..a (n + 1), f x * Real.cos (x * t)) =
      t * (f (a (n + 1)) * Real.sin (a (n + 1) * t)) + d n (a (n + 1)) * Real.cos (a (n + 1) * t) -
        d 0 (a 0) -
        (∑ j ∈ Finset.range (n + 1), ∫ x in min 0 (a j)..min 0 (a (j + 1)), q j x) -
        (∑ j ∈ Finset.range (n + 1),
          ∫ x in max 0 (a j)..max 0 (a (j + 1)), q j x * Real.cos (x * t)) := by
  let L (k : ℕ) := min 0 (a k)
  let R (k : ℕ) := max 0 (a k)
  have hL : Monotone L := fun _ _ hab ↦ min_le_min le_rfl (ha hab)
  have hR : Monotone R := fun _ _ hab ↦ max_le_max le_rfl (ha hab)
  have hl j :
    Set.Ioo (min (L j) (L (j + 1))) (max (L j) (L (j + 1))) ⊆ Set.Ioo (a j) (a (j + 1)) := by
    rw [min_eq_left (hL (Nat.le_succ j)), max_eq_right (hL (Nat.le_succ j))]
    intro x hx
    have hx₀ := hx.2.trans_le (min_le_left (0 : ℝ) _)
    exact ⟨(min_lt_iff.mp hx.1).resolve_left hx₀.not_gt, hx.2.trans_le (min_le_right _ _)⟩
  have hr j :
    Set.Ioo (min (R j) (R (j + 1))) (max (R j) (R (j + 1))) ⊆ Set.Ioo (a j) (a (j + 1)) := by
    rw [min_eq_left (hR (Nat.le_succ j)), max_eq_right (hR (Nat.le_succ j))]
    intro x hx
    have hx₀ := (le_max_left (0 : ℝ) _).trans_lt hx.1
    exact ⟨(le_max_right _ _).trans_lt hx.1, (lt_max_iff.mp hx.2).resolve_left hx₀.not_gt⟩
  have hLeft :=
    AnalyticNumberTheory.General.cosine_integral_partition (a := L) (d := d) (q := q) (t := 0) hf
      (fun j hj ↦ (hd j hj).continuousOn) (fun j hj x hx ↦ hfd j hj x (hl j hx))
      (fun j hj x hx ↦ hdq j hj x (hl j hx)) (fun j hj ↦ (hq j hj).intervalIntegrable _ _)
  have hRight :=
    AnalyticNumberTheory.General.cosine_integral_partition (a := R) (d := d) (q := q) (t := t) hf
      (fun j hj ↦ (hd j hj).continuousOn) (fun j hj x hx ↦ hfd j hj x (hr j hx))
      (fun j hj x hx ↦ hdq j hj x (hr j hx)) (fun j hj ↦ (hq j hj).intervalIntegrable _ _)
  have hLeftStart : L 0 = a 0 := min_eq_right ha₀
  have hLeftEnd : L (n + 1) = 0 := min_eq_left han
  have hRightStart : R 0 = 0 := max_eq_left ha₀
  have hRightEnd : R (n + 1) = a (n + 1) := max_eq_right han
  simp only [hLeftStart, hLeftEnd, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, mul_zero,
    Real.cos_zero, mul_one, zero_add] at hLeft
  simp only [hRightStart, hRightEnd, zero_mul, Real.sin_zero, Real.cos_zero, mul_zero, mul_one,
    sub_zero] at hRight
  have hJ :
    (∑ j ∈ Finset.range n, (d j (L (j + 1)) - d (j + 1) (L (j + 1)))) +
        (∑ j ∈ Finset.range n,
          (d j (R (j + 1)) - d (j + 1) (R (j + 1))) * Real.cos (R (j + 1) * t)) =
      d 0 0 - d n 0 := by
    have htel : (∑ j ∈ Finset.range n, (d j 0 - d (j + 1) 0)) = d 0 0 - d n 0 := by
      simpa only [neg_sub_neg] using Finset.sum_range_sub (fun j ↦ -d j 0) n
    rw [← Finset.sum_add_distrib, ← htel]
    apply Finset.sum_congr rfl
    intro j hj'
    have hjoin := hj j (Finset.mem_range.mp hj')
    rcases le_or_gt (a (j + 1)) 0 with hs | hs
    · simp only [L, R, min_eq_right hs, max_eq_left hs, hjoin, sub_self, zero_mul, Real.cos_zero,
        mul_one, zero_add]
    · simp only [L, R, min_eq_left hs.le, max_eq_right hs.le, hjoin, sub_self, zero_mul, add_zero]
  change
    _ =
      _ - (∑ j ∈ Finset.range (n + 1), ∫ x in L j..L (j + 1), q j x) -
        (∑ j ∈ Finset.range (n + 1), ∫ x in R j..R (j + 1), q j x * Real.cos (x * t))
  linear_combination hRight + hLeft + hJ

/-- The two clipped integrals share the original curvature allowance on
each cell, including the cell that contains the cutoff. -/
private theorem cosine_cut_curvature_le {a b t : ℝ} {q : ℝ → ℝ} (hab : a ≤ b) (hq : Continuous q) :
    |(∫ x in min 0 a..min 0 b, q x) + (∫ x in max 0 a..max 0 b, q x * Real.cos (x * t))| ≤
      ∫ x in a..b, |q x| := by
  have hleft :=
    intervalIntegral.abs_integral_le_integral_abs (f := q) (μ := MeasureTheory.volume)
      (min_le_min le_rfl hab : min 0 a ≤ min 0 b)
  have hright :=
    AnalyticNumberTheory.General.abs_cosine_integral_le (t := t)
      (max_le_max le_rfl hab : max 0 a ≤ max 0 b) (hq.intervalIntegrable _ _)
  refine ((abs_add_le _ _).trans (add_le_add hleft hright)).trans_eq ?_
  rcases le_or_gt b 0 with hb | hb
  · simp only [min_eq_right (hab.trans hb), min_eq_right hb, max_eq_left (hab.trans hb),
      max_eq_left hb, intervalIntegral.integral_same, add_zero]
  rcases le_or_gt 0 a with ha | ha
  · simp only [min_eq_left ha, min_eq_left hb.le, max_eq_right ha, max_eq_right hb.le,
      intervalIntegral.integral_same, zero_add]
  simpa only [min_eq_right ha.le, min_eq_left hb.le, max_eq_left ha.le, max_eq_right hb.le] using
    (intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume) (f := fun x ↦
      |q x|) (hq.abs.intervalIntegrable a 0) (hq.abs.intervalIntegrable 0 b))

/-- The truncated positive interval has the full positive grid's curvature
budget. The first derivative term is evaluated at the original support endpoint. -/
private theorem refined_nonneg_cosine_cut {S : ℝ} (hS : 155 / 10 ^ 8 ≤ S)
    (hR : S ≤ 50 + 155 / 10 ^ 8) (t : ℝ) :
    let b := refinedPosNode S
    let f (x : ℝ) := refinedAppendixRemainder (S - x)
    let q (k : ℕ) := refinedPosRefCurvature S (578559 - k)
    ∃ C : ℝ,
      |C| ≤ (∑ k ∈ Finset.range 512000, ∫ x in b k..b (k + 1), |q k x|) ∧
        t ^ 2 * (∫ x in (0 : ℝ)..S, f x * Real.cos (x * t)) =
          t * f S * Real.sin (S * t) + refinedPosRefSlope S 66559 S * Real.cos (S * t) -
            refinedTailRefSlope S (b 0) -
            C -
            ∫ x in b 512000..S, refinedPosRefCurvature S 66559 x * Real.cos (x * t) := by
  let b := refinedPosNode S
  let f (x : ℝ) := refinedAppendixRemainder (S - x)
  let d (k : ℕ) := refinedPosRefSlope S (578559 - k)
  let q (k : ℕ) := refinedPosRefCurvature S (578559 - k)
  let c (k : ℕ) :=
    (∫ x in min 0 (b k)..min 0 (b (k + 1)), q k x) +
      ∫ x in max 0 (b k)..max 0 (b (k + 1)), q k x * Real.cos (x * t)
  have hB₀ : b 0 ≤ 0 := by
    dsimp only [b]
    rw [refined_pos_node_zero]
    exact sub_nonpos.mpr hR
  have hb : b 512000 = S - 155 / 10 ^ 8 := refined_pos_node_origin S
  have hb₀ : 0 ≤ b 512000 := by
    rw [hb]; exact sub_nonneg.mpr hS
  have hb₁ : b 512000 ≤ S := by
    rw [hb]; exact sub_le_self _ (by norm_num only)
  have hf : Continuous f :=
    (continuous_refined_appendix_remainder refined_boundary_controls_certified).comp'
      (continuous_const.sub continuous_id')
  have hC :=
    cosine_integral_partition_at_zero (n := 511999) (t := t) (d := d) (q := q)
      (refined_pos_node_mono S) hB₀ hb₀ hf (fun j _ ↦ (refined_pos_ref_continuous S (578559 - j)).1)
      (fun j _ ↦ (refined_pos_ref_continuous S (578559 - j)).2)
      (fun _ hj _ hx ↦ hasDerivAt_refined_pos_grid_model S hj hx)
      (fun j _ x _ ↦ hasDerivAt_refined_pos_ref_slope S (578559 - j) x)
      (fun _ hj ↦ refined_pos_grid_slope_join S (hj.trans (by decide)))
  obtain ⟨hs, hq⟩ := refined_pos_ref_continuous S 66559
  have hO :=
    AnalyticNumberTheory.General.cosine_integral_twice (a := b 512000) (b := S) (t := t) (f := f)
      (d := refinedPosRefSlope S 66559) (q := refinedPosRefCurvature S 66559) hf.continuousOn
      hs.continuousOn
      (fun x hx ↦
        hasDerivAt_refined_origin_pos_model S
          (by rwa [min_eq_left hb₁, max_eq_right hb₁, hb] at hx))
      (fun x _ ↦ hasDerivAt_refined_pos_ref_slope S 66559 x) (hq.intervalIntegrable _ _)
  have hfc : Continuous (fun x ↦ f x * Real.cos (x * t)) :=
    hf.mul (Real.continuous_cos.comp' (continuous_id'.mul_const t))
  refine ⟨∑ k ∈ Finset.range 512000, c k, ?_, ?_⟩
  · exact
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k _ ↦
          cosine_cut_curvature_le (refined_pos_node_mono S (Nat.le_succ k))
            (refined_pos_ref_continuous S (578559 - k)).2)
  change t ^ 2 * (∫ x in (0 : ℝ)..S, f x * Real.cos (x * t)) = _
  rw [←
    intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable 0 (b 512000))
      (hfc.intervalIntegrable (b 512000) S),
    mul_add, hO]
  change _ = _ at hC
  rw [hC]
  dsimp only [c, d]
  have hjoin := refined_pos_grid_slope_join S (k := 511999) (by decide)
  simp only [Nat.reduceAdd, Nat.reduceSub] at hjoin
  rw [Finset.sum_add_distrib, ← refined_tail_ref_slope_join S, hjoin]
  ring

/-- The absolute tail slope at a displaced endpoint accounts for the
oriented integral of the absolute exponential curvature. -/
private theorem refined_tail_slope_abs_shift (S v : ℝ) :
    |refinedTailRefSlope S v| =
      |refinedTailRefSlope S 0| + ∫ x in (0 : ℝ)..v, |refinedTailRefCurvature S x| := by
  let D (x : ℝ) := |refinedAppendixJump| / 2 * Real.exp ((x - S) / 2)
  have hD (x : ℝ) : D x = |refinedTailRefSlope S x| := by
    unfold D refinedTailRefSlope
    rw [abs_mul, abs_div, abs_neg, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2),
      abs_of_nonneg (Real.exp_nonneg _)]
  have hD' (x : ℝ) : HasDerivAt D |refinedTailRefCurvature S x| x := by
    have h :=
      ((((hasDerivAt_id x).sub_const S).div_const (2 : ℝ)).exp.const_mul
        (|refinedAppendixJump| / 2))
    dsimp only [D, id_eq] at h ⊢
    convert h using 1
    rw [refinedTailRefCurvature, abs_mul, abs_div, abs_neg,
      abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 4), abs_of_nonneg (Real.exp_nonneg _)]
    ring
  have hC : Continuous (fun x ↦ |refinedTailRefCurvature S x|) :=
    (refined_tail_ref_models S).2.1.abs
  have h :=
    intervalIntegral.integral_deriv_eq_sub' (a := 0) (b := v) D (funext fun x ↦ (hD' x).deriv)
      (fun x _ ↦ (hD' x).differentiableAt) hC.continuousOn
  rw [h, hD 0, hD v]
  ring

/-- When the reflection point cuts a positive cell, the original
curvature budget still controls the squared-frequency cosine integral. -/
private theorem refined_cosine_sq_le_cut_budget {S : ℝ} (hS : 155 / 10 ^ 8 ≤ S)
    (hR : S ≤ 50 + 155 / 10 ^ 8) (t : ℝ) :
    t ^ 2 *
        |(∫ x in (0 : ℝ)..S + 13 / 2 - 155 / 10 ^ 8,
            refinedAppendixRemainder (S - x) * Real.cos (x * t))| ≤
      refinedRefDerivativeBudget S := by
  let a (k : ℕ) := S - refinedNegNode (66559 - k) 0
  let b := refinedPosNode S
  let f (x : ℝ) := refinedAppendixRemainder (S - x)
  let L (k : ℕ) := refinedNegRefSlope S (66558 - k) (refinedAppendixDivisions (66558 - k) - 1) (a k)
  let R (k : ℕ) := refinedNegRefSlope S (66558 - k) 0 (a (k + 1))
  have hcontrols := refined_boundary_controls_certified
  have hG := continuous_refined_appendix_remainder hcontrols
  have hf : Continuous f := hG.comp' (continuous_const.sub continuous_id')
  have ha : S ≤ a 0 := le_sub_iff_add_le.mpr (add_le_of_nonpos_right refined_neg_origin_mem.1)
  have hp : b 512000 ≤ S := by
    change refinedPosNode S 512000 ≤ S
    rw [refined_pos_node_origin S]
    exact sub_le_self _ (by norm_num only)
  obtain ⟨hs, hq, hd⟩ := refined_neg_ref_models S 66559 0
  have hO :=
    AnalyticNumberTheory.General.cosine_integral_twice (a := S) (b := a 0) (t := t) (f := f) (d :=
      refinedNegRefSlope S 66559 0) (q := refinedNegRefCurvature S 66559 0) hf.continuousOn
      hs.continuousOn
      (fun x hx ↦
        hasDerivAt_refined_origin_neg_model S (by rwa [min_eq_left ha, max_eq_right ha] at hx))
      (fun x _ ↦ hd x) (hq.intervalIntegrable _ _)
  obtain ⟨C, hC, hP⟩ := refined_nonneg_cosine_cut hS hR t
  have hN := refined_neg_grid_cosine_parts S t hG
  have hc : Continuous (fun x ↦ f x * Real.cos (x * t)) :=
    hf.mul (Real.continuous_cos.comp' (continuous_id'.mul_const t))
  have hi :=
    intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hc.intervalIntegrable 0 S) (hc.intervalIntegrable S (a 0))
  have hj :=
    intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hc.intervalIntegrable 0 (a 0)) (hc.intervalIntegrable (a 0) (a 66559))
  have hend : a 66559 = S + 13 / 2 - 155 / 10 ^ 8 := refined_neg_support_end S
  have hz : f (a 66559) = 0 := by
    dsimp only [f]
    rw [hend, show S - (S + 13 / 2 - 155 / 10 ^ 8) = 155 / 10 ^ 8 - 13 / 2 by ring,
      left_support_zero hG]
  have he :
    t ^ 2 * (∫ x in (0 : ℝ)..a 66559, f x * Real.cos (x * t)) =
      R 66558 * Real.cos (a 66559 * t) - refinedTailRefSlope S (b 0) +
          (refinedPosRefSlope S 66559 S - refinedNegRefSlope S 66559 0 S) * Real.cos (S * t) +
          (refinedNegRefSlope S 66559 0 (a 0) - L 0) * Real.cos (a 0 * t) +
          (∑ k ∈ Finset.range 66558, (R k - L (k + 1)) * Real.cos (a (k + 1) * t)) +
          (∑ k ∈ Finset.range 66559, refinedNegParentError S t (66558 - k)) -
        C -
        (∫ x in b 512000..S, refinedPosRefCurvature S 66559 x * Real.cos (x * t)) -
        ∫ x in S..a 0, refinedNegRefCurvature S 66559 0 x * Real.cos (x * t) := by
    rw [← hj, ← hi, mul_add, mul_add, hO]
    dsimp only at hN
    dsimp only [a, f, L, R] at hz ⊢
    rw [hP, hN, hz, zero_mul]
    ring
  rw [← hend, ← abs_of_nonneg (sq_nonneg t), ← abs_mul]
  change |t ^ 2 * (∫ x in (0 : ℝ)..a 66559, f x * Real.cos (x * t))| ≤ _
  rw [he]
  have hJ :=
    (Finset.abs_sum_le_sum_abs (fun k ↦ (R k - L (k + 1)) * Real.cos (a (k + 1) * t))
          (Finset.range 66558)).trans
      (Finset.sum_le_sum (s := Finset.range 66558) fun k _ ↦
        refined_abs_cos_mul_le (R k - L (k + 1)) (a (k + 1) * t))
  calc
    _ ≤
        |R 66558| + |refinedTailRefSlope S (b 0)| +
          |refinedPosRefSlope S 66559 S - refinedNegRefSlope S 66559 0 S| +
          |refinedNegRefSlope S 66559 0 (a 0) - L 0| +
          (∑ k ∈ Finset.range 66558, |R k - L (k + 1)|) +
          (∑ k ∈ Finset.range 66559, refinedNegParentBudget S (66558 - k)) +
          (∑ k ∈ Finset.range 512000,
            ∫ x in b k..b (k + 1), |refinedPosRefCurvature S (578559 - k) x|) +
          (∫ x in b 512000..S, |refinedPosRefCurvature S 66559 x|) +
          ∫ x in S..a 0, |refinedNegRefCurvature S 66559 0 x| :=
      by
      apply sub_abs_bound
      · apply sub_abs_bound
        · apply sub_abs_bound
          · apply add_abs_bound
            · apply add_abs_bound
              · apply add_abs_bound
                · apply add_abs_bound
                  · exact sub_abs_bound (refined_abs_cos_mul_le _ _) le_rfl
                  · exact refined_abs_cos_mul_le _ _
                · exact refined_abs_cos_mul_le _ _
              · exact hJ
            · exact refined_neg_parent_errors_le S t
          · exact hC
        · exact
            AnalyticNumberTheory.General.abs_cosine_integral_le hp
              ((refined_pos_ref_continuous S 66559).2.intervalIntegrable _ _)
      · exact
          AnalyticNumberTheory.General.abs_cosine_integral_le ha
            ((refined_neg_ref_models S 66559 0).2.1.intervalIntegrable _ _)
    _ = _ := by
      rw [refined_tail_slope_abs_shift]
      dsimp only [refinedRefDerivativeBudget, a, b, L, R]
      ring

/-- The absolute mass of the reflected test is monotone in the cutoff
before the right support endpoint. -/
private theorem refined_cut_cosine_mass_le {S : ℝ} (hS : 0 ≤ S) (hR : S ≤ 50 + 155 / 10 ^ 8)
    (t : ℝ) :
    |∫ x in (0 : ℝ)..S + 13 / 2 - 155 / 10 ^ 8,
          refinedAppendixRemainder (S - x) * Real.cos (x * t)| ≤
      refinedRefMassBudget := by
  let l : ℝ := 155 / 10 ^ 8 - 13 / 2
  let r : ℝ := 50 + 155 / 10 ^ 8
  have hcontrols := refined_boundary_controls_certified
  have hG := continuous_refined_appendix_remainder hcontrols
  have hl : l ≤ S := (by norm_num only [l] : l ≤ 0).trans hS
  have hA (U : ℝ) :
    (∫ x in (0 : ℝ)..U + 13 / 2 - 155 / 10 ^ 8, |refinedAppendixRemainder (U - x)|) =
      ∫ u in l..U, |refinedAppendixRemainder u| := by
    rw [intervalIntegral.integral_comp_sub_left (f := fun u ↦ |refinedAppendixRemainder u|) U,
      sub_zero]
    congr 1
    dsimp only [l]
    ring
  have hMass :
    (∫ x in (0 : ℝ)..r + 13 / 2 - 155 / 10 ^ 8, |refinedAppendixRemainder (r - x)|) ≤
      refinedRefMassBudget :=
    refined_reflected_mass_le (S := r) le_rfl hcontrols
      (refined_neg_remainder_mass_total_le hcontrols) refined_pos_envelope_mass_le
  rw [hA] at hMass
  have hInt :=
    intervalIntegral.integral_mono_interval (μ := MeasureTheory.volume) (a := l) (b := S) le_rfl hl
      hR (Filter.Eventually.of_forall (fun u ↦ abs_nonneg (refinedAppendixRemainder u)))
      (hG.abs.intervalIntegrable l r)
  have hC : Continuous (fun x ↦ refinedAppendixRemainder (S - x)) :=
    hG.comp' (continuous_const.sub continuous_id')
  have h₀ : (0 : ℝ) ≤ S + 13 / 2 - 155 / 10 ^ 8 := by
    dsimp only [l] at hl
    linarith only [hl]
  exact
    (AnalyticNumberTheory.General.abs_cosine_integral_le h₀ (hC.intervalIntegrable _ _)).trans
      (by
        rw [hA]; exact hInt.trans hMass)

/-- The same certified mass and curvature budgets apply when the
reflection point is inside a positive cell, from the translated origin onward. -/
theorem refined_angular_fourier_from_origin {S : ℝ} (hS : 155 / 10 ^ 8 ≤ S) (t : ℝ) :
    ‖splineAngularFourier (refinedAppendixZetaTest S) t‖ ≤ (3800 / 231) / (1 / 4 + t ^ 2) := by
  rcases le_or_gt S (50 + 155 / 10 ^ 8) with hr | hr
  · have h₀ : 0 ≤ S := (by norm_num only : (0 : ℝ) ≤ 155 / 10 ^ 8).trans hS
    exact
      refined_angular_fourier_of_cos_bounds h₀ refined_boundary_controls_certified
        (refined_fourier_budget_certified S)
        (fun v ↦ ⟨refined_cut_cosine_mass_le h₀ hr v, refined_cosine_sq_le_cut_budget hS hr v⟩) t
  · exact refined_angular_fourier_at_support hr.le t

end PseudoPrime.PrimeTestBounds.MillerRabin
