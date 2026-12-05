/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineSamples
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! # Integral convolution of the fixed staircase -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- One half-open cell of width `h` and height `c` starting at `a`. -/
private noncomputable def splineBox (h a c : ℝ) (v : ℝ) : ℝ :=
  (Set.Ico a (a + h)).indicator (fun _ ↦ c) v

/-- The product of a cell and a reflected cell is constant on their intersection. -/
private theorem box_product (h a b c d u : ℝ) :
    (fun v ↦ splineBox h a c v * splineBox h b d (u - v)) =
      (Set.Ico a (a + h) ∩ Set.Ioc (u - b - h) (u - b)).indicator (fun _ ↦ c * d) := by
  funext v
  have he : u - v ∈ Set.Ico b (b + h) ↔ v ∈ Set.Ioc (u - b - h) (u - b) := by
    rw [Set.mem_Ico, Set.mem_Ioc]
    exact
      ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith only [h₂], by linarith only [h₁]⟩, fun ⟨h₁, h₂⟩ ↦
        ⟨by linarith only [h₂], by linarith only [h₁]⟩⟩
  simp only [splineBox, Set.indicator_apply, Set.mem_inter_iff, he]
  by_cases ha : v ∈ Set.Ico a (a + h) <;> by_cases hb : v ∈ Set.Ioc (u - b - h) (u - b) <;>
    simp only [ha, hb, true_and, false_and, and_false, ite_true, ite_false, mul_zero, zero_mul]

/-- The product of two cells, one reflected, is integrable because the
intersection is measurable and is contained in a bounded interval. -/
private theorem integrable_box_product (h a b c d u : ℝ) :
    MeasureTheory.Integrable (fun v ↦ splineBox h a c v * splineBox h b d (u - v)) := by
  rw [box_product]
  apply MeasureTheory.integrable_indicator_iff (measurableSet_Ico.inter measurableSet_Ioc) |>.2
  have hfinite : MeasureTheory.volume (Set.Ico a (a + h) ∩ Set.Ioc (u - b - h) (u - b)) < ⊤ :=
    (MeasureTheory.measure_mono Set.inter_subset_left).trans_lt
      (by
        rw [Real.volume_Ico]
        exact ENNReal.ofReal_lt_top)
  exact MeasureTheory.integrableOn_const hfinite.ne

/-- Removing the endpoints of the overlap interval does not affect its volume.
The resulting real measure is the nonnegative length of the intersection. -/
private theorem overlap_real_volume (h a b u : ℝ) :
    MeasureTheory.volume.real (Set.Ico a (a + h) ∩ Set.Ioc (u - b - h) (u - b)) =
      max 0 (min (a + h) (u - b) - max a (u - b - h)) := by
  have he :
    Set.Ico a (a + h) ∩ Set.Ioc (u - b - h) (u - b) =ᵐ[MeasureTheory.volume]
      Set.Icc a (a + h) ∩ Set.Icc (u - b - h) (u - b) :=
    Filter.EventuallyEqSet.inter MeasureTheory.Ico_ae_eq_Icc MeasureTheory.Ioc_ae_eq_Icc
  rw [MeasureTheory.measureReal_def, MeasureTheory.measure_congr he, Set.Icc_inter_Icc,
    Real.volume_Icc, ENNReal.toReal_ofReal']
  exact max_comm _ _

/-- The integral of the overlap is the product of the heights times the
cell width and a unit triangular hat centered at the sum of the cell centers. -/
private theorem integral_box_product {h : ℝ} (hh : 0 < h) (a b c d u : ℝ) :
    (∫ v : ℝ, splineBox h a c v * splineBox h b d (u - v)) =
      c * d * h * splineGridHat ((u - a - b) / h - 1) := by
  rw [box_product,
    MeasureTheory.integral_indicator_const _ (measurableSet_Ico.inter measurableSet_Ioc),
    smul_eq_mul, overlap_real_volume]
  have hlen :
    max 0 (min (a + h) (u - b) - max a (u - b - h)) = h * splineGridHat ((u - a - b) / h - 1) := by
    rw [splineGridHat]
    rcases le_total (u - b) (a + h) with he | he
    · have ha : u - b - h ≤ a := by linarith only [he]
      have hz : (u - a - b) / h - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ hh, one_mul]
        linarith only [he]
      rw [min_eq_right he, max_eq_left ha, abs_of_nonpos hz, mul_max_of_nonneg _ _ hh.le, mul_zero]
      congr 1
      rw [mul_sub, mul_one, mul_neg, mul_sub, mul_one, mul_div_cancel₀ _ hh.ne']
      ring
    · have ha : a ≤ u - b - h := by linarith only [he]
      have hz : 0 ≤ (u - a - b) / h - 1 := by
        rw [sub_nonneg, le_div_iff₀ hh, one_mul]
        linarith only [he]
      rw [min_eq_left he, max_eq_right ha, abs_of_nonneg hz, mul_max_of_nonneg _ _ hh.le, mul_zero]
      congr 1
      rw [mul_sub, mul_one, mul_sub, mul_one, mul_div_cancel₀ _ hh.ne']
      ring
  rw [hlen]
  ring

/-- A finite prefix of the sampled staircase, expressed as individual cells. -/
private noncomputable def splineStaircase (N : ℕ) (v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N,
    splineBox (1 / 1280) ((i : ℝ) / 1280 - 13 / 4) ((splineSample i : ℝ) / 10 ^ 15) v

/-- The fixed staircase used in the spline test function. The height is
constant on each half-open cell and zero outside the sampled region. -/
noncomputable def fixedSplineStaircase (v : ℝ) : ℝ :=
  splineStaircase 36160 v

/-- Expand the staircase product and integrate each pair of cells.
The product finset retains both cell indices for grouping by their sum. -/
private theorem spline_integral_as_pairs (N : ℕ) (u : ℝ) :
    (∫ v : ℝ, splineStaircase N v * splineStaircase N (u - v)) =
      ∑ ij ∈ Finset.range N ×ˢ Finset.range N,
        ((splineSample ij.1 * splineSample ij.2 : ℤ) : ℝ) / (1280 * (10 ^ 15 : ℝ) ^ 2) *
          splineGridHat (1280 * (u + 13 / 2) - ((ij.1 + ij.2 + 1 : ℕ) : ℝ)) := by
  let box (i : ℕ) := splineBox (1 / 1280) ((i : ℝ) / 1280 - 13 / 4) ((splineSample i : ℝ) / 10 ^ 15)
  have hexpand (v : ℝ) :
    splineStaircase N v * splineStaircase N (u - v) =
      ∑ ij ∈ Finset.range N ×ˢ Finset.range N, box ij.1 v * box ij.2 (u - v) := by
    rw [splineStaircase, splineStaircase, Finset.sum_product, Finset.sum_mul]
    simp only [box, Finset.mul_sum]
  simp only [hexpand]
  rw [MeasureTheory.integral_finsetSum _ (fun _ _ ↦ integrable_box_product _ _ _ _ _ _)]
  apply Finset.sum_congr rfl
  intro ij _
  rw [integral_box_product (by norm_num only : (0 : ℝ) < 1 / 1280), Int.cast_mul]
  congr 1
  · ring
  · congr 1
    simp only [Nat.cast_add, Nat.cast_one]
    ring

/-- Grouping ordered cells by the sum of their indices gives exactly the
integer convolution coefficient. For a fixed sum, the first index ranges
over the interval in the coefficient definition. -/
private theorem spline_fiber_coeff (n k : ℕ) :
    (∑ ij ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun ij ↦ ij.1 + ij.2 = k),
        splineSample ij.1 * splineSample ij.2) =
      ∑ i ∈ Finset.Icc (k - n) (min k n), splineSample i * splineSample (k - i) := by
  refine Finset.sum_bij (fun ij _ ↦ ij.1) ?_ ?_ ?_ ?_
  · intro ij hij
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hm
    have hi' : ij.1 ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hj' : ij.2 ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact
      Finset.mem_Icc.mpr
        ⟨Nat.sub_le_of_le_add (he ▸ Nat.add_le_add_left hj' ij.1),
          le_min (he ▸ Nat.le_add_right ij.1 ij.2) hi'⟩
  · intro ij hij kl hkl h
    have hi := (Finset.mem_filter.mp hij).2
    have hk := (Finset.mem_filter.mp hkl).2
    exact Prod.ext h (Nat.add_left_cancel (h ▸ hi.trans hk.symm))
  · intro i hi
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
    have hk : i ≤ k := (le_min_iff.mp hhi).1
    have hni : i + (k - i) = k := Nat.add_sub_of_le hk
    exact
      ⟨(i, k - i),
        Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min_iff.mp hhi).2),
                Finset.mem_range.mpr
                  (Nat.lt_succ_of_le
                    (Nat.sub_le_of_le_add
                      (by exact (Nat.sub_le_iff_le_add.mp hlo).trans_eq (Nat.add_comm i n))))⟩,
            hni⟩,
        rfl⟩
  · intro ij hij
    rw [← (Finset.mem_filter.mp hij).2, Nat.add_sub_cancel_left]

/-- Reindex the pair sum by the center node of each triangular hat.
All terms in a fiber share their weight and sum to the convolution coefficient. -/
private theorem spline_regroup (n : ℕ) (W : ℕ → ℝ) :
    (∑ ij ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        ((splineSample ij.1 * splineSample ij.2 : ℤ) : ℝ) * W (ij.1 + ij.2 + 1)) =
      ∑ k ∈ Finset.range (2 * n + 3),
        (if k = 0 then 0
          else
            ((∑ i ∈ Finset.Icc (k - 1 - n) (min (k - 1) n),
                  splineSample i * splineSample (k - 1 - i) :
                ℤ) :
              ℝ)) *
          W k := by
  let P := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  let K := Finset.range (2 * n + 3)
  let node (ij : ℕ × ℕ) := ij.1 + ij.2 + 1
  have hm : (↑P : Set (ℕ × ℕ)).MapsTo node K := by
    intro ij hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    have h :=
      Nat.add_le_add (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    apply Finset.mem_range.mpr
    change ij.1 + ij.2 + 1 < 2 * n + 3
    rw [two_mul]
    exact (Nat.add_le_add_right h 1).trans_lt (Nat.add_lt_add_left (by decide) _)
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ =
        (∑ ij ∈ P.filter (fun ij ↦ node ij = k),
            ((splineSample ij.1 * splineSample ij.2 : ℤ) : ℝ)) *
          W k :=
      by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      rw [show ij.1 + ij.2 + 1 = k from (Finset.mem_filter.mp hij).2]
    _ = _ := by
      cases k with
      | zero =>
        rw [ite_eq_left rfl, zero_mul]
        have hsum :
          (∑ ij ∈ P.filter (fun ij ↦ node ij = 0),
              ((splineSample ij.1 * splineSample ij.2 : ℤ) : ℝ)) =
            0 := by
          apply Finset.sum_eq_zero
          intro ij hij
          exact (Nat.succ_ne_zero _ (Finset.mem_filter.mp hij).2).elim
        rw [hsum, zero_mul]
      | succ k =>
        rw [ite_eq_right (Nat.succ_ne_zero k), Nat.succ_sub_one, ← Int.cast_sum]
        have hf : P.filter (fun ij ↦ node ij = k.succ) = P.filter (fun ij ↦ ij.1 + ij.2 = k) :=
          Finset.filter_congr (fun _ _ ↦ Nat.succ_inj)
        rw [hf, spline_fiber_coeff]

/-- The appendix's fixed grid spline is the integral convolution of the
fixed staircase with itself, including at grid knots. -/
theorem fixed_spline_eq_integral (u : ℝ) :
    fixedSpline u = ∫ v : ℝ, fixedSplineStaircase v * fixedSplineStaircase (u - v) := by
  let W (k : ℕ) := splineGridHat (1280 * (u + 13 / 2) - k)
  let C : ℝ := 1280 * (10 ^ 15 : ℝ) ^ 2
  have h := spline_regroup 36159 W
  change _ = ∑ k ∈ Finset.range 72321, _ at h
  have hf (k : ℕ) :
    ((if k = 0 then 0 else (splineConvCoeff (k - 1) : ℝ)) * W k) / C = splineGridValue k * W k := by
    by_cases hk : k = 0
    · rw [ite_eq_left hk, zero_mul, zero_div, splineGridValue, ite_eq_left hk, zero_mul]
    · rw [ite_eq_right hk, splineGridValue, ite_eq_right hk, mul_div_right_comm]
  simp only [fixedSplineStaircase, spline_integral_as_pairs, fixedSpline]
  change
    (∑ k ∈ Finset.range 72321, splineGridValue k * W k) =
      ∑ ij ∈ Finset.range 36160 ×ˢ Finset.range 36160,
        ((splineSample ij.1 * splineSample ij.2 : ℤ) : ℝ) / C * W (ij.1 + ij.2 + 1)
  simp only [← mul_div_right_comm, ← Finset.sum_div]
  rw [h, Finset.sum_div]
  exact Finset.sum_congr rfl (fun k _ ↦ (hf k).symm)

/-- Two grid cells with different indices are disjoint. The half-open
convention ensures disjointness even when the cells share a grid knot. -/
private theorem spline_cells_disjoint {i j : ℕ} (hne : i ≠ j) :
    Disjoint (Set.Ico ((i : ℝ) / 1280 - 13 / 4) ((i : ℝ) / 1280 - 13 / 4 + 1 / 1280))
      (Set.Ico ((j : ℝ) / 1280 - 13 / 4) ((j : ℝ) / 1280 - 13 / 4 + 1 / 1280)) := by
  refine Set.disjoint_left.mpr (fun v hi hj ↦ ?_)
  rcases lt_or_gt_of_ne hne with hij | hji
  · have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
    exact (not_lt_of_ge hj.1) (hi.2.trans_le (by linarith only [h]))
  · have h : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hji
    exact (not_lt_of_ge hi.1) (hj.2.trans_le (by linarith only [h]))

/-- The square of a finite staircase is the staircase of the squared heights.
Integrating cell by cell gives the sample square sum times the cell width. -/
private theorem integral_staircase_sq (N : ℕ) :
    (∫ v : ℝ, splineStaircase N v ^ 2) =
      ∑ i ∈ Finset.range N, (splineSample i : ℝ) ^ 2 / (1280 * (10 ^ 15 : ℝ) ^ 2) := by
  let box (i : ℕ) := splineBox (1 / 1280) ((i : ℝ) / 1280 - 13 / 4) ((splineSample i : ℝ) / 10 ^ 15)
  have hsq (v : ℝ) : splineStaircase N v ^ 2 = ∑ i ∈ Finset.range N, box i v ^ 2 := by
    rw [splineStaircase, sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    change box i v * (∑ j ∈ Finset.range N, box j v) = box i v ^ 2
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi (fun j _ hji ↦ ?_), sq]
    have hd := spline_cells_disjoint hji.symm
    dsimp only [box, splineBox]
    by_cases hi : v ∈ Set.Ico ((i : ℝ) / 1280 - 13 / 4) ((i : ℝ) / 1280 - 13 / 4 + 1 / 1280)
    · have hj := fun hj ↦ Set.disjoint_left.mp hd hi hj
      rw [Set.indicator_of_notMem hj, mul_zero]
    · rw [Set.indicator_of_notMem hi, zero_mul]
  have hbox (i : ℕ) :
    (fun v ↦ box i v ^ 2) =
      (Set.Ico ((i : ℝ) / 1280 - 13 / 4) ((i : ℝ) / 1280 - 13 / 4 + 1 / 1280)).indicator
        (fun _ ↦ ((splineSample i : ℝ) / 10 ^ 15) ^ 2) := by
    ext v
    simp only [box, splineBox, Set.indicator_apply]
    split
    · rfl
    · rw [zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hint (i : ℕ) : MeasureTheory.Integrable (fun v ↦ box i v ^ 2) := by
    rw [hbox]
    apply MeasureTheory.integrable_indicator_iff measurableSet_Ico |>.2
    exact
      MeasureTheory.integrableOn_const
        (by
          rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  simp only [hsq]
  rw [MeasureTheory.integral_finsetSum _ (fun i _ ↦ hint i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [hbox, MeasureTheory.integral_indicator_const _ measurableSet_Ico,
    MeasureTheory.measureReal_def, Real.volume_Ico, add_sub_cancel_left,
    ENNReal.toReal_ofReal (by norm_num only), smul_eq_mul]
  ring

/-- The squared integral norm of the fixed staircase is an exact scaled
integer sample sum. This identifies the normalization in the spline estimates. -/
theorem fixed_spline_norm_sq :
    (∫ v : ℝ, fixedSplineStaircase v ^ 2) =
      ((∑ i ∈ Finset.range 36160, splineSample i ^ 2 : ℤ) : ℝ) / (1280 * (10 ^ 15 : ℝ) ^ 2) := by
  simp only [fixedSplineStaircase, integral_staircase_sq, Int.cast_sum, Int.cast_pow,
    Finset.sum_div]

/-- The squared integral norm of the staircase, used in the conductor term. -/
@[expose]
noncomputable def fixedSplineNormSq : ℝ :=
  ∫ v : ℝ, fixedSplineStaircase v ^ 2

/-- The first 8192 cells alone give more than 2.03 in the squared integral
norm. Further cells can only add nonnegative mass. -/
theorem fixed_spline_norm_sq_gt : 2.03 < fixedSplineNormSq := by
  have hprefix :
    (∑ i ∈ Finset.range 8192, splineSample i ^ 2) ≤ ∑ i ∈ Finset.range 36160, splineSample i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by decide))
      (fun i _ _ ↦ sq_nonneg (splineSample i))
  rw [spline_prefix_square_sum] at hprefix
  have hreal :
    (2603041683031632791118235272098254 : ℝ) ≤
      ((∑ i ∈ Finset.range 36160, splineSample i ^ 2 : ℤ) : ℝ) := by
    exact_mod_cast hprefix
  rw [fixedSplineNormSq, fixed_spline_norm_sq]
  calc
    _ < (2603041683031632791118235272098254 : ℝ) / (1280 * (10 ^ 15 : ℝ) ^ 2) := by norm_num only
    _ ≤ _ := div_le_div_of_nonneg_right hreal (by norm_num only)

/-- The Laplace-weighted mass of the signed envelope at exponent (-1/2).
This is the main-term coefficient of the envelope prime sum. -/
@[expose]
noncomputable def fixedSplineMass : ℝ :=
  ∫ u : ℝ, Real.exp (-u / 2) * fixedSplineEnvelope u

end PseudoPrime.PrimeTestBounds.MillerRabin
