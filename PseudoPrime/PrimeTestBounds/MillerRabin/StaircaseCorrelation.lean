/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineBoxes
public import PseudoPrime.PrimeTestBounds.MillerRabin.AngularConvolutionTests
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Normalized autocorrelation of an equally spaced staircase -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The staircase with heights `c i` on the half-open cells of width `h`
indexed by `i < N`. Its values vanish off the union of the cells. -/
noncomputable def gridStaircase (N : ℕ) (h : ℝ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, splineBox h ((i : ℝ) * h) (c i) x

/-- The autocorrelation divided by the square mass of the staircase.
Each pair of heights contributes a triangular hat centered at their
signed displacement, which makes the piecewise-linear test explicit. -/
noncomputable def gridCorrelation (N : ℕ) (h : ℝ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, c i * c j * splineGridHat (x / h - ((j : ℝ) - i))) /
    (∑ i ∈ Finset.range N, c i ^ 2)

private theorem integrable_spline_box (h a c : ℝ) : MeasureTheory.Integrable (splineBox h a c) := by
  unfold splineBox
  refine
    (MeasureTheory.integrable_indicator_iff measurableSet_Ico).2
      (MeasureTheory.integrableOn_const ?_)
  rw [Real.volume_Ico]
  exact ENNReal.ofReal_ne_top

/-- Each box is integrable, so the finite staircase is integrable. -/
theorem grid_staircase_integrable (N : ℕ) (h : ℝ) (c : ℕ → ℝ) :
    MeasureTheory.Integrable (gridStaircase N h c) :=
  MeasureTheory.integrable_finsetSum _ fun i _ ↦ integrable_spline_box h ((i : ℝ) * h) (c i)

private theorem reflect_spline_box (h a c : ℝ) :
    (fun x ↦ splineBox h a c (-x)) =ᵐ[MeasureTheory.volume] splineBox h (-a - h) c := by
  have he : -a - h + h = -a := by ring
  filter_upwards [MeasureTheory.Ico_ae_eq_Ioc (a := -a - h) (b := -a) (μ :=
      (MeasureTheory.volume : MeasureTheory.Measure ℝ))] with
    x hx
  have hm : -x ∈ Set.Ico a (a + h) ↔ x ∈ Set.Ioc (-a - h) (-a) := by
    simp only [Set.mem_Ico, Set.mem_Ioc]
    exact
      ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith only [h2], by linarith only [h1]⟩, fun ⟨h1, h2⟩ ↦
        ⟨by linarith only [h2], by linarith only [h1]⟩⟩
  simp only [splineBox, Set.indicator_apply, he, hm]
  exact if_congr hx.symm rfl rfl

private theorem grid_correlation_overlap {N : ℕ} {h : ℝ} (hh : 0 < h) (c : ℕ → ℝ) (x : ℝ) :
    (∫ y : ℝ, gridStaircase N h c (-y) * gridStaircase N h c (x - y)) =
      ∑ i ∈ Finset.range N,
        ∑ j ∈ Finset.range N, c i * c j * h * splineGridHat (x / h - ((j : ℝ) - i)) := by
  let A (i : ℕ) := -(i : ℝ) * h - h
  let B (j : ℕ) := (j : ℝ) * h
  have hA :
    (fun y ↦ gridStaircase N h c (-y)) =ᵐ[MeasureTheory.volume]
      (fun y ↦ ∑ i ∈ Finset.range N, splineBox h (A i) (c i) y) := by
    have hB :=
      (Filter.eventually_all_finset (Finset.range N)).mpr fun i _ ↦
        reflect_spline_box h ((i : ℝ) * h) (c i)
    filter_upwards [hB] with y hy
    exact Finset.sum_congr rfl fun i hi ↦ by simpa only [A, neg_mul] using hy i hi
  have he :
    (fun y ↦ gridStaircase N h c (-y) * gridStaircase N h c (x - y)) =ᵐ[MeasureTheory.volume]
      (fun y ↦
        (∑ i ∈ Finset.range N, splineBox h (A i) (c i) y) * gridStaircase N h c (x - y)) := by
    filter_upwards [hA] with y hy
    rw [hy]
  rw [MeasureTheory.integral_congr_ae he]
  simp only [gridStaircase, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [MeasureTheory.integral_finsetSum _
      (fun i _ ↦
        MeasureTheory.integrable_finsetSum _
          (fun j _ ↦ integrable_box_product h (A i) (B j) (c i) (c j) x))]
  apply Finset.sum_congr rfl
  intro i _
  rw [MeasureTheory.integral_finsetSum _
      (fun j _ ↦ integrable_box_product h (A i) (B j) (c i) (c j) x)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_box_product hh]
  congr 2
  dsimp only [A, B]
  rw [sub_div, sub_div, sub_div, neg_mul, neg_div, mul_div_cancel_right₀ _ hh.ne',
    mul_div_cancel_right₀ _ hh.ne', div_self hh.ne']
  ring

/-- The hat sum equals the normalized reflected convolution. The overlap
integrals give the hats, with half-open endpoint discrepancies on a null set. -/
theorem grid_correlation_eq_integral {N : ℕ} {h : ℝ} (hh : 0 < h) (c : ℕ → ℝ) (x : ℝ) :
    gridCorrelation N h c x =
      (∫ y : ℝ, gridStaircase N h c (-y) * gridStaircase N h c (x - y)) /
        (h * ∑ i ∈ Finset.range N, c i ^ 2) := by
  rw [grid_correlation_overlap hh, gridCorrelation]
  simp only [show ∀ a b d : ℝ, a * b * h * d = h * (a * b * d) by
        intros; ring,
    ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ hh.ne']

private theorem grid_lag_row {N i : ℕ} {z : ℝ} (hz : 0 ≤ z) (c : ℕ → ℝ) :
    (∑ j ∈ Finset.range N, c i * c j * splineGridHat (z - ((j : ℝ) - i))) =
      ∑ k ∈ Finset.range N, if i + k < N then c i * c (i + k) * splineGridHat (z - k) else 0 := by
  have hzero (j : ℕ) (hji : j < i) : c i * c j * splineGridHat (z - ((j : ℝ) - i)) = 0 := by
    have hl : (j : ℝ) + 1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt hji)
    rw [splineGridHat,
      max_eq_left
        (sub_nonpos.mpr
          ((by linarith only [hz, hl] : 1 ≤ z - ((j : ℝ) - i)).trans (le_abs_self _))),
      mul_zero]
  have hf :
    (∑ j ∈ Finset.range N, c i * c j * splineGridHat (z - ((j : ℝ) - i))) =
      ∑ j ∈ (Finset.range N).filter (i ≤ ·), c i * c j * splineGridHat (z - ((j : ℝ) - i)) :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hj' ↦
        hzero j (lt_of_not_ge fun hij ↦ hj' (Finset.mem_filter.mpr ⟨hj, hij⟩))).symm
  rw [hf, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ ↦ j - i) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := Finset.mem_filter.mp hj
    refine
      Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr ((Nat.sub_le j i).trans_lt (Finset.mem_range.mp hj'.1)), ?_⟩
    rw [Nat.add_comm i, Nat.sub_add_cancel hj'.2]
    exact Finset.mem_range.mp hj'.1
  · intro j hj k hk he
    exact
      (Nat.sub_add_cancel (Finset.mem_filter.mp hj).2).symm.trans
        ((congrArg (· + i) he).trans (Nat.sub_add_cancel (Finset.mem_filter.mp hk).2))
  · intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    exact
      ⟨i + k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk', Nat.le_add_right i k⟩,
        Nat.add_sub_cancel_left i k⟩
  · intro j hj
    have hji := (Finset.mem_filter.mp hj).2
    rw [Nat.add_comm i (j - i), Nat.sub_add_cancel hji, Nat.cast_sub hji]

private theorem grid_lag_column {N k : ℕ} (c : ℕ → ℝ) (z : ℝ) :
    (∑ i ∈ Finset.range N, if i + k < N then c i * c (i + k) * splineGridHat (z - k) else 0) =
      (∑ i ∈ Finset.range (N - k), c i * c (i + k)) * splineGridHat (z - k) := by
  rw [← Finset.sum_filter, Finset.sum_mul]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  exact
    ⟨fun h ↦ Nat.lt_sub_iff_add_lt.mpr h.2, fun h ↦
      ⟨h.trans_le (Nat.sub_le _ _), Nat.lt_sub_iff_add_lt.mp h⟩⟩

/-- On the nonnegative half-line, group the hats by their nonnegative
lag. The coefficient at lag `k` is the exact sum of pairs `c i*c (i+k)`
for `i < N-k`. The extra zero coefficient at lag `N` closes the last cell. -/
theorem grid_correlation_lags {N : ℕ} {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) (c : ℕ → ℝ) :
    gridCorrelation N h c x =
      (∑ k ∈ Finset.range (N + 1),
          (∑ i ∈ Finset.range (N - k), c i * c (i + k)) * splineGridHat (x / h - k)) /
        (∑ i ∈ Finset.range N, c i ^ 2) := by
  rw [gridCorrelation, Finset.sum_range_succ, Nat.sub_self, Finset.range_zero, Finset.sum_empty,
    zero_mul, add_zero]
  simp only [grid_lag_row (div_nonneg hx hh.le) c]
  rw [Finset.sum_comm]
  simp only [grid_lag_column]

/-- On the closed cell at lag `k`, the normalized test interpolates the
two neighboring autocorrelation coefficients. -/
theorem grid_correlation_interpolate {N k : ℕ} {h t : ℝ} (hh : 0 < h) (hk : k < N) (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) (c : ℕ → ℝ) :
    let A (j : ℕ) := ∑ i ∈ Finset.range (N - j), c i * c (i + j)
    gridCorrelation N h c (h * ((k : ℝ) + t)) =
      ((1 - t) * A k + t * A (k + 1)) / (∑ i ∈ Finset.range N, c i ^ 2) := by
  intro A
  have hx : 0 ≤ h * ((k : ℝ) + t) := mul_nonneg hh.le (add_nonneg (Nat.cast_nonneg _) ht₀)
  rw [grid_correlation_lags hh hx c, mul_div_cancel_left₀ _ hh.ne']
  congr 1
  exact
    spline_grid_interpolate _ A (Finset.mem_range.mpr (hk.trans (Nat.lt_succ_self _)))
      (Finset.mem_range.mpr (Nat.succ_lt_succ hk)) ht₀ ht₁

/-- Swapping the two cell indices negates the displacement. -/
theorem grid_correlation_even (N : ℕ) (h : ℝ) (c : ℕ → ℝ) :
    Function.Even (gridCorrelation N h c) := by
  intro x
  unfold gridCorrelation
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (c j) (c i), neg_div,
    show -(x / h) - ((i : ℝ) - j) = -(x / h - ((j : ℝ) - i)) by ring, splineGridHat, splineGridHat,
    abs_neg]

/-- Nonnegative cell heights give a nonnegative test at all displacements. -/
theorem grid_correlation_nonneg {N : ℕ} (h : ℝ) {c : ℕ → ℝ} (hc : ∀ i < N, 0 ≤ c i) (x : ℝ) :
    0 ≤ gridCorrelation N h c x := by
  unfold gridCorrelation
  exact
    div_nonneg
      (Finset.sum_nonneg fun i hi ↦
        Finset.sum_nonneg fun j hj ↦
          mul_nonneg (mul_nonneg (hc i (Finset.mem_range.mp hi)) (hc j (Finset.mem_range.mp hj)))
            (le_max_left _ _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- At zero displacement only the equal-index hats contribute. -/
theorem grid_correlation_origin {N : ℕ} (h : ℝ) {c : ℕ → ℝ}
    (hc : 0 < ∑ i ∈ Finset.range N, c i ^ 2) : gridCorrelation N h c 0 = 1 := by
  unfold gridCorrelation
  apply (div_eq_iff hc.ne').2
  rw [one_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · simp only [zero_div, sub_self, abs_zero, splineGridHat, sub_zero, max_eq_right zero_le_one,
      mul_one, pow_two]
  · intro j _ hji
    have hz : 1 ≤ |(i : ℝ) - j| := by
      rcases lt_or_gt_of_ne hji with hj | hj
      · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj.le))]
        have hj' : 1 + j ≤ i := (Nat.add_comm 1 j).le.trans (Nat.succ_le_of_lt hj)
        exact le_sub_iff_add_le.mpr (by exact_mod_cast hj')
      · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hj.le)), neg_sub]
        have hi' : 1 + i ≤ j := (Nat.add_comm 1 i).le.trans (Nat.succ_le_of_lt hj)
        exact le_sub_iff_add_le.mpr (by exact_mod_cast hi')
    rw [zero_div, zero_sub, neg_sub, splineGridHat, max_eq_left (sub_nonpos.mpr hz), mul_zero]
  · exact fun hn ↦ (hn hi).elim

/-- The test is continuous because each triangular hat is continuous. -/
theorem grid_correlation_continuous (N : ℕ) (h : ℝ) (c : ℕ → ℝ) :
    Continuous (gridCorrelation N h c) := by
  unfold gridCorrelation
  refine (continuous_finsetSum _ (fun i _ ↦ continuous_finsetSum _ (fun j _ ↦ ?_))).div_const _
  unfold splineGridHat
  exact
    continuous_const.mul
      (continuous_const.max
        (continuous_const.sub (((continuous_id.div_const h).sub continuous_const).abs)))

/-- The test vanishes from radius `N*h` onward, since all cell-pair
displacements have magnitude at most `(N-1)*h`. -/
theorem grid_correlation_zero {N : ℕ} {h x : ℝ} (hh : 0 < h) (c : ℕ → ℝ) (hx : (N : ℝ) * h ≤ |x|) :
    gridCorrelation N h c x = 0 := by
  unfold gridCorrelation
  refine
    (div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_)))
  have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hi
  have hj' : (j : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hj
  have hdiff : |(j : ℝ) - i| ≤ (N : ℝ) - 1 :=
    abs_le.mpr
      ⟨by linarith only [hi', Nat.cast_nonneg (α := ℝ) j], by
        linarith only [hj', Nat.cast_nonneg (α := ℝ) i]⟩
  have hdiv : (N : ℝ) ≤ |x / h| := by
    rw [abs_div, abs_of_pos hh, le_div_iff₀ hh]
    exact hx
  have htri := abs_sub_abs_le_abs_sub (x / h) ((j : ℝ) - i)
  rw [splineGridHat, max_eq_left (by linarith only [htri, hdiv, hdiff]), mul_zero]

/-- The closed interval bounded by the staircase length contains the support. -/
theorem grid_correlation_compact {N : ℕ} {h : ℝ} (hh : 0 < h) (c : ℕ → ℝ) :
    HasCompactSupport (gridCorrelation N h c) :=
  HasCompactSupport.intro (K := Set.Icc (-((N : ℝ) * h)) ((N : ℝ) * h)) isCompact_Icc fun _ hx ↦
    grid_correlation_zero hh c (le_of_lt (not_le.mp fun h ↦ hx (abs_le.mp h)))

private theorem grid_lag_le_square_mass (N k : ℕ) (c : ℕ → ℝ) :
    (∑ i ∈ Finset.range (N - k), c i * c (i + k)) ≤ ∑ i ∈ Finset.range N, c i ^ 2 := by
  have hleft : (∑ i ∈ Finset.range (N - k), c i ^ 2) ≤ ∑ i ∈ Finset.range N, c i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
      (fun i _ _ ↦ sq_nonneg (c i))
  have hright : (∑ i ∈ Finset.range (N - k), c (i + k) ^ 2) ≤ ∑ i ∈ Finset.range N, c i ^ 2 := by
    rw [show (∑ i ∈ Finset.range (N - k), c (i + k) ^ 2) = ∑ i ∈ Finset.range (N - k), c (k + i) ^ 2
        from Finset.sum_congr rfl fun i _ ↦ congrArg (fun j ↦ c j ^ 2) (Nat.add_comm i k)]
    rw [← Finset.sum_Ico_eq_sum_range (f := fun i ↦ c i ^ 2)]
    exact
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) (fun i _ _ ↦ sq_nonneg (c i))
  have h :=
    Finset.sum_le_sum (s := Finset.range (N - k)) fun i _ ↦
      (by nlinarith only [sq_nonneg (c i - c (i + k))] :
        2 * (c i * c (i + k)) ≤ c i ^ 2 + c (i + k) ^ 2)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  linarith only [hleft, hright, h]

/-- The normalized autocorrelation is at most its origin value. Each
lag coefficient is bounded by the square mass using `2 * a * b ≤ a ^ 2 + b ^ 2`,
and linear interpolation retains the bound. This makes the spatial
gamma integrand nonnegative. -/
theorem grid_correlation_le_one {N : ℕ} {h : ℝ} (hh : 0 < h) {c : ℕ → ℝ}
    (hc : 0 < ∑ i ∈ Finset.range N, c i ^ 2) (x : ℝ) : gridCorrelation N h c x ≤ 1 := by
  have he : gridCorrelation N h c x = gridCorrelation N h c |x| := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, grid_correlation_even N h c x]
  rw [he]
  by_cases hx : (N : ℝ) * h ≤ |x|
  · rw [grid_correlation_zero hh c (by rwa [abs_abs])]
    exact zero_le_one
  let z := |x| / h
  let k := ⌊z⌋₊
  let t := z - k
  have hz : 0 ≤ z := div_nonneg (abs_nonneg _) hh.le
  have hk : k < N :=
    Nat.cast_lt.mp ((Nat.floor_le hz).trans_lt ((div_lt_iff₀ hh).mpr (lt_of_not_ge hx)))
  have ht₀ : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hz)
  have ht₁ : t ≤ 1 := (sub_le_iff_le_add').mpr (Nat.lt_floor_add_one z).le
  have hx' : h * ((k : ℝ) + t) = |x| := by
    rw [show (k : ℝ) + t = z by
        dsimp only [t]; ring,
      show z = |x| / h from rfl, mul_div_cancel₀ _ hh.ne']
  rw [← hx', grid_correlation_interpolate hh hk ht₀ ht₁, div_le_iff₀ hc, one_mul]
  have h₀ := mul_le_mul_of_nonneg_left (grid_lag_le_square_mass N k c) (sub_nonneg.mpr ht₁)
  have h₁ := mul_le_mul_of_nonneg_left (grid_lag_le_square_mass N (k + 1) c) ht₀
  linarith only [h₀, h₁]

/-- The Fourier transform is a squared magnitude divided by the positive
square mass, hence it is real and nonnegative. -/
theorem grid_correlation_fourier {N : ℕ} {h : ℝ} (hh : 0 < h) (c : ℕ → ℝ) (t : ℝ) :
    splineAngularFourier (gridCorrelation N h c) t =
      ((‖splineAngularFourier (gridStaircase N h c) t‖ ^ 2 / (h * ∑ i ∈ Finset.range N, c i ^ 2) :
          ℝ) :
        ℂ) := by
  have hnorm := spline_angular_correlation (grid_staircase_integrable N h c) t
  rw [spline_angular_integral] at hnorm ⊢
  simp only [grid_correlation_eq_integral hh c, Complex.ofReal_div, ← mul_div_assoc,
    MeasureTheory.integral_div, hnorm]

private theorem spline_box_fourier_eq {h : ℝ} (hh : 0 ≤ h) (a c t : ℝ) :
    splineAngularFourier (splineBox h a c) t =
      ∫ x in a..a + h, Complex.exp ((-(x * t) : ℝ) * Complex.I) * (c : ℂ) := by
  rw [spline_angular_integral, intervalIntegral.integral_of_le (le_add_of_nonneg_right hh), ←
    MeasureTheory.integral_Ico_eq_integral_Ioc, ←
    MeasureTheory.integral_indicator measurableSet_Ico]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Set.Ico a (a + h) <;>
    simp only [splineBox, Set.indicator_apply, hx, ite_true, ite_false, Complex.ofReal_zero,
      mul_zero]

private theorem spline_box_fourier_width {h : ℝ} (hh : 0 ≤ h) (a c t : ℝ) :
    ‖splineAngularFourier (splineBox h a c) t‖ ≤ |c| * h := by
  rw [spline_box_fourier_eq hh]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := |c|) fun x _ ↦ ?_).trans_eq ?_
  · simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      one_mul, le_refl]
  · rw [add_sub_cancel_left, abs_of_nonneg hh]

private theorem spline_box_fourier_decay {h : ℝ} (hh : 0 ≤ h) (a c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ‖splineAngularFourier (splineBox h a c) t‖ ≤ 2 * |c| / |t| := by
  let z : ℂ := ((-t : ℝ) : ℂ) * Complex.I
  have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr ht)) Complex.I_ne_zero
  have he (x : ℝ) : z * x = ((-(x * t) : ℝ) : ℂ) * Complex.I := by
    simp only [z, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  rw [spline_box_fourier_eq hh, intervalIntegral.integral_mul_const]
  have hnorm : ‖z‖ = |t| := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, abs_neg]
  simp only [← he, integral_exp_mul_complex hz, norm_mul, norm_div, Complex.norm_real,
    Real.norm_eq_abs, hnorm]
  have hdiff : ‖Complex.exp (z * ((a + h : ℝ) : ℂ)) - Complex.exp (z * (a : ℂ))‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by norm_num only [he, Complex.norm_exp_ofReal_mul_I])
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)) (abs_nonneg _)

private theorem grid_staircase_fourier_sum (N : ℕ) (h : ℝ) (c : ℕ → ℝ) (t : ℝ) :
    splineAngularFourier (gridStaircase N h c) t =
      ∑ i ∈ Finset.range N, splineAngularFourier (splineBox h ((i : ℝ) * h) (c i)) t := by
  rw [spline_angular_integral]
  simp only [gridStaircase, Complex.ofReal_sum, Finset.mul_sum]
  rw [MeasureTheory.integral_finsetSum (Finset.range N)
      (fun i _ ↦ spline_angular_integrable (integrable_spline_box h ((i : ℝ) * h) (c i)) t)]
  exact Finset.sum_congr rfl (fun i _ ↦ (spline_angular_integral _ _).symm)

private theorem grid_staircase_fourier_width (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (c : ℕ → ℝ) (t : ℝ) :
    ‖splineAngularFourier (gridStaircase N h c) t‖ ≤ h * ∑ i ∈ Finset.range N, |c i| := by
  rw [grid_staircase_fourier_sum, Finset.mul_sum]
  exact
    (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ ↦ (spline_box_fourier_width hh _ _ _).trans_eq (mul_comm _ _))

private theorem grid_staircase_fourier_decay (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (c : ℕ → ℝ) {t : ℝ}
    (ht : t ≠ 0) :
    ‖splineAngularFourier (gridStaircase N h c) t‖ ≤ (2 * ∑ i ∈ Finset.range N, |c i|) / |t| := by
  rw [grid_staircase_fourier_sum, Finset.mul_sum, Finset.sum_div]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ spline_box_fourier_decay hh _ _ ht)

private theorem grid_staircase_fourier_sq_le (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (c : ℕ → ℝ) (t : ℝ) :
    let A := ∑ i ∈ Finset.range N, |c i|
    ‖splineAngularFourier (gridStaircase N h c) t‖ ^ 2 * (1 / 4 + t ^ 2) ≤
      2 * ((h * A) ^ 2 + (2 * A) ^ 2) := by
  intro A
  let F := splineAngularFourier (gridStaircase N h c) t
  by_cases ht : |t| ≤ 1
  · have ht' := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs, one_pow] at ht'
    have hF := pow_le_pow_left₀ (norm_nonneg _) (grid_staircase_fourier_width N hh c t) 2
    have hmul :=
      mul_le_mul hF (by linarith only [ht'] : 1 / 4 + t ^ 2 ≤ 2)
        (add_nonneg (by norm_num only) (sq_nonneg t)) (sq_nonneg _)
    have hnonneg : 0 ≤ (2 * A) ^ 2 := sq_nonneg _
    exact
      hmul.trans
        (by
          change (h * A) ^ 2 * 2 ≤ _; linarith only [hnonneg])
  have ht' := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 1) (le_of_not_ge ht) 2
  rw [sq_abs, one_pow] at ht'
  have ht0 := (zero_lt_one.trans (lt_of_not_ge ht))
  have hF : ‖F‖ * |t| ≤ 2 * A :=
    (le_div_iff₀ ht0).mp (grid_staircase_fourier_decay N hh c (abs_pos.mp ht0))
  have hsq := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (abs_nonneg _)) hF 2
  rw [mul_pow, sq_abs] at hsq
  calc
    _ ≤ ‖F‖ ^ 2 * (2 * t ^ 2) := mul_le_mul_of_nonneg_left (by linarith only [ht']) (sq_nonneg _)
    _ = 2 * (‖F‖ ^ 2 * t ^ 2) := by ring
    _ ≤ _ := by linarith only [hsq, sq_nonneg (h * A)]

/-- The normalized autocorrelation satisfies inverse-square Fourier decay.
The bound uses the integral norm at small frequencies and the exponential
antiderivative of each box at large frequencies. -/
theorem grid_correlation_fourier_decay {N : ℕ} {h : ℝ} (hh : 0 < h) {c : ℕ → ℝ}
    (hc : 0 < ∑ i ∈ Finset.range N, c i ^ 2) :
    ∃ K : ℝ,
      0 ≤ K ∧ ∀ t, ‖splineAngularFourier (gridCorrelation N h c) t‖ ≤ K / (1 / 4 + t ^ 2) := by
  let A := ∑ i ∈ Finset.range N, |c i|
  let M := h * ∑ i ∈ Finset.range N, c i ^ 2
  have hm : 0 < M := mul_pos hh hc
  refine
    ⟨2 * ((h * A) ^ 2 + (2 * A) ^ 2) / M,
      div_nonneg (mul_nonneg two_pos.le (add_nonneg (sq_nonneg _) (sq_nonneg _))) hm.le, fun t ↦ ?_⟩
  rw [grid_correlation_fourier hh, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hm.le)]
  apply (le_div_iff₀ (add_pos_of_pos_of_nonneg (by norm_num only) (sq_nonneg t))).2
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (grid_staircase_fourier_sq_le N hh.le c t) hm.le

end PseudoPrime.PrimeTestBounds.MillerRabin
