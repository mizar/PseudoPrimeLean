/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.StaircaseCorrelation
import all PseudoPrime.PrimeTestBounds.MillerRabin.StaircaseCorrelation
import Mathlib.Algebra.Order.Floor.Semifield

/-! # Stability of staircase autocorrelation under averaging -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The unnormalized autocorrelation of the staircase at displacement x.
Unlike the normalized grid test, this is also useful for a zero staircase. -/
@[expose]
public noncomputable def gridRawCorrelation (N : ℕ) (h : ℝ) (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, gridStaircase N h f (-y) * gridStaircase N h f (x - y)

/-- An integer-lag coefficient before multiplication by the grid spacing. -/
private noncomputable def approxLag (N k : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (N - k), f i * f (i + k)

/-- Zero extension to the right. The left endpoint is accounted for
separately in the total variation bound. -/
public noncomputable def gridPadRight (N : ℕ) (g : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < N then g i else 0

/-- Total variation of the staircase with zero values on both sides
of its support, including the jumps at both endpoints. -/
public noncomputable def gridVariation (N : ℕ) (g : ℕ → ℝ) : ℝ :=
  |gridPadRight N g 0| + ∑ i ∈ Finset.range N, |gridPadRight N g (i + 1) - gridPadRight N g i|

private theorem approx_shifted_sum_le {f : ℕ → ℝ} {k n N : ℕ} (hkn : k + n ≤ N)
    (hf : ∀ i, 0 ≤ f i) : (∑ i ∈ Finset.range n, f (i + k)) ≤ ∑ i ∈ Finset.range N, f i := by
  calc
    _ ≤ (∑ i ∈ Finset.range k, f i) + ∑ i ∈ Finset.range n, f (i + k) :=
      le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ hf i)
    _ = ∑ i ∈ Finset.range (k + n), f i := by
      rw [Finset.sum_range_add]
      simp only [Nat.add_comm]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkn) (fun i _ _ ↦ hf i)

private theorem approx_abel (E w : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (E (i + 1) - E i) * w i) =
      E n * w n - E 0 * w 0 + ∑ i ∈ Finset.range n, E (i + 1) * (w i - w (i + 1)) := by
  calc
    _ =
        ∑ i ∈ Finset.range n,
          ((E (i + 1) * w (i + 1) - E i * w i) + E (i + 1) * (w i - w (i + 1))) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun i ↦ E i * w i)]

private theorem approx_abel_abs {E w : ℕ → ℝ} {n : ℕ} {P : ℝ} (hE : ∀ i ≤ n, |E i| ≤ P) :
    |∑ i ∈ Finset.range n, (E (i + 1) - E i) * w i| ≤
      |E n * w n| + |E 0 * w 0| + P * ∑ i ∈ Finset.range n, |w (i + 1) - w i| := by
  rw [approx_abel]
  have hb :
    |∑ i ∈ Finset.range n, E (i + 1) * (w i - w (i + 1))| ≤
      P * ∑ i ∈ Finset.range n, |w (i + 1) - w i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [abs_mul, abs_sub_comm (w i)]
    exact mul_le_mul_of_nonneg_right (hE _ (Finset.mem_range.mp hi)) (abs_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) hb)

private theorem approx_cross_lag {N k : ℕ} {e g : ℕ → ℝ} {P : ℝ} (hk : k ≤ N) (hP : 0 ≤ P)
    (hE : ∀ i ≤ N, |∑ j ∈ Finset.range i, e j| ≤ P) (hzero : ∑ i ∈ Finset.range N, e i = 0) :
    |∑ i ∈ Finset.range (N - k), e i * g (i + k)| ≤ P * gridVariation N g ∧
      |∑ i ∈ Finset.range (N - k), g i * e (i + k)| ≤ P * gridVariation N g := by
  let E (i : ℕ) := ∑ j ∈ Finset.range i, e j
  let G := gridPadRight N g
  let n := N - k
  have hn : n + k = N := Nat.sub_add_cancel hk
  have hstep (i : ℕ) : E (i + 1) - E i = e i := by
    unfold E
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  have hG (i : ℕ) (hi : i < N) : G i = g i := by simp only [G, gridPadRight, ite_eq_left hi]
  have hzG : G N = 0 := by simp only [G, gridPadRight, ite_eq_right (lt_irrefl _)]
  have hzE : E 0 = 0 := Finset.sum_range_zero _
  have hzEN : E N = 0 := hzero
  have hpos (i : ℕ) : 0 ≤ |G (i + 1) - G i| := abs_nonneg _
  constructor
  · have h :=
      approx_abel_abs (n := n) (E := E) (w := fun i ↦ G (i + k))
        (fun i hi ↦ hE i (hi.trans (Nat.sub_le _ _)))
    simp only [hstep, hn, hzG, hzE, mul_zero, zero_mul, abs_zero, add_zero, zero_add] at h
    have hv :=
      approx_shifted_sum_le (f := fun i ↦ |G (i + 1) - G i|) (by rw [Nat.add_comm, hn]) hpos
    simp only [Nat.add_right_comm] at h
    have hf : (∑ i ∈ Finset.range n, e i * G (i + k)) = ∑ i ∈ Finset.range n, e i * g (i + k) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [hG _ (Nat.lt_sub_iff_add_lt.mp (Finset.mem_range.mp hi))]
    rw [← hf]
    exact h.trans (mul_le_mul_of_nonneg_left (hv.trans (le_add_of_nonneg_left (abs_nonneg _))) hP)
  · have h :=
      approx_abel_abs (n := n) (E := fun i ↦ E (i + k)) (w := G)
        (fun i hi ↦ hE _ ((Nat.add_le_add_right hi k).trans_eq hn))
    simp only [Nat.add_right_comm, hstep, hn, hzEN, zero_mul, abs_zero, zero_add] at h
    have hstart := mul_le_mul_of_nonneg_right (hE k hk) (abs_nonneg (G 0))
    have hv :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le N k))
        (fun i _ _ ↦ hpos i)
    have hv' := mul_le_mul_of_nonneg_left hv hP
    have hf : (∑ i ∈ Finset.range n, e (i + k) * G i) = ∑ i ∈ Finset.range n, g i * e (i + k) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [hG _ ((Finset.mem_range.mp hi).trans_le (Nat.sub_le _ _)), mul_comm]
    rw [← hf]
    rw [abs_mul] at h
    unfold gridVariation
    rw [mul_add]
    exact h.trans (add_le_add hstart hv')

private theorem approx_error_lag {N k : ℕ} (hk : k ≤ N) (e : ℕ → ℝ) :
    |∑ i ∈ Finset.range (N - k), e i * e (i + k)| ≤ ∑ i ∈ Finset.range N, e i ^ 2 := by
  have ha :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le N k))
      (fun i _ _ ↦ sq_nonneg (e i))
  have hb :=
    approx_shifted_sum_le (f := fun i ↦ e i ^ 2) (by rw [Nat.add_comm, Nat.sub_add_cancel hk])
      (fun i ↦ sq_nonneg (e i))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (N - k), (e i ^ 2 + e (i + k) ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      nlinarith only [sq_nonneg (|e i| - |e (i + k)|), sq_abs (e i), sq_abs (e (i + k))]
    _ ≤ _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      linarith only [ha, hb]

private theorem approx_lag_sub {N k : ℕ} {f g : ℕ → ℝ} {P : ℝ} (hk : k ≤ N) (hP : 0 ≤ P)
    (hE : ∀ i ≤ N, |∑ j ∈ Finset.range i, (f j - g j)| ≤ P)
    (hzero : ∑ i ∈ Finset.range N, (f i - g i) = 0) :
    |approxLag N k f - approxLag N k g| ≤
      2 * P * gridVariation N g + ∑ i ∈ Finset.range N, (f i - g i) ^ 2 := by
  let e (i : ℕ) := f i - g i
  have hcross := approx_cross_lag (k := k) (e := e) (g := g) hk hP hE hzero
  have hsq := approx_error_lag hk e
  have h :
    approxLag N k f - approxLag N k g =
      ((∑ i ∈ Finset.range (N - k), e i * g (i + k)) +
          (∑ i ∈ Finset.range (N - k), g i * e (i + k))) +
        ∑ i ∈ Finset.range (N - k), e i * e (i + k) := by
    unfold approxLag
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact
      Finset.sum_congr rfl fun _ _ ↦ by
        unfold e; ring
  rw [h]
  exact
    (abs_add_le _ _).trans
      ((add_le_add ((abs_add_le _ _).trans (add_le_add hcross.1 hcross.2)) hsq).trans_eq (by ring))

private theorem grid_raw_lags {N : ℕ} {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) (f : ℕ → ℝ) :
    gridRawCorrelation N h f x =
      h * (∑ k ∈ Finset.range (N + 1), approxLag N k f * splineGridHat (x / h - k)) := by
  unfold gridRawCorrelation
  rw [grid_correlation_overlap hh]
  simp only [show ∀ a b d : ℝ, a * b * h * d = h * (a * b * d) by
        intros; ring,
    ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_range_succ, approxLag, Nat.sub_self, Finset.range_zero, Finset.sum_empty, zero_mul,
    add_zero]
  simp only [grid_lag_row (div_nonneg hx hh.le) f]
  rw [Finset.sum_comm]
  simp only [grid_lag_column, approxLag]

private theorem grid_raw_interpolate {N k : ℕ} {h t : ℝ} (hh : 0 < h) (hk : k < N) (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) (f : ℕ → ℝ) :
    gridRawCorrelation N h f (h * ((k : ℝ) + t)) =
      h * ((1 - t) * approxLag N k f + t * approxLag N (k + 1) f) := by
  have hx := mul_nonneg hh.le (add_nonneg (Nat.cast_nonneg (α := ℝ) k) ht₀)
  rw [grid_raw_lags hh hx, mul_div_cancel_left₀ _ hh.ne']
  congr 1
  exact
    spline_grid_interpolate _ _ (Finset.mem_range.mpr (hk.trans (Nat.lt_succ_self _)))
      (Finset.mem_range.mpr (Nat.succ_lt_succ hk)) ht₀ ht₁

/-- For two staircases on the same grid, a bound P on the cumulative
error and zero total error control both cross terms by the variation
of g. The remaining term is bounded by the square mass of the error.
The result applies at any nonnegative displacement inside the support. -/
public theorem grid_raw_corr_sub_le {N : ℕ} {h x P : ℝ} {f g : ℕ → ℝ} (hh : 0 < h) (hx₀ : 0 ≤ x)
    (hx₁ : x < N * h) (hP : 0 ≤ P) (hE : ∀ i ≤ N, |∑ j ∈ Finset.range i, (f j - g j)| ≤ P)
    (hzero : ∑ i ∈ Finset.range N, (f i - g i) = 0) :
    |gridRawCorrelation N h f x - gridRawCorrelation N h g x| ≤
      h * (2 * P * gridVariation N g + ∑ i ∈ Finset.range N, (f i - g i) ^ 2) := by
  have hz := div_nonneg hx₀ hh.le
  let k := ⌊x / h⌋₊
  let t := x / h - (k : ℝ)
  have hk : k < N := (Nat.floor_lt hz).mpr ((div_lt_iff₀ hh).mpr hx₁)
  have ht₀ : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hz)
  have ht₁ : t ≤ 1 := by
    dsimp only [t, k]
    linarith only [Nat.lt_floor_add_one (x / h)]
  have he : x = h * ((k : ℝ) + t) := by
    dsimp only [t]
    rw [show (k : ℝ) + (x / h - k) = x / h by ring, mul_div_cancel₀ _ hh.ne']
  have h₀ := approx_lag_sub hk.le hP hE hzero
  have h₁ := approx_lag_sub (Nat.succ_le_of_lt hk) hP hE hzero
  rw [he, grid_raw_interpolate hh hk ht₀ ht₁, grid_raw_interpolate hh hk ht₀ ht₁]
  rw [← mul_sub, abs_mul, abs_of_pos hh]
  apply mul_le_mul_of_nonneg_left _ hh.le
  rw [show
      ∀ a b c d : ℝ, (1 - t) * a + t * b - ((1 - t) * c + t * d) = (1 - t) * (a - c) + t * (b - d)
      by
      intros; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht₁), abs_of_nonneg ht₀]
  have hb :=
    add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht₁))
      (mul_le_mul_of_nonneg_left h₁ ht₀)
  exact hb.trans_eq (by ring)

private theorem grid_staircase_floor {N : ℕ} {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) (c : ℕ → ℝ) :
    gridStaircase N h c x = gridPadRight N c ⌊x / h⌋₊ := by
  have hz := div_nonneg hx hh.le
  have he (i : ℕ) : x ∈ Set.Ico ((i : ℝ) * h) ((i : ℝ) * h + h) ↔ i = ⌊x / h⌋₊ := by
    constructor
    · intro hi
      have hlo := (Nat.le_floor_iff hz).mpr ((le_div_iff₀ hh).mpr hi.1)
      have hu : x / h < ((i + 1 : ℕ) : ℝ) := by
        apply (div_lt_iff₀ hh).mpr
        rw [Nat.cast_succ, add_mul, one_mul]
        exact hi.2
      exact hlo.antisymm (Nat.le_of_lt_succ ((Nat.floor_lt hz).mpr hu))
    · rintro rfl
      refine ⟨(le_div_iff₀ hh).mp (Nat.floor_le hz), ?_⟩
      have hu := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (x / h))
      rwa [add_mul, one_mul] at hu
  simp only [gridStaircase, splineBox, Set.indicator_apply, he, Finset.sum_ite_eq',
    Finset.mem_range, gridPadRight]

private theorem grid_staircase_negative {N : ℕ} {h x : ℝ} (hh : 0 ≤ h) (hx : x < 0) (c : ℕ → ℝ) :
    gridStaircase N h c x = 0 := by
  unfold gridStaircase
  apply Finset.sum_eq_zero
  intro i hi
  unfold splineBox
  apply Set.indicator_of_notMem
  intro hx'
  exact (not_le_of_gt hx) ((mul_nonneg (Nat.cast_nonneg i) hh).trans hx'.1)

/-- Repeating each coarse height d times on the grid of width h gives
the same staircase as using the coarse grid of width h*d. The
half-open boundary convention is preserved at both supports. -/
public theorem grid_staircase_refine {M d : ℕ} {h : ℝ} (hd : 0 < d) (hh : 0 < h) (c : ℕ → ℝ)
    (x : ℝ) :
    gridStaircase (M * d) h (fun i ↦ c (i / d)) x = gridStaircase M (h * (d : ℝ)) c x := by
  have hh' : 0 < h * (d : ℝ) := mul_pos hh (by exact_mod_cast hd)
  by_cases hx : 0 ≤ x
  · rw [grid_staircase_floor hh hx, grid_staircase_floor hh' hx, ← div_div, Nat.floor_div_natCast]
    unfold gridPadRight
    exact if_congr (Nat.div_lt_iff_lt_mul hd).symm rfl rfl
  · rw [grid_staircase_negative hh.le (lt_of_not_ge hx),
      grid_staircase_negative hh'.le (lt_of_not_ge hx)]

/-- The correlation is invariant under repeating each height on a
finer grid whose total cell width is unchanged. -/
public theorem grid_raw_corr_refine {M d : ℕ} {h : ℝ} (hd : 0 < d) (hh : 0 < h) (c : ℕ → ℝ)
    (x : ℝ) :
    gridRawCorrelation (M * d) h (fun i ↦ c (i / d)) x =
      gridRawCorrelation M (h * (d : ℝ)) c x := by
  unfold gridRawCorrelation
  simp only [grid_staircase_refine hd hh c]

end PseudoPrime.PrimeTestBounds.MillerRabin
