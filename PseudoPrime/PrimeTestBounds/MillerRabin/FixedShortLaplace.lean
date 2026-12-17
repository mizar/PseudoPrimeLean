/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGridMass
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Laplace transforms of signed grid correlations at step 1 / 100 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Integrate an affine function against a decaying exponential. The
boundary term and the derivative term are written separately so that the
boundary terms telescope over adjacent cells. -/
private theorem stair_exp_affine {r : ℝ} (hr : r ≠ 0) (a b v s : ℝ) :
    (∫ x in a..b, Real.exp (-r * x) * (v + s * (x - a))) =
      Real.exp (-r * a) * v / r - Real.exp (-r * b) * (v + s * (b - a)) / r +
        s * (Real.exp (-r * a) - Real.exp (-r * b)) / r ^ 2 := by
  have hd (x : ℝ) :
    HasDerivAt (fun y ↦ -(Real.exp (-r * y) * (v + s * (y - a) + s / r)) / r)
      (Real.exp (-r * x) * (v + s * (x - a))) x := by
    have he := ((hasDerivAt_id x).const_mul (-r)).exp
    have hf := (((hasDerivAt_id x).sub_const a).const_mul s).const_add v
    convert ((he.mul (hf.add_const (s / r))).neg.div_const r) using 1
    · rfl
    · simp only [id_eq, mul_one]
      rw [eq_div_iff hr]
      simp only [div_eq_mul_inv]
      linear_combination -(Real.exp (-r * x) * s) * mul_inv_cancel₀ hr
  have hc : Continuous (fun x : ℝ ↦ Real.exp (-r * x) * (v + s * (x - a))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) (hc.intervalIntegrable a b)]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

variable {N : ℕ} {c : ℕ → ℝ}

/-- Each change in normalized lag gives the negative slope divided by 100.
The gamma calculation allows either sign at every knot. -/
noncomputable def gridDrop (N : ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  gridLag N c k - gridLag N c (k + 1)

/-- Compact support makes the correlation part integrable even for signed inputs.
The remaining pure exponential is integrable for every positive rate. -/
theorem grid_laplace_integrable {r : ℝ} (hr : 0 < r) (N : ℕ) (c : ℕ → ℝ) :
    MeasureTheory.IntegrableOn (fun x ↦ Real.exp (-r * x) * (1 - gridCorrelation N (1 / 100) c x))
      (Set.Ioi 0) := by
  have he : Continuous (fun x : ℝ ↦ Real.exp (-r * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hi :
    MeasureTheory.Integrable (fun x ↦ Real.exp (-r * x) * gridCorrelation N (1 / 100) c x) :=
    (he.mul (grid_correlation_continuous N (1 / 100) c)).integrable_of_hasCompactSupport
      ((grid_correlation_compact (N := N) (by norm_num only : (0 : ℝ) < 1 / 100) c).mul_left)
  simp only [mul_sub, mul_one]
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).sub hi.integrableOn

private theorem exp_grid_node (r : ℝ) (k : ℕ) :
    Real.exp (-r * ((k : ℝ) / 100)) = (Real.exp (-r / 100)) ^ k := by
  rw [← Real.exp_natCast_mul]
  congr 1
  ring

private theorem grid_laplace_cell (c : ℕ → ℝ) {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : k < N) :
    let q := Real.exp (-r / 100)
    let V (i : ℕ) := (1 - gridLag N c i) * q ^ i / r
    (∫ x in (k : ℝ) / 100..((k + 1 : ℕ) : ℝ) / 100,
        Real.exp (-r * x) * (1 - gridCorrelation N (1 / 100) c x)) =
      V k - V (k + 1) + 100 * (1 - q) / r ^ 2 * (gridDrop N c k * q ^ k) := by
  intro q V
  let a := (k : ℝ) / 100
  let b := ((k + 1 : ℕ) : ℝ) / 100
  let v := 1 - gridLag N c k
  let s := 100 * gridDrop N c k
  have hab : a ≤ b :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) (by norm_num only)
  have hwidth : b - a = 1 / 100 := by
    dsimp only [a, b]; rw [Nat.cast_succ]; ring
  have hV : v + s * (b - a) = 1 - gridLag N c (k + 1) := by
    rw [hwidth]
    simp only [v, s, gridDrop]
    ring
  have he :
    (∫ x in a..b, Real.exp (-r * x) * (1 - gridCorrelation N (1 / 100) c x)) =
      ∫ x in a..b, Real.exp (-r * x) * (v + s * (x - a)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx₀ : 0 ≤ x := le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num only)) hx.1
    have h :=
      cellSpline_line (by norm_num only : (0 : ℝ) < 1 / 100) hk
        (show (1 / 100 : ℝ) * k ≤ a by
          dsimp only [a]; exact le_of_eq (by ring))
        (show b ≤ (1 / 100 : ℝ) * (k + 1) by
          dsimp only [b]; rw [Nat.cast_succ]; exact le_of_eq (by ring))
        (gridLag N c) hx
    rw [cellSpline_lags (by norm_num only) hx₀] at h
    change Real.exp (-r * x) * (1 - gridCorrelation N (1 / 100) c x) = _
    rw [h]
    simp only [s, v, a, gridDrop]
    ring
  rw [he, stair_exp_affine hr.ne', hV]
  simp only [V, a, b, exp_grid_node]
  change
    _ =
      (1 - gridLag N c k) * q ^ k / r - (1 - gridLag N c (k + 1)) * q ^ (k + 1) / r +
        100 * (1 - q) / r ^ 2 * (gridDrop N c k * q ^ k)
  simp only [q, v, s, pow_succ]
  ring

/-- The Laplace integral of one minus the test is a polynomial
in `exp (-r/100)`, times the explicit cell-width factor. The boundary
terms telescope, and the last one cancels the pure exponential tail. -/
theorem grid_laplace (hc : 0 < ∑ i ∈ Finset.range N, c i ^ 2) {r : ℝ} (hr : 0 < r) :
    let q := Real.exp (-r / 100)
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-r * x) * (1 - gridCorrelation N (1 / 100) c x)) =
      100 * (1 - q) / r ^ 2 * ∑ k ∈ Finset.range N, gridDrop N c k * q ^ k := by
  intro q
  let F (x : ℝ) := Real.exp (-r * x) * (1 - gridCorrelation N (1 / 100) c x)
  let a (k : ℕ) := (k : ℝ) / 100
  let V (k : ℕ) := (1 - gridLag N c k) * q ^ k / r
  have hcont : Continuous F :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.sub (grid_correlation_continuous N (1 / 100) c))
  have hsum :=
    intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := N) (μ := MeasureTheory.volume)
      (fun k _ ↦ hcont.intervalIntegrable (a k) (a (k + 1)))
  have htail : (∫ x in Set.Ioi (a N), F x) = q ^ N / r := by
    have he : (∫ x in Set.Ioi (a N), F x) = ∫ x in Set.Ioi (a N), Real.exp (-r * x) := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have h : (N : ℝ) * (1 / 100) ≤ |x| := by
        rw [←
          show a N = N * (1 / 100 : ℝ) by
            dsimp only [a]; ring]
        exact (Set.mem_Ioi.mp hx).le.trans (le_abs_self _)
      simp only [F, grid_correlation_zero (by norm_num only) c h, sub_zero, mul_one]
    rw [he, integral_exp_mul_Ioi (neg_lt_zero.mpr hr)]
    simp only [a, exp_grid_node, neg_div_neg_eq, q]
  have h0 : a 0 = 0 := by norm_num only [a]
  have hboundary : 0 ≤ a N := div_nonneg (Nat.cast_nonneg _) (by norm_num only)
  rw [h0, intervalIntegral.integral_of_le hboundary] at hsum
  have hparts := intervalIntegral.integral_Ioi_sub_Ioi (grid_laplace_integrable hr N c) hboundary
  change
    (∫ x in Set.Ioi (0 : ℝ), F x) - (∫ x in Set.Ioi (a N), F x) = (∫ x in 0..a N, F x) at hparts
  rw [intervalIntegral.integral_of_le hboundary] at hparts
  rw [← hsum, htail] at hparts
  have hcell :
    ∀ k ∈ Finset.range N,
      (∫ x in a k..a (k + 1), F x) =
        V k - V (k + 1) + 100 * (1 - q) / r ^ 2 * (gridDrop N c k * q ^ k) :=
    fun k hk ↦ grid_laplace_cell c hr (Finset.mem_range.mp hk)
  rw [Finset.sum_congr rfl hcell, Finset.sum_add_distrib, Finset.sum_range_sub', ←
    Finset.mul_sum] at hparts
  have hz : gridLag N c 0 = 1 := by
    simp only [gridLag, Nat.sub_zero, Nat.add_zero, ← sq, div_self hc.ne']
  have hend : gridLag N c N = 0 := by
    simp only [gridLag, Nat.sub_self, Finset.range_zero, Finset.sum_empty, zero_div]
  simp only [V, hz, hend, sub_self, zero_mul, zero_div, sub_zero, one_mul] at hparts
  exact (sub_eq_iff_eq_add.mp hparts).trans (by ring)

end PseudoPrime.PrimeTestBounds.MillerRabin
