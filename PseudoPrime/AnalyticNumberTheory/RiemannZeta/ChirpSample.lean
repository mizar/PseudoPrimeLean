/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpWalk

/-! # From transform coefficients to an enclosed phase sum -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A degree-ten exponential approximation suffices for residual phases
of modulus at most 1.571. A geometric tail bound covers complex arguments. -/
private theorem chirp_tail {z : ℂ} (hz : ‖z‖ ≤ 1.571) :
    ‖Complex.exp z - ∑ j ∈ Finset.range 11, z ^ j / j.factorial‖ ≤ 0.0000073 := by
  have he : ‖z‖ / (↑(Nat.succ 11) : ℝ) ≤ 1 / 2 := by
    rw [show (↑(Nat.succ 11) : ℝ) = 12 by norm_num only [Nat.cast_succ, Nat.cast_ofNat]]
    linarith only [hz]
  refine (Complex.exp_bound' he).trans ?_
  rw [show Nat.factorial 11 = 39916800 by decide, Nat.cast_ofNat]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hz 11]

/-- Separate the residual powers and transpose the two finite sums.
The inner sum for each degree can then be evaluated by one transform. -/
private theorem chirp_expand {m : ℕ} (w z : Fin m → ℂ) (t : ℂ) :
    (∑ i, w i * ∑ j ∈ Finset.range 11, (z i * t) ^ j / j.factorial) =
      ∑ j ∈ Finset.range 11, (∑ i, w i * (z i ^ j / j.factorial)) * t ^ j := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow]
  ring

/-- A total weight of 7.428 and residuals bounded by 1.571 give a
uniform truncation error below 0.0000543 for the full Taylor sum. -/
theorem chirp_truncation {m : ℕ} (w z : Fin m → ℂ) (t : ℂ) (hw : ∑ i, ‖w i‖ ≤ 7.428)
    (hz : ∀ i, ‖z i‖ ≤ 1.571) (ht : ‖t‖ ≤ 1) :
    ‖(∑ i, w i * Complex.exp (z i * t)) -
          ∑ j ∈ Finset.range 11, (∑ i, w i * (z i ^ j / j.factorial)) * t ^ j‖ ≤
      0.0000543 := by
  rw [← chirp_expand, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (b := (∑ i, ‖w i‖) * 0.0000073) ?_ ?_)
  · rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_sub, norm_mul]
    refine mul_le_mul_of_nonneg_left (chirp_tail ?_) (norm_nonneg _)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ht).trans (hz i)
  · linarith only [hw]

/-- For n coefficients starting at degree j, each real Horner update
adds at most one rounding unit and one transform error. The real parameter
is bounded by one so earlier errors never grow. -/
private theorem horner_error (v : ℕ → ℂ) (y : ℕ → ℝ) (t : ℝ) (ht : |t| ≤ 1) (j n : ℕ)
    (hend : y (j + n) = 0)
    (hstep : ∀ i, j ≤ i → i < j + n → |y i - ((v i).re + t * y (i + 1))| ≤ 2 / 10 ^ 12) :
    |y j - (∑ i ∈ Finset.range n, v (j + i) * (t : ℂ) ^ i).re| ≤ n * (2 / 10 ^ 12) := by
  induction n generalizing j with
  | zero =>
    rw [Nat.add_zero] at hend
    rw [hend, Finset.sum_range_zero, Complex.zero_re, sub_zero, abs_zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    have he : j + 1 + n = j + n.succ := by rw [Nat.add_assoc, Nat.add_comm 1]
    have hs :=
      ih (j + 1) (he.symm ▸ hend)
        (fun i hi hj ↦ hstep i (Nat.le_trans (Nat.le_succ j) hi) (hj.trans_eq he))
    have h := hstep j le_rfl (Nat.lt_add_of_pos_right (Nat.succ_pos n))
    rw [Finset.sum_range_succ', Nat.add_zero, pow_zero, mul_one]
    have ht' (i : ℕ) :
      v (j + (i + 1)) * (t : ℂ) ^ (i + 1) = (t : ℂ) * (v (j + 1 + i) * (t : ℂ) ^ i) := by
      rw [Nat.add_assoc, Nat.add_comm 1 i, pow_succ]
      ring
    have hmul (z : ℂ) : ((t : ℂ) * z).re = t * z.re := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp only [ht', ← Finset.mul_sum, Complex.add_re, hmul]
    have hu :=
      (show
        |t * (y (j + 1) - (∑ i ∈ Finset.range n, v (j + 1 + i) * (t : ℂ) ^ i).re)| ≤
          n * (2 / 10 ^ 12)
        by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hs)
    rw [Nat.cast_succ]
    exact
      abs_le.mpr
        ⟨by linarith only [(abs_le.mp h).1, (abs_le.mp hu).1], by
          linarith only [(abs_le.mp h).2, (abs_le.mp hu).2]⟩

/-- Eleven packed transform outputs, followed by rounded Horner updates,
enclose the real phase sample to within 0.000055. This budget includes the
complex Taylor tail as well as the transform and real rounding errors. -/
theorem chirp_sample_error {m : ℕ} (w z : Fin m → ℂ) (t : ℝ) (v : ℕ → ℂ) (y : ℕ → ℝ)
    (hw : ∑ i, ‖w i‖ ≤ 7.428) (hz : ∀ i, ‖z i‖ ≤ 1.571) (ht : |t| ≤ 1) (hend : y 11 = 0)
    (hv : ∀ j < 11, ‖v j - ∑ i, w i * (z i ^ j / j.factorial)‖ < 1 / 10 ^ 12)
    (hy : ∀ j < 11, |y j - ((v j).re + t * y (j + 1))| ≤ 1 / 2 ^ 80) :
    |(∑ i, w i * Complex.exp (z i * (t : ℂ))).re - y 0| < 0.000055 := by
  let a : ℕ → ℂ := fun j ↦ ∑ i, w i * (z i ^ j / j.factorial)
  have hs (j : ℕ) (hj : j < 11) : |y j - ((a j).re + t * y (j + 1))| ≤ 2 / 10 ^ 12 := by
    refine (abs_sub_le _ ((v j).re + t * y (j + 1)) _).trans ?_
    rw [add_sub_add_right_eq_sub, ← Complex.sub_re]
    have h := (Complex.abs_re_le_norm (v j - a j)).trans (hv j hj).le
    linarith only [hy j hj, h]
  have hh := horner_error a y t ht 0 11 hend (fun j _ hj ↦ hs j hj)
  simp only [Nat.zero_add, Nat.cast_ofNat, a] at hh
  have hu :=
    (Complex.abs_re_le_norm _).trans
      (chirp_truncation w z t hw hz
        (by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact ht))
  rw [Complex.sub_re] at hu
  rw [abs_sub_comm] at hh
  exact lt_of_le_of_lt ((abs_sub_le _ _ _).trans (add_le_add hu hh)) (by norm_num only)

/-- Insert the exact Fourier character into each weight. Transform errors
in the order supplied by chirp_phase_error therefore control a sample of
the residual exponential sum, with the same 0.000055 absolute budget. -/
theorem chirp_fourier_sample {m : ℕ} (f : Fin m → Fin 4096) (k : Fin 4096) (w z : Fin m → ℂ) (t : ℝ)
    (v : ℕ → ℂ) (y : ℕ → ℝ) (hw : ∑ i, ‖w i‖ ≤ 7.428) (hz : ∀ i, ‖z i‖ ≤ 1.571) (ht : |t| ≤ 1)
    (hend : y 11 = 0)
    (hv :
      ∀ j < 11,
        ‖v j -
              ∑ i,
                w i * (z i ^ j / j.factorial) *
                  Complex.exp (2 * Real.pi * (k.val : ℂ) * (f i).val / 4096 * Complex.I)‖ <
          1 / 10 ^ 12)
    (hy : ∀ j < 11, |y j - ((v j).re + t * y (j + 1))| ≤ 1 / 2 ^ 80) :
    |(∑ i,
              w i * Complex.exp (2 * Real.pi * (k.val : ℂ) * (f i).val / 4096 * Complex.I) *
                Complex.exp (z i * (t : ℂ))).re -
          y 0| <
      0.000055 := by
  let u (i : Fin m) := Complex.exp (2 * Real.pi * (k.val : ℂ) * (f i).val / 4096 * Complex.I)
  have hu (i : Fin m) : ‖u i‖ = 1 := by
    have h := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * k.val * (f i).val / 4096)
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.ofReal_ofNat,
      Complex.ofReal_ofNat] at h
    exact h
  refine chirp_sample_error (fun i ↦ w i * u i) z t v y ?_ hz ht hend ?_ hy
  · simpa only [norm_mul, hu, mul_one] using hw
  · intro j hj
    have h (i : Fin m) :
      w i * u i * (z i ^ j / j.factorial) = w i * (z i ^ j / j.factorial) * u i :=
      mul_right_comm _ _ _
    simp only [h]
    exact hv j hj

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
