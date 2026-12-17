/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGammaPeak
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGammaLower
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGammaUpper

/-! # Signed gamma comparison with the checked 2100-column table -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The certified integer columns divided by the common scale enclose
the first 1200 rates at each of the 2100 lags. -/
theorem fixedShort_gamma_table :
    GammaGridBounds 1200 2100 (fun k ↦ (gammaLower k : ℝ) / gammaScale)
      (fun k ↦ (gammaUpper k : ℝ) / gammaScale) := by
  intro k hk
  dsimp only
  rw [gamma_lower_eq hk, gamma_upper_eq hk]
  exact gamma_columns_valid 1200 2100 k hk

/-- The signed integer numerator of the finite contribution uses the
upper column at positive drops and the lower column elsewhere. -/
def gammaDot (N : ℕ) (d : ℕ → ℤ) : ℤ :=
  ∑ k ∈ Finset.range N, d k * (if 0 < d k then (gammaUpper k : ℤ) else (gammaLower k : ℤ))

/-- Evaluate the retained absolute drops from left to right with a
rational upper bound for the ratio. The supplied peak D bounds the rest. -/
def gammaPeakRat (D : ℕ) : ℕ → (ℕ → ℤ) → ℚ
  | 0, _ => D
  | m + 1, d => |(d 0 : ℚ)| + (3756306085 / 10 ^ 20) * gammaPeakRat D m (fun i ↦ d (i + 1))

/-- The rational gamma budget before division by the positive normalizing
weight W. Use zero, one or six retained drops according to the comparison. -/
def gammaBudget (N m W D : ℕ) (d : ℕ → ℤ) : ℚ :=
  -5.37218340 * W + (gammaDot N d : ℚ) / gammaScale + 200 * gammaPeakRat D m d / 4797

private theorem gamma_peak_cast (D m : ℕ) (d : ℕ → ℤ) {w : ℝ} (hw : 0 < w) :
    gammaPeak (D / w) m (fun k ↦ d k / w) = (gammaPeakRat D m d : ℝ) / w := by
  induction m generalizing d with
  | zero => simp only [gammaPeak, gammaPeakRat, Rat.cast_natCast]
  | succ m
    ih =>
    simp only [gammaPeak, gammaPeakRat, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_abs, Rat.cast_intCast, abs_div, abs_of_pos hw]
    rw [ih (fun i ↦ d (i + 1))]
    ring

private theorem gamma_dot_cast (N : ℕ) (d : ℕ → ℤ) {w : ℝ} (hw : 0 < w) :
    (∑ k ∈ Finset.range N,
        (d k / w) *
          (if 0 < (d k : ℝ) / w then (gammaUpper k : ℝ) / gammaScale
          else (gammaLower k : ℝ) / gammaScale)) =
      (gammaDot N d : ℝ) / gammaScale / w := by
  rw [gammaDot, Int.cast_sum, Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  simp only [lt_div_iff₀ hw, zero_mul, Int.cast_pos, Int.cast_mul, apply_ite Int.cast,
    Int.cast_natCast]
  split <;> ring

/-- Given integer drops normalized by W, the rational budget bounds W
times the actual gamma correction. The proof uses the shared table and
separates the first m drops in the remainder. -/
theorem grid_gamma_budget {N m W D : ℕ} {c : ℕ → ℝ} {d : ℕ → ℤ} (hn : N ≤ 2100) (hm : m ≤ N)
    (hw : 0 < W) (hc : 0 < ∑ i ∈ Finset.range N, c i ^ 2) (he : ∀ k, gridDrop N c k = (d k : ℝ) / W)
    (hd : ∀ k < N, d k ≤ (D : ℤ)) :
    W * compactEvenGamma (gridCorrelation N (1 / 100) c) ≤ (gammaBudget N m W D d : ℝ) := by
  have hw' : (0 : ℝ) < W := Nat.cast_pos.mpr hw
  have hD := div_nonneg (Nat.cast_nonneg (α := ℝ) D) hw'.le
  have h : ∀ k < N, gridDrop N c k ≤ D / (W : ℝ) := by
    intro k hk
    rw [he]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hd k hk) hw'.le
  have hu :=
    fixedShort_gamma_table.upper hn hc (by decide) (gamma_peak_nonneg hD m _)
      (grid_drop_peak hm hD h)
  rw [funext he, gamma_peak_cast D m d hw', gamma_dot_cast N d hw'] at hu
  rw [mul_comm, ← le_div_iff₀ hw']
  refine hu.trans_eq ?_
  simp only [gammaBudget, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_natCast, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_ofScientific, Nat.cast_ofNat]
  rw [add_div, add_div, mul_div_cancel_right₀ _ hw'.ne']
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
