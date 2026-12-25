/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBoxBound

/-! # Height and scale of a high sieve rectangle -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- All shifted endpoints and intermediate heights differ from x
by at most one percent on any high interval. -/
theorem high_phase_range {x a b y : ℝ} (hx : 0 < x) (hl : 280 ≤ Real.log x)
    (hi : HighInterval x a b)
    (hy : y ∈ Set.Icc (a - 2 * (0.003 * Real.sqrt x)) (b + 2 * (0.003 * Real.sqrt x))) :
    y ∈ Set.Icc (0.99 * x) (1.01 * x) := by
  have hs := window_sqrt_lower hx (by linarith only [hl])
  have hu : 100 * (Real.log x + 1) ≤ Real.sqrt x := by
    linarith only [hs, hl, mul_le_mul_of_nonneg_right hl (by linarith only [hl] : 0 ≤ Real.log x)]
  have ht := mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg x)
  rw [← sq, Real.sq_sqrt hx.le] at ht
  exact
    ⟨by linarith only [ht, hi.2.1, hi.2.2, hy.1, Real.sqrt_nonneg x], by
      linarith only [ht, hi.1, hi.2.2, hy.2, Real.sqrt_nonneg x]⟩

/-- At the high cutoff even twice the cube of z is at most x.
The spare factor absorbs the downward variation of the phase. -/
theorem high_cutoff_cube {x : ℝ} (hx : 0 < x) (hl : 280 ≤ Real.log x) :
    2 * (highCutoff (Real.log x) : ℝ) ^ 3 ≤ x := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have ht :=
    mul_le_mul he
      (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.floor_le (Real.exp_pos (2 / 7 * Real.log x - 10)).le) 3)
      (pow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le
  rw [← Real.exp_natCast_mul, Nat.cast_ofNat, ← Real.exp_add] at ht
  exact ht.trans ((Real.exp_le_exp.mpr (by linarith only [hl])).trans_eq (Real.exp_log hx))

/-- The dyadic width never exceeds z. Multiplying it by the
common divisor and restoring the power of two recovers z exactly. -/
theorem high_axis_range {z g r : ℕ} (hz : 1 ≤ z) (hg : 0 < g) (hr : 0 < r) (i : ℕ) :
    let U := (z : ℝ) / (g * (r : ℝ)) / 2 ^ i
    0 < U ∧ U ≤ z ∧ (z : ℝ) ≤ ↑(g * r) * U * 2 ^ i := by
  have hp : (1 : ℝ) ≤ ↑g * (r : ℝ) := by
    rw [← Nat.cast_mul]
    exact Nat.one_le_cast.mpr (Nat.mul_pos hg hr)
  have ht := zero_lt_one.trans_le hp
  have hu := div_pos (Nat.cast_pos.mpr hz : (0 : ℝ) < z) ht
  have hd : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
  refine
    ⟨div_pos hu (pow_pos two_pos _),
      (div_le_self hu.le hd).trans (div_le_self (Nat.cast_nonneg _) hp), ?_⟩
  rw [Nat.cast_mul, mul_assoc, div_mul_cancel₀ _ (pow_pos two_pos i).ne', mul_div_cancel₀ _ ht.ne']

/-- The amplitude at every allowed height dominates the cube of
the first axis. This supplies the size condition for (E3). -/
theorem high_axis_cube {x y : ℝ} (hx : 0 < x) (hl : 280 ≤ Real.log x)
    (hy : y ∈ Set.Icc (0.99 * x) (1.01 * x)) {g r : ℕ} (hg : 0 < g) (hr : 0 < r) (i : ℕ) :
    let z := highCutoff (Real.log x)
    ((z : ℝ) / (g * (r : ℝ)) / 2 ^ i) ^ 3 ≤ y / ↑(g * r ^ 2) := by
  let z := highCutoff (Real.log x)
  have hp : 0 < ↑g * (r : ℝ) := mul_pos (Nat.cast_pos.mpr hg) (Nat.cast_pos.mpr hr)
  have hz : (z : ℝ) ^ 3 ≤ y := by linarith only [high_cutoff_cube hx hl, hy.1, hx]
  have ht : (0 : ℝ) < ↑(g * r ^ 2) := Nat.cast_pos.mpr (Nat.mul_pos hg (pow_pos hr _))
  have hv : (↑(g * r ^ 2) : ℝ) ≤ (↑g * (r : ℝ)) ^ 3 := by
    rw [Nat.cast_mul, Nat.cast_pow, mul_pow]
    exact
      mul_le_mul (le_self_pow₀ (Nat.one_le_cast.mpr hg) (by decide))
        (pow_le_pow_right₀ (Nat.one_le_cast.mpr hr) (by decide)) (sq_nonneg _)
        (pow_nonneg (Nat.cast_nonneg _) _)
  have hn := div_nonneg (Nat.cast_nonneg z) hp.le
  apply
    (pow_le_pow_left₀ (div_nonneg hn (pow_pos two_pos i).le)
        (div_le_self hn (one_le_pow₀ one_le_two)) 3).trans
  rw [div_pow]
  exact div_le_div₀ (by linarith only [hy.1, hx]) hz ht hv

/-- Uniformly over the height interval, the gcd sum is bounded by
the central weights with a fixed upper index z, even when V is smaller. -/
theorem high_central_sum {z g r : ℕ} {x y : ℝ} (hz : 1 ≤ z) (hx : 0 < x) (hg : 0 < g) (hr : 0 < r)
    (hy : y ∈ Set.Icc (0.99 * x) (1.01 * x)) (i k : ℕ) :
    let Z := (z : ℝ) / (g * (r : ℝ))
    (∑ l ∈ Finset.Ioc 0 ⌊Z / 2 ^ k⌋₊,
        gcdBlockCost z (g * r) i k l (Z / 2 ^ i) (Z / 2 ^ k) (y / ↑(g * r ^ 2))) ≤
      ∑ l ∈ Finset.Icc 1 z, centralGcdCost z x g r l i k := by
  let Z := (z : ℝ) / (g * (r : ℝ))
  have hp : 0 < Z :=
    div_pos (Nat.cast_pos.mpr hz) (mul_pos (Nat.cast_pos.mpr hg) (Nat.cast_pos.mpr hr))
  have ht : 0 < ↑g * (r : ℝ) ^ 2 :=
    mul_pos (Nat.cast_pos.mpr hg) (sq_pos_of_pos (Nat.cast_pos.mpr hr))
  have hv : Finset.Ioc 0 ⌊Z / 2 ^ k⌋₊ ⊆ Finset.Icc 1 z := by
    intro l h
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp h
    exact Finset.mem_Icc.mpr ⟨hl, hu.trans (Nat.floor_le_of_le (high_axis_range hz hg hr k).2.1)⟩
  have he :=
    Finset.sum_le_sum_of_subset_of_nonneg hv (f := fun l ↦ centralGcdCost z x g r l i k)
      (fun l h _ ↦ central_gcd_nonneg hz hx hg hr (Finset.mem_Icc.mp h).1 i k)
  refine (Finset.sum_le_sum fun l h ↦ ?_).trans he
  rw [Nat.cast_mul, Nat.cast_pow]
  apply gcd_block_central hz (Finset.mem_Ioc.mp h).1 hp (div_pos hx ht)
  rw [Set.mem_Icc, ← mul_div_assoc, ← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right hy.1 ht.le, div_le_div_of_nonneg_right hy.2 ht.le⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
