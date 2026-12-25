/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalTripleCap

/-! # Certified inverse powers through 64 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The lower endpoint for n^(-k/6) in units of 10^(-8) uses
inverse sixth root hints for n from one to 64. The upper endpoint
is sixteen units higher. Separate sixth power checks certify both
outputs for each exponent, independently of how the hints were found. -/
@[expose]
def sixthLower (k n : ℕ) : ℕ :=
  let hints : List ℕ :=
    [100000000, 89089871, 83268317, 79370052, 76472449, 74183637, 72302002, 70710678, 69336127,
      68129206, 67055522, 66090107, 65214290, 64413761, 63677321, 62996052, 62362738, 61771467,
      61217332, 60696223, 60204661, 59739679, 59298725, 58879592, 58480354, 58099327, 57735026,
      57386137, 57051491, 56730044, 56420862, 56123102, 55836005, 55558884, 55291112, 55032120,
      54781389, 54538442, 54302842, 54074187, 53852105, 53636255, 53426319, 53222003, 53023034,
      52829158, 52640138, 52455753, 52275795, 52100073, 51928403, 51760616, 51596552, 51436061,
      51279000, 51125236, 50974642, 50827100, 50682496, 50540723, 50401681, 50265273, 50131408,
      50000000]
  (hints[n - 1]?.getD 0) ^ k / 100000000 ^ (k - 1)

/-- For each index through 64 check both endpoints by exact
sixth powers, including the upper bound one for the lower endpoint. -/
@[expose]
def SixthCheck (k : ℕ) : Prop :=
  ∀ j : Fin 64,
    let n := j.val + 1
    let L := sixthLower k n
    L ≤ 100000000 ∧ L ^ 6 * n ^ k ≤ 100000000 ^ 6 ∧ 100000000 ^ 6 ≤ (L + 16) ^ 6 * n ^ k

/-- The sixth power of the target cancels the positive integer
power n^k. This is the real identity behind the integer checks. -/
private theorem sixth_target {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ((n : ℝ) ^ (-((k : ℝ) / 6))) ^ 6 * (n : ℝ) ^ k = 1 := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Real.rpow_mul_natCast hp.le, Nat.cast_ofNat, show -((k : ℝ) / 6) * 6 = -(k : ℝ) by ring,
    Real.rpow_neg hp.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_pos hp k).ne']

/-- Transfer each pair of sixth-power comparisons from the integer
table to real interval endpoints by monotonicity on nonnegative inputs. -/
theorem sixth_interval {k n : ℕ} (h : SixthCheck k) (hn : n ∈ Finset.Icc 1 64) :
    (n : ℝ) ^ (-((k : ℝ) / 6)) ∈
      Set.Icc ((sixthLower k n : ℝ) / 100000000) (((sixthLower k n : ℝ) + 16) / 100000000) := by
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
  have ht : n - 1 < 64 := Nat.sub_lt_right_of_lt_add hl (Nat.lt_succ_of_le hu)
  have he := h ⟨n - 1, ht⟩
  dsimp only at he
  rw [Nat.sub_add_cancel hl] at he
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hl
  have hs := pow_pos hp k
  have hd : (0 : ℝ) < 100000000 := by norm_num only
  have hv := (Real.rpow_pos_of_pos hp (-((k : ℝ) / 6))).le
  constructor
  · apply
      (pow_le_pow_iff_left₀ (div_nonneg (Nat.cast_nonneg _) hd.le) hv (by decide : (6 : ℕ) ≠ 0)).mp
    apply (mul_le_mul_iff_left₀ hs).mp
    rw [sixth_target hl k, div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hd _), one_mul]
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr he.2.1
  · apply
      (pow_le_pow_iff_left₀ hv
          (div_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num only)) hd.le)
          (by decide : (6 : ℕ) ≠ 0)).mp
    apply (mul_le_mul_iff_left₀ hs).mp
    rw [sixth_target hl k, div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hd _), one_mul]
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).mpr he.2.2

/-- At the endpoint 64=2^6, the inverse powers are rational.
This removes the remaining real powers from the integral estimates. -/
theorem sixth_at_cutoff (k : ℕ) : (64 : ℝ) ^ (-((k : ℝ) / 6)) = 1 / (2 : ℝ) ^ k := by
  rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num only, ← Real.rpow_natCast_mul zero_le_two,
    Nat.cast_ofNat, show (6 : ℝ) * -((k : ℝ) / 6) = -(k : ℝ) by ring, Real.rpow_neg zero_le_two,
    Real.rpow_natCast, one_div]

/-- The integer sum of all upper endpoints, in units of 10^(-8).
This aggregates the 64 checks before conversion to real arithmetic. -/
@[expose]
def sixthSum (k : ℕ) : ℕ :=
  ∑ n ∈ Finset.Icc 1 64, (sixthLower k n + 16)

/-- A verified table and an exact integer sum bound the entire
zeta cap at k/6, including the integral remainder. -/
theorem sixth_zeta_bound {k : ℕ} (h : SixthCheck k) :
    sieveZetaCap 64 ((k : ℝ) / 6) ≤
      (sixthSum k : ℝ) / 100000000 + 64 * (1 / (2 : ℝ) ^ k) / ((k : ℝ) / 6 - 1) := by
  rw [sieveZetaCap, Nat.cast_ofNat, sub_eq_add_neg 1,
    Real.rpow_add (by norm_num only : (0 : ℝ) < 64), Real.rpow_one, sixth_at_cutoff]
  apply add_le_add_left
  apply (Finset.sum_le_sum fun _ hn ↦ (sixth_interval h hn).2).trans
  rw [← Finset.sum_div, sixthSum, Nat.cast_sum]
  simp only [Nat.cast_add, Nat.cast_ofNat, le_refl]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
