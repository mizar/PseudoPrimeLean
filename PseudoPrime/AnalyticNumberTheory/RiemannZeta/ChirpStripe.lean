/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpPowers

/-! # Alternating fields of fixed-point Taylor products -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Place n integers in radix 2^200, with coefficient zero at the low end.
This signed sum is linear and does not require positivity of each coefficient. -/
def powerPack : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => f 0 + 2 ^ 200 * powerPack n (fun j ↦ f (j + 1))

/-- Select the low hundred bits in alternate fields. The flag specifies
whether the first field is active, then toggles after each field. -/
def powerMask : ℕ → Bool → ℕ
  | 0, _ => 0
  | n + 1, b => (if b then 2 ^ 100 - 1 else 0) + 2 ^ 200 * powerMask n (!b)

/-- Masking a word with a known low field distributes over its radix split.
Only the low mask must fit within the field. -/
private theorem mask_split (x m t : ℕ) (hm : m < 2 ^ 200) :
    (x &&& (m + 2 ^ 200 * t)) = ((x % 2 ^ 200) &&& m) + 2 ^ 200 * (x / 2 ^ 200 &&& t) := by
  conv =>
    lhs; rw [← Nat.mod_add_div (x &&& (m + 2 ^ 200 * t)) (2 ^ 200)]
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm,
    Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 200), Nat.div_eq_of_lt hm, zero_add]

/-- Shifting the entire word discards eighty low bits. The low hundred
remaining bits depend only on the current digit, which fits in 180 bits. -/
private theorem mask_low (a y : ℕ) (ha : a < 2 ^ 180) :
    (((a + 2 ^ 200 * y) / 2 ^ 80 % 2 ^ 200) &&& (2 ^ 100 - 1)) = a / 2 ^ 80 := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 100 ≤ 200)),
    show 2 ^ 200 * y = 2 ^ 80 * (2 ^ 120 * y) by rw [← mul_assoc, ← pow_add],
    Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 80)]
  rw [show 2 ^ 120 * y = 2 ^ 100 * (2 ^ 20 * y) by rw [← mul_assoc, ← pow_add],
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 80)).mpr ha

/-- Dividing the shifted word by the radix keeps the shifted suffix.
The discarded initial digit is smaller than the radix. -/
private theorem mask_high (a y : ℕ) (ha : a < 2 ^ 180) :
    (a + 2 ^ 200 * y) / 2 ^ 80 / 2 ^ 200 = y / 2 ^ 80 := by
  have hm : a < 2 ^ 200 := ha.trans (by decide)
  rw [Nat.div_div_eq_div_mul, mul_comm (2 ^ 80), ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 200), Nat.div_eq_of_lt hm, zero_add]

/-- A nonnegative digit sequence gives a nonnegative word at every length.
In particular conversion to a natural number does not lose information. -/
private theorem pack_nonneg {n : ℕ} {f : ℕ → ℤ} (hf : ∀ j < n, 0 ≤ f j) : 0 ≤ powerPack n f := by
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    rw [powerPack]
    exact
      add_nonneg (hf 0 (Nat.succ_pos n))
        (mul_nonneg (by decide) (ih (fun j hj ↦ hf (j + 1) (Nat.succ_lt_succ hj))))

/-- After a single right shift, masking a packed nonnegative product
retains the shifted first field if selected and alternates on the suffix. -/
private theorem stripe_step (a y : ℕ) (ha : a < 2 ^ 180) (n : ℕ) (b : Bool) :
    ((a + 2 ^ 200 * y) / 2 ^ 80 &&& powerMask (n + 1) b) =
      (if b then a / 2 ^ 80 else 0) + 2 ^ 200 * (y / 2 ^ 80 &&& powerMask n (!b)) := by
  rw [powerMask, mask_split _ _ _ (by cases b <;> decide), mask_high a y ha]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.and_zero]
  · exact congrArg (fun v ↦ v + 2 ^ 200 * (y / 2 ^ 80 &&& powerMask n false)) (mask_low a y ha)

/-- For digits in [0,2^180), a shift and one mask recover every other
rounded component independently, even when the other digits are nonzero. -/
theorem power_stripe {n : ℕ} {f : ℕ → ℤ} (hf : ∀ j < n, 0 ≤ f j ∧ f j < 2 ^ 180) (b : Bool) :
    (↑((powerPack n f).toNat >>> 80 &&& powerMask n b) : ℤ) =
      powerPack n (fun j ↦ if (j % 2 == 0) = b then f j / 2 ^ 80 else 0) := by
  induction n generalizing f b with
  | zero => rw [powerMask, Nat.and_zero, Nat.cast_zero, powerPack]
  | succ n ih =>
    have ht (j : ℕ) (hj : j < n) := hf (j + 1) (Nat.succ_lt_succ hj)
    have hh := hf 0 (Nat.succ_pos n)
    have hl : (f 0).toNat < 2 ^ 180 := by
      have hx : ((f 0).toNat : ℤ) < 2 ^ 180 := by
        rw [Int.toNat_of_nonneg hh.1]; exact hh.2
      exact_mod_cast hx
    have he (j : ℕ) : ((j + 1) % 2 == 0) = !(j % 2 == 0) := by
      rw [Nat.add_mod]
      rcases Nat.mod_two_eq_zero_or_one j with h | h <;> rw [h] <;> decide
    have hn := pack_nonneg (f := fun j ↦ f (j + 1)) (n := n) (fun j h ↦ (ht j h).1)
    have hi := ih ht (!b)
    rw [Nat.shiftRight_eq_div_pow] at hi
    rw [powerPack, Int.toNat_add hh.1 (mul_nonneg (by decide) hn), Int.toNat_mul (by decide) hn,
      Nat.shiftRight_eq_div_pow, show (2 ^ 200 : ℤ).toNat = 2 ^ 200 by decide, stripe_step _ _ hl,
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hi, powerPack]
    have hnot (a : Bool) : ((!a) = b) ↔ (a = !b) := by cases a <;> cases b <;> decide
    simp only [he, hnot, Nat.zero_mod, beq_self_eq_true, Bool.true_eq, apply_ite (Nat.cast : ℕ → ℤ),
      Int.natCast_ediv, Nat.cast_zero, Nat.cast_pow, Nat.cast_ofNat, Int.toNat_of_nonneg hh.1]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
