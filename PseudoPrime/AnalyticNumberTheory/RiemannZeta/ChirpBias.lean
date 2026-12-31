/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpGroup
import all PseudoPrime.Analysis.PackedCycle
import Mathlib.Tactic.Ring

/-! # Recovering cyclic product offsets from input words -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For a bounded vector of 4096 signed integers, shifting by the common
bound B produces natural digits at most 2B. This covers both operands. -/
private theorem shifted_le {B : ℕ} {x : Fin 4096 → ℤ} (h : ∀ i, |x i| ≤ (B : ℤ)) (i : Fin 4096) :
    (x i + B).toNat ≤ 2 * B := by
  rw [Int.toNat_le, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [(abs_le.mp (h i)).2]

/-- Recover the total unshifted mass of a 4096-digit operand by one
remainder and one subtraction. The modulus exceeds the shifted mass. -/
theorem shift_pack_sum {B : ℕ} {x : Fin 4096 → ℤ} (h : ∀ i, |x i| ≤ (B : ℤ))
    (hw : 4096 * (2 * B) < Analysis.meshRadix 1 - 1) :
    (↑(Analysis.shiftPack B x % (Analysis.meshRadix 1 - 1)) : ℤ) = (∑ i, x i) + 4096 * B := by
  have he (i : Fin 4096) : (↑(x i + B).toNat : ℤ) = x i + B :=
    Int.toNat_of_nonneg (neg_le_iff_add_nonneg.mp (abs_le.mp (h i)).1)
  rw [Analysis.shiftPack, Analysis.mesh_pack_sum _ (shifted_le h) hw, Nat.cast_sum]
  simp only [he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]

/-- The shifted kernel word reads back the original signed coefficients,
so the output stage uses the very same rotations as the product stage. -/
theorem shift_pack_read {B : ℕ} {x : Fin 4096 → ℤ} (h : ∀ i, |x i| ≤ (B : ℤ))
    (hw : 4096 * (2 * B) < Analysis.meshRadix 1) (k : Fin 4096) :
    (ChirpWord.mk (Analysis.shiftPack B x) B).read k.val = x k := by
  rw [ChirpWord.read_eq]
  simp only [Analysis.shiftPack]
  rw [Analysis.mesh_pack_read _ (shifted_le h) hw,
    Int.toNat_of_nonneg (neg_le_iff_add_nonneg.mp (abs_le.mp (h k)).1), add_sub_cancel_right]

/-- Recover the product bias from the two shifted operand words. The
constant term occurs in both digit sums and is therefore removed once. -/
def chirpBias (x y : ℕ) : ℤ :=
  2 * 2 ^ 80 * (↑(x % (Analysis.meshRadix 1 - 1)) : ℤ) +
      17 * 2 ^ 80 * (↑(y % (Analysis.meshRadix 1 - 1)) : ℤ) -
    4096 * 34 * 2 ^ 160

/-- The executable product offset equals the full correction obtained
by summing the signed input coefficients individually. -/
theorem chirp_bias_eq {x y : Fin 4096 → ℤ} (hx : ∀ i, |x i| ≤ 17 * 2 ^ 80)
    (hy : ∀ i, |y i| ≤ 2 * 2 ^ 80) :
    chirpBias (Analysis.shiftPack (17 * 2 ^ 80) x) (Analysis.shiftPack (2 * 2 ^ 80) y) =
      Analysis.cycleBias (17 * 2 ^ 80) (2 * 2 ^ 80) x y := by
  have h1 :=
    shift_pack_sum (B := 17 * 2 ^ 80) (x := x)
      (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hx) (by decide)
  have h2 :=
    shift_pack_sum (B := 2 * 2 ^ 80) (x := y)
      (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hy) (by decide)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h1 h2
  rw [chirpBias, h1, h2, Analysis.cycleBias, Nat.cast_ofNat]
  ring

/-- Subtract the diagonal from the product of sums. The two cross terms
are nonnegative, so natural subtraction is exact. -/
private theorem half_cross (a b c d : ℕ) : (a + b) * (c + d) - (a * c + b * d) = a * d + b * c := by
  rw [show (a + b) * (c + d) = a * d + b * c + (a * c + b * d) by ring, Nat.add_sub_cancel]

/-- The low half of the first product is final. Add its high half to the
cross terms and split once more. The quotient includes the carry even
for inputs wider than two digits. -/
private theorem split_fold_eq {B : ℕ} (hB : 0 < B) (a b c d : ℕ) :
    let u := a * c
    let v := b * d
    let w := (a + b) * (c + d) - u - v
    let m := u / B + w
    u % B + m % B * B + (m / B + v) =
      (a + B * b) * (c + B * d) % (B * B) + (a + B * b) * (c + B * d) / (B * B) := by
  have h : (a + B * b) * (c + B * d) = a * c + B * (a * d + b * c + B * (b * d)) := by ring
  dsimp only
  rw [Nat.sub_sub, half_cross, h, Nat.mod_mul, ← Nat.div_div_eq_div_mul]
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hB, ←
    Nat.add_assoc (a * c / B) (a * d + b * c) (B * (b * d))]
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hB, Nat.mul_comm B (_ % B)]

/-- Fold at width 2w using three half-size products. Splitting the low
product before adding the cross terms uses only shifts and masks of
width w. The high quotient is not truncated. -/
def chirpMulFold (w x y : ℕ) : ℕ :=
  let mask := (1 <<< w) - 1
  let a := x &&& mask
  let b := x >>> w
  let c := y &&& mask
  let d := y >>> w
  let u := a * c
  let v := b * d
  let cross := (a + b) * (c + d) - u - v
  let mid := (u >>> w) + cross
  (u &&& mask) + ((mid &&& mask) <<< w) + ((mid >>> w) + v)

/-- At any word width, splitting the inputs first returns the original
low part plus the high part. Apply the three-product identity to the
quotients and remainders of the two input words. -/
private theorem chirp_mul_fold_eq (w x y : ℕ) :
    chirpMulFold w x y = ((x * y) &&& ((1 <<< (w + w)) - 1)) + ((x * y) >>> (w + w)) := by
  have h := split_fold_eq (Nat.two_pow_pos w) (x % 2 ^ w) (x / 2 ^ w) (y % 2 ^ w) (y / 2 ^ w)
  dsimp only at h
  rw [Nat.mod_add_div, Nat.mod_add_div] at h
  simp only [chirpMulFold, Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow,
    Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.pow_add]
  exact h

/-- Evaluate a cyclic product and its bias directly from the two input
words. No proposed output or proposed correction is needed. -/
def chirpMulWord (x y : ℕ) : ChirpWord :=
  ⟨chirpMulFold 409600 x y, chirpBias x y⟩

/-- Executing the multiplication on encoded bounded vectors gives the
specified word, including the exact bias used in every later read. -/
theorem chirp_mul_word_eq {x y : Fin 4096 → ℤ} (hx : ∀ i, |x i| ≤ 17 * 2 ^ 80)
    (hy : ∀ i, |y i| ≤ 2 * 2 ^ 80) :
    chirpMulWord (Analysis.shiftPack (17 * 2 ^ 80) x) (Analysis.shiftPack (2 * 2 ^ 80) y) =
      chirpProduct x y := by
  unfold chirpMulWord chirpProduct
  rw [chirp_mul_fold_eq, Analysis.mesh_cycle_eq, chirp_bias_eq hx hy,
    show 409600 + 409600 = 200 * 4096 from rfl]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
