/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpStripe

/-! # Two signed products for eleven complex coefficients -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A linear combination of two packed vectors can be formed before
unpacking, with no sign or magnitude restriction on the coefficients. -/
theorem power_pack_linear (n : ℕ) (a b : ℤ) (f g : ℕ → ℤ) :
    a * powerPack n f + b * powerPack n g = powerPack n (fun j ↦ a * f j + b * g j) := by
  induction n generalizing f g with
  | zero => simp only [powerPack, mul_zero, add_zero]
  | succ n
    ih =>
    rw [powerPack, powerPack, powerPack, ← ih (fun j ↦ f (j + 1)) (fun j ↦ g (j + 1))]
    ring

/-- The packed sum only uses its first n digits, including when they are signed. -/
theorem power_pack_congr {n : ℕ} {f g : ℕ → ℤ} (h : ∀ j < n, f j = g j) :
    powerPack n f = powerPack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [powerPack, powerPack, h 0 (Nat.succ_pos n)]
    exact congrArg (fun v ↦ g 0 + 2 ^ 200 * v) (ih fun j hj ↦ h (j + 1) (Nat.succ_lt_succ hj))

/-- Add a half unit for rounding and a positive offset of 32 units
at scale 2^80 to each of the eleven unrounded products. -/
def powerOffset : ℤ :=
  powerPack 11 (fun _ ↦ 2 ^ 79 + 2 ^ 85 * 2 ^ 80)

/-- An amplitude of at most nine and a power of at most three give a
nonnegative shifted product fitting the 180-bit input of the mask. -/
private theorem product_range {x c : ℤ} (hx : |x| ≤ 9 * 2 ^ 80) (hc : |c| ≤ 3 * 2 ^ 80) :
    0 ≤ 2 ^ 79 + 2 ^ 85 * 2 ^ 80 + x * c ∧ 2 ^ 79 + 2 ^ 85 * 2 ^ 80 + x * c < 2 ^ 180 := by
  have h := mul_le_mul hx hc (abs_nonneg _) (by decide : (0 : ℤ) ≤ 9 * 2 ^ 80)
  rw [← abs_mul, abs_le] at h
  constructor
  · linarith only [h.1]
  · linarith only [h.2]

/-- The fixed offset commutes with rounding, including negative products
that are exactly half way between two integer values. -/
private theorem product_round (v : ℤ) :
    (2 ^ 79 + 2 ^ 85 * 2 ^ 80 + v) / 2 ^ 80 = Analysis.chirpRound v (2 ^ 79) + 2 ^ 85 := by
  rw [show (2 : ℤ) ^ 79 + 2 ^ 85 * 2 ^ 80 + v = v + 2 ^ 79 + 2 ^ 85 * 2 ^ 80 by ring,
    Int.add_mul_ediv_right _ _ (by decide : (2 : ℤ) ^ 80 ≠ 0)]
  rfl

/-- A single mask extracts the real or imaginary parity of a product.
The input v is already the product of a scalar and a packed power vector. -/
def powerRead (v : ℤ) (b : Bool) : ℕ :=
  (powerOffset + v).toNat >>> 80 &&& powerMask 11 b

/-- The extracted digits are independently rounded, shifted products.
The other parity contributes zero. -/
theorem power_read_eq {x : ℤ} {c : ℕ → ℤ} (hx : |x| ≤ 9 * 2 ^ 80)
    (hc : ∀ j < 11, |c j| ≤ 3 * 2 ^ 80) (b : Bool) :
    (powerRead (x * powerPack 11 c) b : ℤ) =
      powerPack 11
        (fun j ↦
          if (j % 2 == 0) = b then Analysis.chirpRound (x * c j) (2 ^ 79) + 2 ^ 85 else 0) := by
  have he := power_pack_linear 11 1 x (fun _ ↦ 2 ^ 79 + 2 ^ 85 * 2 ^ 80) c
  simp only [one_mul] at he
  rw [powerRead, powerOffset, he, power_stripe (fun j hj ↦ product_range hx (hc j hj))]
  simp only [product_round]

/-- Put the scalar power on the real axis in even degrees and the
imaginary axis in odd degrees. Its sign already accounts for i squared. -/
def powerAxis (j : ℕ) (a : ℤ) : ℤ × ℤ :=
  if j % 2 == 0 then (a, 0) else (0, a)

/-- Combine two shifted components in one 200-bit digit, real part first.
The signed expression also specifies the encoding before proving bounds. -/
def powerPair (p : ℤ × ℤ) : ℤ :=
  (p.1 + 2 ^ 85) + 2 ^ 100 * (p.2 + 2 ^ 85)

/-- Obtain all 22 shifted fields from two integer products. Odd degrees
multiply the amplitude by i, exchanging the components and negating y. -/
def powerProducts (x y c : ℤ) : ℕ :=
  let u := x * c
  let v := y * c
  let a := powerRead u true + powerRead (-v) false
  let b := powerRead v true + powerRead u false
  a + (b <<< 100)

/-- Group the low and high fields of all digits by linearity. -/
private theorem pack_components (f g : ℕ → ℤ) (a : ℤ) :
    powerPack 11 f + a * powerPack 11 g = powerPack 11 (fun j ↦ f j + a * g j) := by
  simpa only [one_mul] using power_pack_linear 11 1 a f g

/-- Adding the disjoint even and odd fields needs no carry correction. -/
private theorem pack_plus (f g : ℕ → ℤ) :
    powerPack 11 f + powerPack 11 g = powerPack 11 (fun j ↦ f j + g j) := by
  simpa only [one_mul] using pack_components f g 1

/-- The two products agree with all eleven separately rounded complex
products. This only requires scalar bounds and the alternating axis layout. -/
theorem power_products_eq {x y : ℤ} {c : ℕ → ℤ} (hx : |x| ≤ 9 * 2 ^ 80) (hy : |y| ≤ 9 * 2 ^ 80)
    (hc : ∀ j < 11, |c j| ≤ 3 * 2 ^ 80) :
    (powerProducts x y (powerPack 11 c) : ℤ) =
      powerPack 11 (fun j ↦ powerPair (chirpMulDiv (x, y) (powerAxis j (c j)) 1)) := by
  have hn : |-y| ≤ 9 * 2 ^ 80 := by
    rw [abs_neg]; exact hy
  unfold powerProducts
  dsimp only
  rw [← neg_mul y]
  simp only [Nat.shiftLeft_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    power_read_eq hx hc, power_read_eq hy hc, power_read_eq hn hc, pack_plus]
  rw [mul_comm _ ((2 : ℤ) ^ 100), pack_components]
  apply power_pack_congr
  intro j _
  cases h : (j % 2 == 0) <;>
    simp only [powerAxis, h, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, powerPair,
      chirpMulDiv, mul_zero, zero_add, sub_zero, zero_sub, add_zero, Nat.cast_one, one_mul, neg_mul]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
