/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortScan
public import PseudoPrime.Analysis.ChirpParts
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortScan

/-! # Validating natural differences for the 32 endpoint corrections -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Decoding a sum gives the sum of the two decoded pairs.
Apply the signed addition identity separately to both coordinates. -/
private theorem part_add (x y : ShortParts) :
    shortPartValue (shortPartAdd x y) = shortPartValue x + shortPartValue y := by
  simp only [shortPartValue, shortPartAdd, Analysis.net_add]
  rfl

/-- The two rounded natural differences give the signed complex product.
Use the subtraction sign in the real part before rounding the entire coordinate. -/
private theorem part_mul (x : ShortParts) (y : ℤ × ℤ) :
    shortPartValue (shortPartMul x y) = shortMul (shortPartValue x) y := by
  simp only [shortPartValue, shortPartMul, shortMul,
    Analysis.net_round _ (by decide : 0 < (2 : ℕ) ^ 47), Analysis.net_add, Analysis.net_scale,
    Nat.cast_pow, Nat.cast_ofNat, neg_mul, ← sub_eq_add_neg]
  rw [mul_comm y.1, mul_comm y.2, mul_comm y.2, mul_comm y.1]

/-- Each stored weight has zero imaginary part. Dropping the two zero products
therefore preserves the rounded value in each coordinate for any index j. -/
private theorem part_weight (x : ShortParts) (j : ℕ) :
    shortPartValue (shortPartWeight x j) = shortMul (shortPartValue x) (shortWeight j) := by
  have h : (shortWeight j).2 = 0 := rfl
  simp only [shortPartValue, shortPartWeight, shortMul,
    Analysis.net_round _ (by decide : 0 < (2 : ℕ) ^ 47), Analysis.net_scale, Nat.cast_pow,
    Nat.cast_ofNat, h, mul_zero, sub_zero, zero_add]
  rw [mul_comm (shortWeight j).1, mul_comm (shortWeight j).1]

/-- At every j the two decoded accumulators equal the reference scan at t and N.
Induct on the number of weight updates using the exact signed operations. -/
private theorem part_scan (t : ℤ) (N j : ℕ) :
    (shortPartValue (shortPartScan t N j).1, shortPartValue (shortPartScan t N j).2) =
      shortScan t N j := by
  induction j with
  | zero =>
    simp only [shortPartScan, shortScan, shortPartValue, Analysis.chirpNet, Int.toNat_sub_toNat_neg]
    rfl
  | succ j ih =>
    rw [shortPartScan, shortScan, ← ih]
    simp only [part_add, part_weight, part_mul]

/-- The natural scan gives exactly the same endpoint coefficient for every t and N.
Apply the invariant after 31 updates and handle the last odd term separately. -/
theorem short_part_coefficient_eq (t : ℤ) (N : ℕ) :
    shortPartCoefficient t N = shortCoefficient t N := by
  rw [shortPartCoefficient, shortCoefficient, ← part_scan]
  simp only [part_add, part_weight, part_mul]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
