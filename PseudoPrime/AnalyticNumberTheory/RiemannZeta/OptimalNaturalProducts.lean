/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPowerCache

/-! # Natural products for translated amplitudes -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Select the two parities of the real product and the correct sign for each
imaginary product. The three arguments already contain the rounding offset. -/
def powerMerge (u v w : ℕ) : ℕ :=
  let a := u >>> 80
  let re := (a &&& powerMask 11 true) + ((w >>> 80) &&& powerMask 11 false)
  let im := ((v >>> 80) &&& powerMask 11 true) + (a &&& powerMask 11 false)
  re + (im <<< 100)

/-- Multiply translated coordinates by a signed word, branching on its sign only once.
Subtract the translation in the same scale before extracting the rounded digits. -/
def powerNatural (x y : ℕ) (c : ℤ) : ℕ :=
  let o := powerOffset.toNat
  match c with
  | .ofNat z =>
    let b := 2 ^ 85 * z
    let v := y * z
    powerMerge (o + x * z - b) (o + v - b) (o + b - v)
  | .negSucc n =>
    let z := n + 1
    let b := 2 ^ 85 * z
    let v := y * z
    powerMerge (o + b - x * z) (o + b - v) (o + v - b)

/-- Express a translated signed product using truncated subtraction. The identity
also holds outside the range where the offset dominates the product. -/
private theorem power_plus (x z : ℕ) :
    (powerOffset + unshiftPower x * (z : ℤ)).toNat = powerOffset.toNat + x * z - 2 ^ 85 * z := by
  rw [← Int.toNat_sub, Int.natCast_add, Int.toNat_of_nonneg (by decide), Int.natCast_mul,
    Int.natCast_mul, Nat.cast_pow, Nat.cast_ofNat, unshiftPower, sub_mul, ← add_sub_assoc]

/-- Negating the product exchanges the translation term and the coordinate product. -/
private theorem power_minus (x z : ℕ) :
    (powerOffset + -(unshiftPower x * (z : ℤ))).toNat = powerOffset.toNat + 2 ^ 85 * z - x * z := by
  rw [← Int.toNat_sub, Int.natCast_add, Int.toNat_of_nonneg (by decide), Int.natCast_mul,
    Int.natCast_mul, Nat.cast_pow, Nat.cast_ofNat, unshiftPower, sub_mul, neg_sub, ← add_sub_assoc]

/-- Assemble the signed products by passing three rounded numerators to the merger. -/
private theorem merge_products (x y c : ℤ) :
    powerProducts x y c =
      powerMerge (powerOffset + x * c).toNat (powerOffset + y * c).toNat
        (powerOffset + -(y * c)).toNat := by
  rfl

/-- For either sign of the scalar word all rounded fields agree with the two
original products. No bound on the translated inputs is required. -/
theorem power_natural_eq (x y : ℕ) (c : ℤ) :
    powerNatural x y c = powerProducts (unshiftPower x) (unshiftPower y) c := by
  rw [merge_products]
  cases c with
  | ofNat z => rw [powerNatural, Int.ofNat_eq_natCast, power_plus, power_plus, power_minus]
  | negSucc
    n =>
    have he : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by
      rw [Int.negSucc_eq, Int.natCast_add, Int.natCast_one]
    rw [powerNatural, he, mul_neg, mul_neg, neg_neg, power_minus, power_minus, power_plus]

/-- Rotate once and read both translated coordinates without converting to signed integers. -/
def naturalProducts (v : ℕ) (c : ℤ) : ℕ :=
  let p := readRotation v
  powerNatural p.1 p.2.1 c

/-- Apply the same rebasing operation to the sum of the natural products in one bin. -/
def naturalFold (l : List ℕ) (cs : List ℤ) : ℕ :=
  let word := (List.zipWith naturalProducts l cs).foldr (fun v w ↦ v + w) 0
  (ColumnTotal.mk word l.length).rebase

/-- Compute the aggregate Taylor coefficients for each bin in a checked state. -/
def RotationState.naturalSums (s : RotationState) (cs : List (List (List ℤ))) : StepSums :=
  ⟨List.zipWith (List.zipWith naturalFold) s.rows cs⟩

/-- Equality of the products transfers the original check to all rows and bins, even
before the separate verification of the proposed powers. -/
theorem natural_sums_eq (s : RotationState) (cs : List (List (List ℤ))) :
    s.naturalSums cs = s.powerSums cs := by
  have he : naturalProducts = rotatedProducts := by
    funext v c
    exact power_natural_eq _ _ _
  have hf : naturalFold = powerFold := by
    funext l t
    rw [naturalFold, he, powerFold]
  rw [RotationState.naturalSums, hf, RotationState.powerSums]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
