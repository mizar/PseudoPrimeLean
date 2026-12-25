/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.PackedCycle
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Exact signed cyclic products for fixed-point transforms -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Under the packed product capacity condition, the digit at k is the sum
over all i with the unique complementary index k - i modulo n. -/
theorem mesh_cycle_sum {n W : ℕ} [NeZero n] (x y : Fin n → ℕ) (k : Fin n)
    (hc : n * n * W < meshRadix 1) (hb : ∀ i j, x i * y j ≤ W) :
    meshDigit (meshCycle n (meshPack x) (meshPack y)) k.val = ∑ i, x i * y (k - i) := by
  rw [mesh_cycle_digit x y k.isLt hc hb, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he (j : Fin n) : (i.val + j.val) % n = k.val ↔ j = k - i := by
    rw [eq_sub_iff_add_eq', Fin.ext_iff, Fin.val_add]
  simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Pack signed coefficients as natural numbers using a common additive offset.
The convolution theorem requires the shifted digits to be nonnegative. -/
def shiftPack {n : ℕ} (a : ℤ) (x : Fin n → ℤ) : ℕ :=
  meshPack fun i ↦ (x i + a).toNat

/-- The two offsets contribute the same bias at every output index, since
subtraction from k permutes the second input. Subtract it once per digit. -/
def cycleBias {n : ℕ} (a b : ℤ) (x y : Fin n → ℤ) : ℤ :=
  b * (∑ i, x i) + a * (∑ i, y i) + n * a * b

/-- Expanding the shifted products recovers the signed convolution up to
the index-independent constant needed by the integer checker. -/
private theorem shift_sum {n : ℕ} [NeZero n] (a b : ℤ) (x y : Fin n → ℤ) (k : Fin n) :
    (∑ i, (x i + a) * (y (k - i) + b)) = (∑ i, x i * y (k - i)) + cycleBias a b x y := by
  have he : ∑ i, y (k - i) = ∑ i, y i := Equiv.sum_comp (Equiv.subLeft k) y
  simp only [cycleBias, add_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, he]
  ring

/-- A verified product of offset words gives each signed cyclic sum exactly.
Nonnegativity allows the natural casts to be reversed. The uniform capacity
bound prevents carries, independently of the signs of the original data. -/
theorem signed_cycle {n W : ℕ} [NeZero n] (a b : ℤ) (x y : Fin n → ℤ) (k : Fin n)
    (hx : ∀ i, 0 ≤ x i + a) (hy : ∀ i, 0 ≤ y i + b) (hc : n * n * W < meshRadix 1)
    (hb : ∀ i j, (x i + a).toNat * (y j + b).toNat ≤ W) :
    (meshDigit (meshCycle n (shiftPack a x) (shiftPack b y)) k.val : ℤ) - cycleBias a b x y =
      ∑ i, x i * y (k - i) := by
  unfold shiftPack
  rw [mesh_cycle_sum _ _ k hc hb, sub_eq_iff_eq_add, ← shift_sum]
  simp only [Nat.cast_sum, Nat.cast_mul, Int.toNat_of_nonneg (hx _), Int.toNat_of_nonneg (hy _)]

end PseudoPrime.Analysis
