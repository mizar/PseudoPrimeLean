/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.PackedMesh
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fintype.BigOperators

/-! # Carry-free cyclic convolution of packed natural numbers -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Encode n bounded coefficients, starting at the least significant digit.
The digit bound is imposed when the product is decoded. -/
def meshPack {n : ℕ} (x : Fin n → ℕ) : ℕ :=
  ∑ i, x i * meshRadix i.val

/-- Fold the high half of a packed product into its low half.
For n digits on each side a single wrap suffices. -/
def meshCycle (n x y : ℕ) : ℕ :=
  let p := x * y
  p % meshRadix n + p / meshRadix n

/-- A single term occupies exactly its chosen digit if its coefficient fits.
This allows the packed product to be decoded term by term. -/
private theorem digit_single {a : ℕ} (ha : a < meshRadix 1) (i j : ℕ) :
    meshDigit (a * meshRadix i) j = if i = j then a else 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ j from h)
    have hlt := Nat.mul_lt_mul_of_pos_right ha (mesh_radix_pos i)
    rw [mul_comm (meshRadix 1), ← mesh_radix_add] at hlt
    have hb : meshRadix (i + 1) ≤ meshRadix j := by
      rw [hk, mesh_radix_add (i + 1) k]
      exact Nat.le_mul_of_pos_right _ (mesh_radix_pos k)
    rw [ite_eq_right h.ne, meshDigit, Nat.div_eq_of_lt (hlt.trans_le hb), Nat.zero_mod]
  · rw [ite_eq_left rfl, meshDigit, Nat.mul_div_cancel _ (mesh_radix_pos i), Nat.mod_eq_of_lt ha]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ i from h)
    rw [ite_eq_right h.ne', ← mesh_digit_mod (Nat.lt_succ_self j), hk, mesh_radix_add (j + 1) k,
      mul_left_comm, Nat.mul_mod_right, meshDigit, Nat.zero_div, Nat.zero_mod]

/-- Expand the packed product by pairs of input positions. The exponents add,
so only the two positions j and n+j can contribute after wrapping. -/
private theorem pack_product {n : ℕ} (x y : Fin n → ℕ) :
    meshPack x * meshPack y =
      ∑ p : Fin n × Fin n, x p.1 * y p.2 * meshRadix (p.1.val + p.2.val) := by
  rw [Fintype.sum_prod_type, meshPack, meshPack, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mesh_radix_add]
  ring

/-- A raw product digit sums the coefficients on one diagonal.
The capacity condition even allows all pairs to occupy the same position. -/
private theorem product_digit {n W : ℕ} (x y : Fin n → ℕ) (hc : n * n * W < meshRadix 1)
    (hw : W < meshRadix 1) (hb : ∀ i j, x i * y j ≤ W) (k : ℕ) :
    meshDigit (meshPack x * meshPack y) k =
      ∑ p : Fin n × Fin n, if p.1.val + p.2.val = k then x p.1 * y p.2 else 0 := by
  rw [pack_product, mesh_digit_sum _ _ (W := W)]
  · exact Finset.sum_congr rfl fun p _ ↦ digit_single ((hb p.1 p.2).trans_lt hw) _ _
  · simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using hc
  · intro p _ i _
    rw [digit_single ((hb p.1 p.2).trans_lt hw)]
    split
    · exact hb p.1 p.2
    · exact Nat.zero_le _

/-- Below twice the length, wrapping combines exactly two possible diagonals.
Splitting at n gives the residue of the index without a divisibility test. -/
private theorem wrap_pair {n k i : ℕ} (hk : k < n) (hi : i < n + n) (a : ℕ) :
    (if i = k then a else 0) + (if i = n + k then a else 0) = if i % n = k then a else 0 := by
  rcases lt_or_ge i n with h | h
  · have hn := h.trans_le (Nat.le_add_right n k)
    rw [ite_eq_right hn.ne, add_zero, Nat.mod_eq_of_lt h]
  · have hn := (hk.trans_le h).ne'
    have he : i = n + k ↔ i - n = k := by
      rw [← Nat.add_left_cancel_iff (n := n) (m := i - n), Nat.add_sub_of_le h]
    rw [ite_eq_right hn, zero_add, Nat.mod_eq_sub_mod h,
      Nat.mod_eq_of_lt ((Nat.sub_lt_iff_lt_add h).mpr hi)]
    simp only [he]

/-- Read both contributing product digits at once. The bound follows from
the same sum, so no additional factor two is needed in the capacity test. -/
private theorem wrapped_digits {n W k : ℕ} (x y : Fin n → ℕ) (hk : k < n)
    (hc : n * n * W < meshRadix 1) (hw : W < meshRadix 1) (hb : ∀ i j, x i * y j ≤ W) :
    let p := meshPack x * meshPack y
    meshDigit (p % meshRadix n) k + meshDigit (p / meshRadix n) k =
      ∑ ij : Fin n × Fin n, if (ij.1.val + ij.2.val) % n = k then x ij.1 * y ij.2 else 0 := by
  dsimp only
  rw [mesh_digit_mod hk, ← mesh_digit_shift, product_digit x y hc hw hb, product_digit x y hc hw hb,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ij _ ↦ wrap_pair hk (Nat.add_lt_add ij.1.isLt ij.2.isLt) _

/-- Under the uniform product bound W and a carry-free capacity check, digit k
of the folded product is exactly the cyclic convolution at k. This connects
a single large integer multiplication to all n coefficient sums. -/
theorem mesh_cycle_digit {n W k : ℕ} (x y : Fin n → ℕ) (hk : k < n) (hc : n * n * W < meshRadix 1)
    (hb : ∀ i j, x i * y j ≤ W) :
    meshDigit (meshCycle n (meshPack x) (meshPack y)) k =
      ∑ ij : Fin n × Fin n, if (ij.1.val + ij.2.val) % n = k then x ij.1 * y ij.2 else 0 := by
  have hn := Nat.zero_lt_of_lt hk
  have hw := lt_of_le_of_lt (Nat.le_mul_of_pos_left W (Nat.mul_pos hn hn)) hc
  refine Eq.trans ?_ (wrapped_digits x y hk hc hw hb)
  unfold meshCycle
  suffices h :
    ∀ i ≤ k,
      1 * meshDigit (meshPack x * meshPack y % meshRadix n) i +
          1 * meshDigit (meshPack x * meshPack y / meshRadix n) i <
        meshRadix 1
    by simpa only [one_mul] using mesh_digit_linear h
  intro i hi
  rw [one_mul, one_mul, wrapped_digits x y (hi.trans_lt hk) hc hw hb]
  have hs : ∑ _ij : Fin n × Fin n, W < meshRadix 1 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id] using hc
  refine lt_of_le_of_lt (Finset.sum_le_sum fun ij _ ↦ ?_) hs
  split
  · exact hb ij.1 ij.2
  · exact Nat.zero_le _

/-- Masking off the low digits and shifting the product is equivalent to division
with remainder. This form permits a kernel check with shifts instead of division. -/
theorem mesh_cycle_eq (n x y : ℕ) :
    meshCycle n x y = (x * y &&& ((1 <<< (200 * n)) - 1)) + ((x * y) >>> (200 * n)) := by
  simp only [meshCycle, meshRadix, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]

/-- The radix and all its powers are one modulo the radix minus one.
This allows summing the digits with a single remainder. -/
private theorem radix_mod (j : ℕ) : meshRadix j ≡ 1 [MOD meshRadix 1 - 1] := by
  induction j with
  | zero => exact Nat.ModEq.refl 1
  | succ j ih =>
    rw [mesh_radix_add]
    have hb : meshRadix 1 ≡ 1 [MOD meshRadix 1 - 1] := by decide
    exact ih.mul hb

/-- Reducing an encoded sum modulo the radix minus one removes all
place shifts, even before the capacity condition is imposed. -/
private theorem pack_mod {n : ℕ} (x : Fin n → ℕ) (s : Finset (Fin n)) :
    (∑ i ∈ s, x i * meshRadix i.val) ≡ (∑ i ∈ s, x i) [MOD meshRadix 1 - 1] := by
  induction s using Finset.induction_on with
  | empty => exact Nat.ModEq.refl _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact Nat.ModEq.add (by simpa only [mul_one] using (radix_mod i.val).mul_left (x i)) ih

/-- The residue of a packed word is its digit sum if the sum is smaller
than the modulus. Each digit is bounded by W and there are n digits. -/
theorem mesh_pack_sum {n W : ℕ} (x : Fin n → ℕ) (h : ∀ i, x i ≤ W) (hw : n * W < meshRadix 1 - 1) :
    meshPack x % (meshRadix 1 - 1) = ∑ i, x i := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at hs
  exact Eq.trans (pack_mod x Finset.univ) (Nat.mod_eq_of_lt (hs.trans_lt hw))

/-- Retrieve a single digit of a packed vector. The coarse capacity bound
is enough to preclude carries even if all digits were placed at one index. -/
theorem mesh_pack_read {n W : ℕ} (x : Fin n → ℕ) (h : ∀ i, x i ≤ W) (hw : n * W < meshRadix 1)
    (k : Fin n) : meshDigit (meshPack x) k.val = x k := by
  have hp := lt_of_le_of_lt (Nat.le_mul_of_pos_left W (Nat.zero_lt_of_lt k.isLt)) hw
  unfold meshPack
  rw [mesh_digit_sum _ _ (W := W)]
  · have he (i : Fin n) : meshDigit (x i * meshRadix i.val) k.val = if i = k then x i else 0 := by
      rw [digit_single ((h i).trans_lt hp)]
      simp only [Fin.ext_iff]
    simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · simpa only [Finset.card_univ, Fintype.card_fin] using hw
  · intro i _ j _
    rw [digit_single ((h i).trans_lt hp)]
    split
    · exact h i
    · exact Nat.zero_le _

end PseudoPrime.Analysis
