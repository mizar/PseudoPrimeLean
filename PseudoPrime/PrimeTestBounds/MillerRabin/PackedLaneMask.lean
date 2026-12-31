/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.PackedConvolution
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-! # Sign bits of guarded packed coefficients -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Append k blocks of b zero lanes to x. The mask construction uses 1024 lanes
per block, so no individual step needs to shift by more than 131,072 bits. -/
private def shiftLaneBlocks (b x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 => shiftLaneBlocks b x k <<< (128 * b)

/-- The shifts of the individual blocks add to the original shift count. -/
private theorem shift_lane_blocks_eq (b x k : ℕ) :
    shiftLaneBlocks b x k = x <<< (128 * (b * k)) := by
  induction k with
  | zero => simp only [shiftLaneBlocks, Nat.mul_zero, Nat.shiftLeft_zero]
  | succ k ih => rw [shiftLaneBlocks, ih, ← Nat.shiftLeft_add, Nat.mul_succ, Nat.mul_add]

/-- Keep the specification of a long mask available without normalizing its
successive powers during kernel conversion. The witness is computed by the
same bounded shifts and its equality is proved for every length. -/
private opaque longRepunit (n : ℕ) : { m : ℕ // m = ((1 <<< (128 * n)) - 1) / (2 ^ 128 - 1) } :=
  ⟨(shiftLaneBlocks 1024 (1 <<< (128 * (n % 1024))) (n / 1024) - 1) / (2 ^ 128 - 1), by
    rw [shift_lane_blocks_eq, ← Nat.shiftLeft_add, ← Nat.mul_add, Nat.mod_add_div]⟩

/-- A word with the digit one in each of its first n lanes. Numerical checks
request at most one block. Larger masks are symbolic specifications. -/
def laneRepunit (n : ℕ) : ℕ :=
  if n ≤ 1024 then ((1 <<< (128 * n)) - 1) / (2 ^ 128 - 1) else (longRepunit n).val

/-- Both representations give the geometric quotient. Only short masks need
to evaluate a shift when the kernel compares concrete coefficients. -/
theorem lane_repunit_eq_shift (n : ℕ) :
    laneRepunit n = ((1 <<< (128 * n)) - 1) / (2 ^ 128 - 1) := by
  unfold laneRepunit
  split
  · rfl
  · exact (longRepunit n).property

/-- The digit formula is the corresponding finite geometric sum. -/
theorem lane_repunit_eq_sum (n : ℕ) : laneRepunit n = ∑ j ∈ Finset.range n, (2 ^ 128 : ℕ) ^ j := by
  rw [lane_repunit_eq_shift, Nat.shiftLeft_eq, one_mul, pow_mul]
  exact Nat.div_eq_of_eq_mul_left (by decide) (geom_sum_mul_of_one_le (by decide) n).symm

/-- Multiplication by the digit-one word can be computed with shifts and a division. -/
theorem lane_spread_eq (word n : ℕ) :
    ((word <<< (128 * n)) - word) / (2 ^ 128 - 1) = word * laneRepunit n := by
  refine Nat.div_eq_of_eq_mul_left (by decide) ?_
  rw [lane_repunit_eq_sum, mul_assoc, geom_sum_mul_of_one_le (by decide), Nat.mul_sub, mul_one,
    Nat.shiftLeft_eq, pow_mul]

/-- Appending one lane on the low end shifts every existing digit. -/
theorem lane_repunit_succ (n : ℕ) : laneRepunit (n + 1) = 1 + 2 ^ 128 * laneRepunit n := by
  rw [lane_repunit_eq_sum (n + 1), lane_repunit_eq_sum n, Finset.sum_range_succ', pow_zero,
    Nat.add_comm 1, Finset.mul_sum]
  exact congrArg (· + 1) (Finset.sum_congr rfl (fun j _ ↦ pow_succ' _ j))

/-- The high-bit mask marks lane `j` whenever it lies in the word. -/
theorem lane_mask_bit {n j : ℕ} (h : j < n) :
    (2 ^ 127 * laneRepunit n).testBit (128 * j + 127) = true := by
  induction n generalizing j with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n
    ih =>
    have hmask : 2 ^ 127 * laneRepunit (n + 1) = 2 ^ 128 * (2 ^ 127 * laneRepunit n) + 2 ^ 127 := by
      rw [lane_repunit_succ]
      ring
    rw [hmask, Nat.testBit_two_pow_mul_add _ (by decide : 2 ^ 127 < 2 ^ 128)]
    cases j with
    | zero => exact rfl
    | succ j =>
      have hi : 128 * (j + 1) + 127 = (128 * j + 127) + 128 := by ring
      rw [hi, ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_left _ _)), Nat.add_sub_cancel]
      exact ih (Nat.lt_of_succ_lt_succ h)

/-- Evaluation equals the weighted coefficient sum through any index beyond the degree. -/
theorem signed_poly_eval_sum (p : Polynomial ℤ) {n : ℕ} (hdeg : p.natDegree < n) (b : ℤ) :
    p.eval b = ∑ i : Fin n, p.coeff i * b ^ (i : ℕ) := by
  have hp : Polynomial.ofFn n (fun i : Fin n ↦ p.coeff i) = p :=
    Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hdeg
  rw [← hp, Polynomial.ofFn_eq_sum_monomial]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  rw [← Polynomial.ofFn_eq_sum_monomial, hp]

/-- The natural packed guard digits evaluate the polynomial plus the uniform offset. -/
theorem signed_poly_pack_eval (p : Polynomial ℤ) {n : ℕ} {g : ℤ} (hdeg : p.natDegree < n)
    (hfit : ∀ i < n, 0 ≤ g + p.coeff i) :
    ((Nat.ofDigits (2 ^ 128) (List.ofFn fun i : Fin n ↦ (g + p.coeff i).toNat) : ℕ) : ℤ) =
      p.eval (2 ^ 128) + g * (laneRepunit n : ℤ) := by
  have hcast (i : Fin n) : ((g + p.coeff i).toNat : ℤ) = g + p.coeff i :=
    Int.toNat_of_nonneg (hfit i i.isLt)
  rw [packed_nat_eval, Nat.cast_sum, signed_poly_eval_sum p hdeg, lane_repunit_eq_sum]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hcast, add_mul, Finset.sum_add_distrib,
    Nat.cast_sum, ← Finset.mul_sum, Finset.sum_range, add_comm]

/-- Adding a guard to every coefficient gives a carry-free natural word when the digits fit. -/
theorem signed_poly_lane {p : Polynomial ℤ} {n j word : ℕ} {g : ℤ} (hdeg : p.natDegree < n)
    (hj : j < n) (hfit : ∀ i < n, 0 ≤ g + p.coeff i ∧ g + p.coeff i < 2 ^ 128)
    (hword : (word : ℤ) = p.eval (2 ^ 128) + g * (laneRepunit n : ℤ)) :
    (((word >>> (128 * j)) % 2 ^ 128 : ℕ) : ℤ) = g + p.coeff j := by
  let f (i : Fin n) := (g + p.coeff i).toNat
  have hcast (i : Fin n) : (f i : ℤ) = g + p.coeff i := Int.toNat_of_nonneg (hfit i i.isLt).1
  have hsum := signed_poly_pack_eval p hdeg (fun i hi ↦ (hfit i hi).1)
  have hpacked : word = Nat.ofDigits (2 ^ 128) (List.ofFn f) :=
    Int.ofNat_inj.mp (hword.trans hsum.symm)
  have hdigits : ∀ v ∈ List.ofFn f, v < 2 ^ 128 := by
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact Int.ofNat_lt.mp ((hcast i).trans_lt (hfit i i.isLt).2)
  rw [Nat.shiftRight_eq_div_pow, pow_mul, hpacked,
    packed_nat_digit (by decide) (List.ofFn f) hdigits (i := j)
      (by simpa only [List.length_ofFn] using hj),
    List.getElem_ofFn]
  exact hcast ⟨j, hj⟩

/-- A marked lane of a shifted mask exposes the high bit of the original lane. -/
theorem lane_mask_result_bit {word start count result i : ℕ}
    (h : (word >>> (128 * start)) &&& (2 ^ 127 * laneRepunit count) = result) (hi : i < count) :
    word.testBit (128 * (start + i) + 127) = result.testBit (128 * i + 127) := by
  have hb := congrArg (fun x : ℕ ↦ x.testBit (128 * i + 127)) h
  simpa only [Nat.testBit_and, Nat.testBit_shiftRight, lane_mask_bit hi, Bool.and_true, Nat.mul_add,
    Nat.add_assoc] using hb

/-- The high bit of a 128-bit lane records whether its digit reaches the half-base. -/
theorem lane_high_bit_iff (word j : ℕ) :
    word.testBit (128 * j + 127) = true ↔ 2 ^ 127 ≤ (word >>> (128 * j)) % 2 ^ 128 := by
  let digit := (word >>> (128 * j)) % 2 ^ 128
  have hlt : digit < 2 ^ 128 := Nat.mod_lt _ (by decide)
  have hd : digit.testBit 127 = word.testBit (128 * j + 127) := by
    rw [show digit = (word >>> (128 * j)) % 2 ^ 128 from rfl, Nat.testBit_mod_two_pow]
    change (true && (word >>> (128 * j)).testBit 127) = word.testBit (128 * j + 127)
    rw [Bool.true_and, Nat.testBit_shiftRight]
  rw [← hd]
  constructor
  · intro h
    refine le_of_not_gt (fun hsmall ↦ ?_)
    exact Bool.noConfusion ((Nat.testBit_lt_two_pow hsmall).symm.trans h)
  · intro h
    exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h hlt

/-- A signed coefficient bounded in magnitude fits after adding a suitable guard. -/
theorem lane_add_guard_fits {x m g : ℤ} (hx : |x| ≤ m) (hg : m ≤ g) (hbase : g + m < 2 ^ 128) :
    0 ≤ g + x ∧ g + x < 2 ^ 128 := by
  have h := abs_le.mp hx
  have hl : 0 ≤ x + g := neg_le_iff_add_nonneg.mp ((neg_le_neg hg).trans h.1)
  exact ⟨by simpa only [add_comm] using hl, (add_le_add (le_refl g) h.2).trans_lt hbase⟩

/-- The high bit is set exactly when the signed coefficient reaches the guard threshold. -/
theorem signed_poly_lane_bit {p : Polynomial ℤ} {n j word : ℕ} {g : ℤ} (hdeg : p.natDegree < n)
    (hj : j < n) (hfit : ∀ i < n, 0 ≤ g + p.coeff i ∧ g + p.coeff i < 2 ^ 128)
    (hword : (word : ℤ) = p.eval (2 ^ 128) + g * (laneRepunit n : ℤ)) :
    word.testBit (128 * j + 127) = true ↔ 2 ^ 127 - g ≤ p.coeff j := by
  rw [lane_high_bit_iff]
  have hd := signed_poly_lane hdeg hj hfit hword
  have hc :
    (2 : ℕ) ^ 127 ≤ (word >>> (128 * j)) % 2 ^ 128 ↔
      (2 : ℤ) ^ 127 ≤ (((word >>> (128 * j)) % 2 ^ 128 : ℕ) : ℤ) := by
    exact_mod_cast Iff.rfl
  rw [hc, hd, sub_le_iff_le_add']

/-- An all-set mask certifies a set high bit at every position in the interval. -/
theorem lane_mask_set {word start count j : ℕ}
    (h : (word >>> (128 * start)) &&& (2 ^ 127 * laneRepunit count) = 2 ^ 127 * laneRepunit count)
    (hj : start ≤ j) (he : j < start + count) : word.testBit (128 * j + 127) = true := by
  have hi : j - start < count :=
    (Nat.sub_lt_iff_lt_add hj).mpr (by simpa only [Nat.add_comm] using he)
  have hb := (lane_mask_result_bit h hi).trans (lane_mask_bit hi)
  rwa [Nat.add_sub_of_le hj] at hb

/-- An all-clear mask certifies a clear high bit at every position in the interval. -/
theorem lane_mask_clear {word start count j : ℕ}
    (h : (word >>> (128 * start)) &&& (2 ^ 127 * laneRepunit count) = 0) (hj : start ≤ j)
    (he : j < start + count) : word.testBit (128 * j + 127) = false := by
  have hi : j - start < count :=
    (Nat.sub_lt_iff_lt_add hj).mpr (by simpa only [Nat.add_comm] using he)
  have hb := lane_mask_result_bit h hi
  rwa [Nat.add_sub_of_le hj, Nat.zero_testBit] at hb

end PseudoPrime.PrimeTestBounds.MillerRabin
