/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedBlockProduct
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSummary
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBatch
import Mathlib.Tactic.Ring

/-! # Sparse endpoint weights on the direct prime-power mesh -/

set_option linter.privateModule false

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Group 1024 consecutive weights, each in radix 2^96, in one integer.
Sixty-four such positions suffice for the padded binary projection. -/
private def meshPageBase : ℤ :=
  (2 ^ 96) ^ 1024

/-- A mesh page has positive radix. This fact justifies the divisions
used to split the checked segments in the projection. -/
private theorem mesh_page_pos : 0 < meshPageBase := by
  exact pow_pos (pow_pos (by decide : (0 : ℤ) < 2) _) _

/-- A power of the page radix shifts by exactly 1024 original digits
per page. Keep the page count symbolic while combining both offsets. -/
private theorem mesh_page_pow (k : ℕ) : meshPageBase ^ k = (2 ^ 96 : ℤ) ^ (1024 * k) := by
  unfold meshPageBase
  rw [pow_mul]

/-- Store one unsigned endpoint weight in its own page. Splitting the
two endpoints independently includes pairs straddling a page boundary. -/
private def pageWeight (i w j : ℕ) : ℤ :=
  if i / 1024 = j then (w : ℤ) * (2 ^ 96 : ℤ) ^ (i % 1024) else 0

/-- For a record set add the two deposits separately on each occupied
page. The last knot 38720 is in page 37. -/
private def meshPageSum {α : Type*} (s : Finset α) (b : α → DirectSplit) (d : ℕ) : List ℤ :=
  (List.range 38).map fun j ↦
    ∑ i ∈ s, (pageWeight ((b i).i - d) (b i).x j + pageWeight ((b i).i - d + 1) (b i).y j)

/-- Concatenating two lists of signed blocks shifts the second by the
length of the first, without expanding either evaluation. -/
private theorem mesh_eval_append (q : ℤ) (xs ys : List ℤ) :
    blockEval q (xs ++ ys) = blockEval q xs + q ^ xs.length * blockEval q ys := by
  induction xs with
  | nil => rw [List.nil_append, blockEval, List.length_nil, pow_zero, one_mul, zero_add]
  | cons x xs
    ih =>
    rw [List.cons_append, blockEval, blockEval, ih, List.length_cons, pow_succ']
    ring

/-- Interpret the list of pages as a single formal sum in the page
radix. Append its highest page at each induction step. -/
private theorem mesh_eval_range (n : ℕ) (f : ℕ → ℤ) :
    blockEval meshPageBase ((List.range n).map f) =
      ∑ j ∈ Finset.range n, f j * meshPageBase ^ j := by
  induction n with
  | zero => rw [List.range_zero, List.map_nil, blockEval, Finset.sum_range_zero]
  | succ n ih =>
    rw [List.range_succ, List.map_append, mesh_eval_append, List.length_map, List.length_range, ih,
      Finset.sum_range_succ, List.map_singleton, blockEval, blockEval, mul_zero, add_zero,
      mul_comm (meshPageBase ^ n)]

/-- Every knot in range occurs in exactly one page. Division by 1024
identifies it and the remainder locates the original radix position. -/
private theorem page_weight_sum {i : ℕ} (w : ℕ) (hi : i < 38721) :
    ∑ j ∈ Finset.range 38, pageWeight i w j * meshPageBase ^ j = (w : ℤ) * (2 ^ 96 : ℤ) ^ i := by
  have he : i / 1024 ∈ Finset.range 38 := by
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by decide)).mpr (hi.trans_le (by decide)))
  rw [Finset.sum_eq_single_of_mem _ he]
  · rw [pageWeight, ite_eq_left rfl, mul_assoc, mesh_page_pow, ← pow_add, Nat.mod_add_div]
  · intro j _ hj
    rw [pageWeight, ite_eq_right (Ne.symm hj), zero_mul]

/-- The two endpoints of a valid record reconstruct its contribution
at origin d. Only symbolic powers occur in this reconstruction. -/
private theorem page_record_sum (b : DirectSplit) (d : ℕ) (hi : b.i - d + 1 < 38721) :
    ∑ j ∈ Finset.range 38,
        (pageWeight (b.i - d) b.x j + pageWeight (b.i - d + 1) b.y j) * meshPageBase ^ j =
      b.pack d := by
  simp only [add_mul, Finset.sum_add_distrib]
  rw [page_weight_sum _ (Nat.lt_of_succ_lt hi), page_weight_sum _ hi, DirectSplit.pack, pow_succ]
  ring

/-- Given the two checked scalar totals and a weight sum below the radix,
the middle component of every valid batch agrees with its separate pages.
The guard total excludes out-of-range indices, including the second endpoint. -/
private theorem mesh_summary_pages {α : Type*} (s : Finset α) (b : α → DirectSplit) (d : ℕ)
    {u e : ℤ} (hu : u < 2 ^ 96)
    (h : (∑ i ∈ s, (b i).cost d 38721) = u ∧ (∑ i ∈ s, ((b i).err : ℤ)) = e) :
    (∑ i ∈ s, (b i).summary d) = (u, blockEval meshPageBase (meshPageSum s b d), e) := by
  have he : blockEval meshPageBase (meshPageSum s b d) = ∑ i ∈ s, (b i).pack d := by
    rw [meshPageSum, mesh_eval_range]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ page_record_sum (b i) d ?_
    have hpos := deposit_all (s := s) (b := b) (d := d) (n := 38721) (h.1.trans_lt hu) hi
    have hlo : d + ((b i).i - d + 1) < d + 38721 := by
      rw [← Nat.add_assoc, Nat.add_sub_of_le hpos.1]
      exact hpos.2
    exact Nat.lt_of_add_lt_add_left hlo
  apply Prod.ext
  · simpa only [Prod.fst_sum, DirectSplit.summary] using h.1
  · apply Prod.ext
    · simpa only [Prod.snd_sum, Prod.fst_sum, DirectSplit.summary] using he.symm
    · simpa only [Prod.snd_sum, DirectSplit.summary] using h.2

end PseudoPrime.PrimeTestBounds.MillerRabin
