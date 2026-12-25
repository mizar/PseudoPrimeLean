/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.PackedMesh
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Simultaneous tests on signed linear combinations of mesh digits -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Linear encoding of signed coefficients in base 2^200, including
negative values. Bounds are imposed separately when decoding the sum. -/
def signedMesh (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range n, f i * meshRadix i

/-- Splitting off the low digit shifts the remaining signed coefficients. -/
private theorem signed_succ (n : ℕ) (f : ℕ → ℤ) :
    signedMesh (n + 1) f = f 0 + meshRadix 1 * signedMesh n (fun i ↦ f (i + 1)) := by
  rw [signedMesh, Finset.sum_range_succ', signedMesh, Finset.mul_sum,
    show meshRadix 0 = 1 by decide, Nat.cast_one, mul_one, add_comm]
  refine congrArg (f 0 + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [mesh_radix_add, Nat.cast_mul]
  ring

/-- Repacking a slice of a natural word recovers exactly its selected
low digits. The equality is in the integers to support later subtraction. -/
theorem signed_mesh_digits (x n : ℕ) :
    signedMesh n (fun i ↦ meshDigit x i) = (↑(x % meshRadix n) : ℤ) := by
  induction n generalizing x with
  | zero =>
    rw [signedMesh, Finset.sum_range_zero, show meshRadix 0 = 1 by decide, Nat.mod_one,
      Nat.cast_zero]
  | succ n
    ih =>
    have hs (i : ℕ) : meshDigit x (i + 1) = meshDigit (x / meshRadix 1) i := by
      rw [add_comm i, mesh_digit_shift]
    rw [signed_succ]
    simp only [hs]
    rw [ih, meshDigit, show meshRadix 0 = 1 by decide, Nat.div_one, add_comm n, mesh_radix_add 1 n,
      ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_mod x _ (meshRadix n), ← Nat.cast_mul, ←
      Nat.cast_add, Nat.mod_add_div]

/-- Two signed expansions of the same integer agree when each pair of
corresponding digits differs by strictly less than one base. -/
private theorem signed_unique {n : ℕ} {f g : ℕ → ℤ} (he : signedMesh n f = signedMesh n g)
    (hb : ∀ i < n, |f i - g i| < (meshRadix 1 : ℤ)) (i : ℕ) (hi : i < n) : f i = g i := by
  induction n generalizing f g i with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    rw [signed_succ, signed_succ] at he
    have h := abs_lt.mp (hb 0 (Nat.succ_pos n))
    have hp : (0 : ℤ) < meshRadix 1 := Nat.cast_pos.mpr (mesh_radix_pos 1)
    have ht : signedMesh n (fun j ↦ f (j + 1)) = signedMesh n (fun j ↦ g (j + 1)) := by
      rcases
        lt_trichotomy (signedMesh n (fun j ↦ f (j + 1))) (signedMesh n (fun j ↦ g (j + 1))) with
        hl | hl | hl
      · linarith only [he, h.2, mul_le_mul_of_nonneg_left (Int.add_one_le_iff.mpr hl) hp.le]
      · exact hl
      · linarith only [he, h.1, mul_le_mul_of_nonneg_left (Int.add_one_le_iff.mpr hl) hp.le]
    cases i with
    | zero =>
      rw [ht] at he; exact add_right_cancel he
    | succ i => exact ih ht (fun j hj ↦ hb _ (Nat.succ_lt_succ hj)) i (Nat.lt_of_succ_lt_succ hi)

/-- Check an integer encoding after a common shift. Requiring it to fit
in n digits prevents silent truncation of negative or oversized results. -/
def signedFits (n W : ℕ) (x : ℤ) : Bool :=
  decide (0 ≤ x ∧ x.toNat < meshRadix n) && meshFits n W x.toNat

/-- A successful mask test and the prior coefficient bounds certify
each signed coefficient. The proof compares with the ordinary expansion
rather than assuming there is no carry in intermediate signed sums. -/
theorem signed_fits_bounds {n W : ℕ} {x : ℤ} {f : ℕ → ℤ} (hp : 0 < W) (hw : W ≤ meshRadix 1)
    (ht : signedFits n W x = true) (he : x = signedMesh n f)
    (hb : ∀ i < n, (W : ℤ) - meshRadix 1 ≤ f i ∧ f i < meshRadix 1) {j : ℕ} (hj : j < n) :
    0 ≤ f j ∧ f j < W := by
  simp only [signedFits, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨hx, hn⟩, hm⟩ := ht
  have hd (i : ℕ) (hi : i < n) : (meshDigit x.toNat i : ℤ) < W :=
    Nat.cast_lt.mpr (mesh_fits_lt hp hw hm hi)
  have hy : signedMesh n f = signedMesh n (fun i ↦ meshDigit x.toNat i) := by
    rw [signed_mesh_digits, Nat.mod_eq_of_lt hn, Int.toNat_of_nonneg hx, he]
  have hz (i : ℕ) (hi : i < n) : |f i - (meshDigit x.toNat i : ℤ)| < meshRadix 1 := by
    have hu : (0 : ℤ) ≤ meshDigit x.toNat i := Nat.cast_nonneg _
    exact abs_lt.mpr ⟨by linarith only [(hb i hi).1, hd i hi], by linarith only [(hb i hi).2, hu]⟩
  rw [signed_unique hy hz j hj]
  exact ⟨Nat.cast_nonneg _, hd j hj⟩

/-- Replicating a signed constant uses the all-ones mask. This identity
also applies to the large offsets removed from a cyclic product. -/
theorem signed_mesh_const (n : ℕ) (a : ℤ) : signedMesh n (fun _ ↦ a) = a * meshOnes n := by
  have hs : ∑ i ∈ Finset.range n, meshRadix i = meshOnes n := by
    have h : (meshRadix 1 - 1) * ∑ i ∈ Finset.range n, meshRadix i + 1 = meshRadix n := by
      induction n with
      | zero =>
        rw [Finset.sum_range_zero, mul_zero, zero_add]; rfl
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, mesh_radix_add n 1]
        have he := Nat.sub_add_cancel (mesh_radix_pos 1)
        linarith only [ih, congrArg (fun x ↦ x * meshRadix n) he]
    rw [meshOnes, ← h, Nat.add_sub_cancel,
      Nat.mul_div_cancel_left _ (by decide : 0 < meshRadix 1 - 1)]
  rw [signedMesh, ← Finset.mul_sum, ← Nat.cast_sum, hs]

end PseudoPrime.Analysis
