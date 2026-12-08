/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.PackedConvolution
public import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-! # Extract and sum short windows of packed digits -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A subinterval of a packed vector is obtained by discarding digits on both sides. -/
theorem packed_lane_window {len start count : ℕ} (f : Fin len → ℕ) (hfit : ∀ i, f i < 2 ^ 128)
    (he : start + count ≤ len) :
    ((Nat.ofDigits (2 ^ 128) (List.ofFn f) >>> (128 * start)) &&& (2 ^ (128 * count) - 1)) =
      Nat.ofDigits (2 ^ 128)
        (List.ofFn fun i : Fin count ↦
          f ⟨start + i, (Nat.add_lt_add_left i.isLt start).trans_le he⟩) := by
  have hf (v : ℕ) (hv : v ∈ List.ofFn f) : v < 2 ^ 128 := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact hfit i
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul, pow_mul,
    Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by decide) _ hf,
    Nat.ofDigits_mod_pow_eq_ofDigits_take _ (by decide) _
      (fun v hv ↦ hf v (List.mem_of_mem_drop hv))]
  apply congrArg (Nat.ofDigits (2 ^ 128))
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn,
      min_eq_left
          ((Nat.le_sub_iff_add_le (Nat.le_of_add_right_le he)).mpr
            (by simpa only [Nat.add_comm] using he))]
  · intro i hi₁ hi₂
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]

/-- The residue of a packed base-`B` word modulo `B-1` is the residue of its digit sum. -/
theorem packed_lane_sum_mod (l : List ℕ) :
    Nat.ofDigits (2 ^ 128) l % (2 ^ 128 - 1) = l.sum % (2 ^ 128 - 1) := by
  rw [Nat.ofDigits_mod, show (2 : ℕ) ^ 128 % (2 ^ 128 - 1) = 1 by decide, Nat.ofDigits_one]

/-- Recover the signed sum of a window where the unguarded sum fits in one residue. -/
theorem guarded_lane_sum {count : ℕ} (f : Fin count → ℤ) (g : ℤ) (hguard : ∀ i, 0 ≤ g + f i)
    (hlo : 0 ≤ ∑ i, f i) (hhi : ∑ i, f i < 2 ^ 128 - 1) :
    (((Nat.ofDigits (2 ^ 128) (List.ofFn fun i : Fin count ↦ (g + f i).toNat) % (2 ^ 128 - 1) : ℕ) :
            ℤ) -
          count * g) %
        (2 ^ 128 - 1) =
      ∑ i, f i := by
  rw [packed_lane_sum_mod, Int.natCast_emod, Nat.cast_sub (by decide : 1 ≤ (2 : ℕ) ^ 128)]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, Int.emod_sub_emod, List.sum_ofFn,
    Nat.cast_sum, Int.toNat_of_nonneg (hguard _), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_sub_cancel_left]
  exact Int.emod_eq_of_lt hlo hhi

/-- A sum over a multiple of the block width equals consecutive block sums. -/
theorem sum_range_blocks (f : ℕ → ℤ) (blocks width : ℕ) :
    (∑ i ∈ Finset.range (blocks * width), f i) =
      ∑ b ∈ Finset.range blocks, ∑ i ∈ Finset.range width, f (b * width + i) := by
  induction blocks with
  | zero => simp only [Nat.zero_mul, Finset.sum_range_zero]
  | succ b ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Four adjacent coefficient sums give the mass sum when the coefficients are nonnegative. -/
theorem mass_sum_shifts (f : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f i + 11 * f (i + 1) + 11 * f (i + 2) + f (i + 3))) =
      24 * (∑ i ∈ Finset.range n, f i) - 23 * f 0 - 12 * f 1 - f 2 + 23 * f n + 12 * f (n + 1) +
        f (n + 2) := by
  have telescope (k : ℕ) :
    (∑ i ∈ Finset.range n, f (i + k + 1)) =
      (∑ i ∈ Finset.range n, f (i + k)) + f (n + k) - f k := by
    have ht := Finset.sum_range_sub (fun i ↦ f (i + k)) n
    simp only [Nat.add_right_comm _ 1 k, Nat.zero_add, Finset.sum_sub_distrib] at ht
    linarith only [ht]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 := telescope 0
  have h1 := telescope 1
  have h2 := telescope 2
  simp only [Nat.add_zero] at h0 h1 h2
  linarith only [h0, h1, h2]

/-- The absolute differences of a sequence that first falls and then rises telescope. -/
theorem sum_abs_diff_at_turn (f : ℕ → ℤ) (m n : ℕ) (hLeft : ∀ k < m, f (k + 1) ≤ f k)
    (hRight : ∀ k < n, f (m + k) ≤ f (m + k + 1)) :
    (∑ k ∈ Finset.range (m + n), |f (k + 1) - f k|) = f 0 + f (m + n) - 2 * f m := by
  have h₁ : (∑ k ∈ Finset.range m, |f (k + 1) - f k|) = f 0 - f m := by
    rw [← Finset.sum_range_sub' f]
    exact
      Finset.sum_congr rfl
        (fun k hk ↦
          (abs_sub_comm _ _).trans
            (abs_of_nonneg (sub_nonneg.mpr (hLeft k (Finset.mem_range.mp hk)))))
  have h₂ : (∑ k ∈ Finset.range n, |f (m + k + 1) - f (m + k)|) = f (m + n) - f m := by
    calc
      _ = ∑ k ∈ Finset.range n, (f (m + k + 1) - f (m + k)) :=
        Finset.sum_congr rfl
          (fun k hk ↦ abs_of_nonneg (sub_nonneg.mpr (hRight k (Finset.mem_range.mp hk))))
      _ = _ := by
        simpa only [Nat.add_zero, ← Nat.add_assoc] using Finset.sum_range_sub (fun k ↦ f (m + k)) n
  rw [Finset.sum_range_add, h₁, h₂]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
