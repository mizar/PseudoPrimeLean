/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandGammaAbs
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGammaBase
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGamma

/-! # An explicit twelve-term gamma cutoff -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem cubic_step {r : ℝ} (hr : 24 ≤ r) :
    2 / r ^ 3 ≤ 1 / (2 * (r - 2) ^ 2) - 1 / (2 * r ^ 2) := by
  have h₀ : 0 < r := by linarith only [hr]
  have h₁ : 0 < 2 * (r - 2) ^ 2 :=
    mul_pos two_pos (sq_pos_of_pos (by linarith only [hr]))
  have h₂ := mul_pos two_pos (sq_pos_of_pos h₀)
  rw [div_sub_div _ _ h₁.ne' h₂.ne',
    div_le_div_iff₀ (pow_pos h₀ 3) (mul_pos h₁ h₂)]
  linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg r), sq_nonneg r]

private theorem cubic_sum (n : ℕ) :
    ∑ i ∈ Finset.range n, 2 / gridGammaRate (i + 12) ^ 3 ≤ (1 : ℝ) / 1000 := by
  let g := fun i : ℕ ↦ 1 / (2 * (gridGammaRate (i + 12) - 2) ^ 2)
  have ht (i : ℕ) : 2 / gridGammaRate (i + 12) ^ 3 ≤ g i - g (i + 1) := by
    have he : gridGammaRate (i + 1 + 12) - 2 = gridGammaRate (i + 12) := by
      simp only [gridGammaRate, Nat.cast_add, Nat.cast_one]
      ring
    dsimp only [g]
    rw [he]
    apply cubic_step
    simp only [gridGammaRate, Nat.cast_add, Nat.cast_ofNat]
    linarith only [Nat.cast_nonneg (α := ℝ) i]
  apply (Finset.sum_le_sum (s := Finset.range n) fun i _ ↦ ht i).trans
  rw [Finset.sum_range_sub']
  have hn : 0 ≤ g n := div_nonneg zero_le_one (mul_nonneg two_pos.le (sq_nonneg _))
  exact (sub_le_self _ hn).trans (by norm_num only [g, gridGammaRate])

/-- A main gamma sum at most one controls the first part of the
tail. The cubic part telescopes, so the total error is at most 0.002. -/
theorem band_gamma_tail {m f : ℕ → ℝ} {M F : ℝ} (hm : HasSum m M)
    (hm' : M ≤ 1) (hp : ∀ j, 0 ≤ m j) (hf : HasSum f F)
    (h : ∀ j, 24 ≤ gridGammaRate j → |f j| ≤ m j / 1000 + 2 / gridGammaRate j ^ 3) :
    |F - ∑ j ∈ Finset.range 12, f j| ≤ 0.002 := by
  have ht := (hasSum_nat_add_iff' 12).mpr hm
  apply le_of_tendsto' ((hasSum_nat_add_iff' 12).mpr hf).tendsto_sum_nat.abs
  intro n
  have hb := ht.summable.sum_le_tsum (Finset.range n) (fun j _ ↦ hp _)
  rw [ht.tsum_eq] at hb
  have hn : 0 ≤ ∑ j ∈ Finset.range 12, m j := Finset.sum_nonneg fun j _ ↦ hp j
  have hr (i : ℕ) : 24 ≤ gridGammaRate (i + 12) := by
    simp only [gridGammaRate, Nat.cast_add, Nat.cast_ofNat]
    linarith only [Nat.cast_nonneg (α := ℝ) i]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (s := Finset.range n) fun i _ ↦ h _ (hr i)).trans
  rw [Finset.sum_add_distrib, ← Finset.sum_div]
  linarith only [hb, hn, hm', cubic_sum n]

end PseudoPrime.PrimeTestBounds.MillerRabin
