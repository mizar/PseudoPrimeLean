/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSixthFactor

/-! # Certified finite correction products -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Multiply the local bounds over the primes through 64 and use
a single integer comparison to establish the five-place upper bound. -/
theorem sixth_head_bound {a b c m : ℕ} (ha : SixthCheck a) (hb : SixthCheck b) (hc : SixthCheck c)
    (ha' : 0 < a) (hb' : 0 < b) (hc' : 0 < c)
    (h :
      100000 * (∏ p ∈ Finset.Icc 2 64 with p.Prime, sixthNumerator a b c p) ≤
        m * (∏ p ∈ Finset.Icc 2 64 with p.Prime, sixthDenominator p)) :
    correctionHead (a / 6 : ℝ) (b / 6 : ℝ) (c / 6 : ℝ) ≤ (m : ℝ) / 100000 := by
  let s := (Finset.Icc 2 64).filter Nat.Prime
  have hp (p : ℕ) (h : p ∈ s) : p.Prime := (Finset.mem_filter.mp h).2
  have hu (p : ℕ) (h : p ∈ s) : p ∈ Finset.Icc 1 64 :=
    Finset.mem_Icc.mpr ⟨(hp p h).pos, (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2⟩
  have ht : 0 < (↑(∏ p ∈ s, sixthDenominator p) : ℝ) := by
    apply Nat.cast_pos.mpr
    exact
      Finset.prod_pos fun p hm ↦
        Nat.mul_pos (pow_pos (Nat.sub_pos_of_lt (hp p hm).one_lt) _)
          (pow_pos (by decide : 0 < 100000000) _)
  have hv {k : ℕ} (hk : 0 < k) : (0 : ℝ) < k / 6 := div_pos (Nat.cast_pos.mpr hk) (by norm_num only)
  apply
    (Finset.prod_le_prod₀ (fun p hm ↦ sieve_correction_nonneg (hp p hm) (hv ha') (hv hb') (hv hc'))
        (fun p hm ↦ sixth_correction_bound ha hb hc ha' hb' hc' (hp p hm) (hu p hm))).trans
  rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
    div_le_div_iff₀ ht (by norm_num only : (0 : ℝ) < 100000), mul_comm _ (100000 : ℝ)]
  have he := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at he
  exact he

/-- Verify the sixth-power inequalities for exponent 8/6 at all 64 indices. -/
theorem sixth_check_8 : SixthCheck 8 := by
  unfold SixthCheck
  decide +kernel

/-- Verify the sixth-power inequalities for exponent 9/6 at all 64 indices. -/
theorem sixth_check_9 : SixthCheck 9 := by
  unfold SixthCheck
  decide +kernel

/-- Verify the sixth-power inequalities for exponent 10/6 at all 64 indices. -/
theorem sixth_check_10 : SixthCheck 10 := by
  unfold SixthCheck
  decide +kernel

/-- Verify the sixth-power inequalities for exponent 13/6 at all 64 indices. -/
theorem sixth_check_13 : SixthCheck 13 := by
  unfold SixthCheck
  decide +kernel

/-- Verify the sixth-power inequalities for exponent 12/6 at all 64 indices. -/
theorem sixth_check_12 : SixthCheck 12 := by
  unfold SixthCheck
  decide +kernel

/-- Verify the sixth-power inequalities for exponent 14/6 at all 64 indices. -/
theorem sixth_check_14 : SixthCheck 14 := by
  unfold SixthCheck
  decide +kernel

/-- The finite correction product for the first triple is at most 1.57784. -/
theorem sixth_head_1 : correctionHead (8 / 6) (9 / 6) (10 / 6) ≤ 1.57784 := by
  have h :=
    sixth_head_bound (m := 157784) sixth_check_8 sixth_check_9 sixth_check_10 (by decide)
      (by decide) (by decide) (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at h ⊢
  exact h

/-- The finite correction product for the second triple is at most 1.90051. -/
theorem sixth_head_2 : correctionHead (13 / 6) (12 / 6) (14 / 6) ≤ 1.90051 := by
  have h :=
    sixth_head_bound (m := 190051) sixth_check_13 sixth_check_12 sixth_check_14 (by decide)
      (by decide) (by decide) (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at h ⊢
  exact h

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
