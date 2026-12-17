/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandChoice
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortAnchor

/-! # A uniform tail budget for the signed endpoint masses -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem exp_sixteen : Real.exp 16 ≤ 9000000 := by
  have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 16
  rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at h
  exact h.trans (by norm_num only)

private theorem psi_sixteen : Chebyshev.psi (Real.exp 16) ≤ 16000000 := by
  have h := Chebyshev.psi_le (Real.one_le_exp (by norm_num only : (0 : ℝ) ≤ 16))
  have hs : Real.sqrt (Real.exp 16) ≤ 3000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num only, exp_sixteen.trans (by norm_num only)⟩
  have hl : Real.log 4 ≤ 1.5 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num only, Real.log_pow, Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  rw [Real.log_exp] at h
  linarith only [h, hs, exp_sixteen, mul_le_mul_of_nonneg_right hl (Real.exp_pos 16).le]

private theorem tail_atom {f : ℝ → ℝ} (X : ℝ) (hf : ∀ x ∈ Set.Icc (12.1 : ℝ) 16, |f x| ≤ 4 / 10 ^ 8)
    {m : ℕ} (hm : m ∈ Finset.Ico 179872 (⌊Real.exp 16⌋₊ + 1)) :
    let w := 2 * (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * f (Real.log m);
    -(ArithmeticFunction.vonMangoldt m / 1600000000) ≤
      if (m.minFac : ℝ) ≤ X then 3 * w else min (3 * w) (-w) := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hm
  have hl : (179872 : ℝ) ≤ m := by exact_mod_cast hlo
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num only) hl
  have he : Real.exp 12.1 ≤ m := by
    have h := Nat.lt_floor_add_one (Real.exp 12.1)
    rw [anchor_floor, Nat.cast_ofNat] at h
    linarith only [h, hl]
  have hx :=
    hf (Real.log m)
      ⟨(Real.le_log_iff_exp_le hm0).mpr he,
        (Real.log_le_iff_le_exp hm0).mpr
          (Nat.le_floor_iff (Real.exp_pos 16).le |>.mp (Nat.le_of_lt_succ hhi))⟩
  have hs : (400 : ℝ) ≤ Real.sqrt m := Real.le_sqrt_of_sq_le (le_trans (by norm_num only) hl)
  have hn : 0 ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
  have hd := div_le_div_of_nonneg_left hn (by norm_num only : (0 : ℝ) < 400) hs
  have hw := mul_le_mul_of_nonneg_left hd (by norm_num only : (0 : ℝ) ≤ 2)
  have hp := mul_nonneg (by norm_num only : (0 : ℝ) ≤ 2) (div_nonneg hn (Real.sqrt_nonneg (m : ℝ)))
  have hy := abs_le.mp hx
  have h₁ := mul_le_mul_of_nonneg_left hy.1 hp
  have h₂ := mul_le_mul_of_nonneg_left hy.2 hp
  dsimp only
  split
  · linarith only [hn, h₁, hw]
  exact le_min (by linarith only [hn, h₁, hw]) (by linarith only [hn, h₂, hw])

/-- If the signed test is at most four hundred-millionths in absolute
value past the prefix, the entire remaining mass costs at most 0.01.
Sum the atom bound and apply the elementary Chebyshev estimate. -/
theorem band_tail_mass {f : ℝ → ℝ} (X : ℝ) (hf : ∀ x ∈ Set.Icc (12.1 : ℝ) 16, |f x| ≤ 4 / 10 ^ 8) :
    signedPairMass f X 179872 - 0.01 ≤ signedPairMass f X (⌊Real.exp 16⌋₊ + 1) := by
  have hle : 179872 ≤ ⌊Real.exp 16⌋₊ + 1 := by
    have h := Nat.floor_mono (Real.exp_le_exp.mpr (by norm_num only : (12.1 : ℝ) ≤ 16))
    rw [anchor_floor] at h
    exact Nat.succ_le_succ h
  have hsub : Finset.Ico 179872 (⌊Real.exp 16⌋₊ + 1) ⊆ Finset.Ioc 0 ⌊Real.exp 16⌋₊ := by
    intro m hm
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hm
    exact Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le (by decide) h₁, Nat.le_of_lt_succ h₂⟩
  have hsum :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)).trans
      psi_sixteen
  unfold signedPairMass
  rw [← Finset.sum_range_add_sum_Ico _ hle, sub_eq_add_neg]
  apply add_le_add_right
  apply le_trans _ (Finset.sum_le_sum fun m hm ↦ tail_atom X hf hm)
  rw [Finset.sum_neg_distrib, ← Finset.sum_div]
  linarith only [hsum]

end PseudoPrime.PrimeTestBounds.MillerRabin
