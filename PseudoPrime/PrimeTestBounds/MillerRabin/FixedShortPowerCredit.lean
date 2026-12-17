/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTransfer
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortAnchor

/-! # Recovering covered prime powers above the prefix -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Additional signed mass for a covered base at most 2000. The free
minorant already accounts for the negative part of the test. -/
noncomputable def powerCredit (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  if n.minFac ≤ 2000 then
    8 * (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * max 0 (f (Real.log n))
  else 0

/-- Each extra term is nonnegative, so any subset of powers suffices. -/
theorem powerCredit_nonneg (f : ℝ → ℝ) (n : ℕ) : 0 ≤ powerCredit f n := by
  unfold powerCredit
  split
  · exact
      mul_nonneg
        (mul_nonneg (by norm_num only)
          (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)))
        (le_max_left _ _)
  exact le_rfl

private theorem trace_credit {m u v : ℝ} (hm : 0 ≤ m) (hv : v ≤ min (3 * u) (-u)) :
    2 * m * v + 8 * m * max 0 u ≤ 3 * (2 * m * u) := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_left hu]
    linarith only [mul_le_mul_of_nonneg_left (hv.trans (min_le_left _ _)) hm]
  rw [max_eq_right hu]
  linarith only [mul_le_mul_of_nonneg_left (hv.trans (min_le_right _ _)) hm]

/-- With X at least 2000, add the credit to the free minorant on the
whole tail. The lower endpoint is excluded to avoid counting it twice. -/
theorem signed_tail_credit (f v : ℝ → ℝ) {X b : ℝ} (hx : 2000 ≤ X) (hb : 12.1 ≤ b)
    (hw : ∀ u ∈ Set.Ioc 12.1 b, v u ≤ min (3 * f u) (-f u)) :
    signedPairMass f X 179872 +
        (logCellMass v 12.1 b + ∑ n ∈ Finset.Ioc 179871 ⌊Real.exp b⌋₊, powerCredit f n) ≤
      signedPairMass f X (⌊Real.exp b⌋₊ + 1) := by
  have he := Nat.succ_le_succ (Nat.floor_mono (Real.exp_le_exp.mpr hb))
  rw [anchor_floor] at he
  have hi :
    Finset.Ico (179871 + 1) (⌊Real.exp b⌋₊ + 1) = Finset.Ioc (179871 : ℕ) ⌊Real.exp b⌋₊ := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_Ioc, Nat.succ_le_iff, Nat.lt_succ_iff]
  unfold signedPairMass logCellMass
  rw [anchor_floor, ← Finset.sum_range_add_sum_Ico _ he, hi, ← Finset.sum_add_distrib]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hn
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hl)
  rw [← anchor_floor] at hl
  have ha := (Real.lt_log_iff_exp_lt hp).mpr (Nat.lt_of_floor_lt hl)
  have ht := (Real.log_le_iff_le_exp hp).mpr ((Nat.le_floor_iff (Real.exp_pos _).le).mp hu)
  have hm := div_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n)) (Real.sqrt_nonneg n)
  have h := hw _ ⟨ha, ht⟩
  dsimp only [powerCredit]
  by_cases hc : n.minFac ≤ 2000
  · have hX : (n.minFac : ℝ) ≤ X := le_trans (by exact_mod_cast hc : (n.minFac : ℝ) ≤ 2000) hx
    rw [ite_eq_left hc, ite_eq_left hX]
    exact trace_credit hm h
  rw [ite_eq_right hc, add_zero]
  have hm' := mul_nonneg zero_le_two hm
  have h1 := mul_le_mul_of_nonneg_left (h.trans (min_le_left _ _)) hm'
  have h2 := mul_le_mul_of_nonneg_left (h.trans (min_le_right _ _)) hm'
  split
  · linarith only [h1]
  exact le_min (by linarith only [h1]) (by linarith only [h2])

end PseudoPrime.PrimeTestBounds.MillerRabin
