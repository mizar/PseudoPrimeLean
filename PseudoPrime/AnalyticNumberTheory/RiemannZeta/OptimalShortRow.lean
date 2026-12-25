/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortBatch
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCertifiedCenters
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortHalf
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortBatch
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortInput
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenters
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBoxes

/-! # Billionth-scale zero certificate for the optimal sinc bands -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The executable integer sum agrees with the analytic indexing. -/
private theorem short_prefix_eq (f : ℕ → ℤ × ℤ) (k : ℕ) :
    shortPrefix f k = ∑ i ∈ Finset.Icc 1 k, f i := by
  induction k with
  | zero =>
    rw [shortPrefix, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty]
    rfl
  | succ k ih => rw [shortPrefix, Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]

/-- A successful kernel test supplies the final rational comparison.
All power and correction table hypotheses follow from the computation. -/
theorem zero_of_short_test {r : ℚ} {m : ℕ} (he : (r : ℝ) = m / 10 ^ 9) {N : ℕ} (hn : 128 ≤ N)
    (hm : N ≤ 1600) (hr : 14 ≤ (r : ℝ)) (hu : (r : ℝ) ≤ 5999) (ht : (r : ℝ) + 65 ≤ 4 * (N : ℝ))
    (hd : shortTest m N = true) :
    ∃ t ∈ Set.Ioo ((r : ℝ) - 1 / 1000000) ((r : ℝ) + 1 / 1000000),
      riemannZeta (↑(1 / 2 : ℝ) + ↑t * Complex.I) = 0 := by
  apply
    zero_of_rotated_tables he hn hm hr hu ht
      (short_powers_table m hm shortLeft (fun _ => short_left_error))
      (short_powers_table m hm shortTurn (fun _ => short_turn_error))
  rw [shortTest, shortValue, shortValue, short_prefix_eq, short_prefix_eq] at hd
  exact hd

/-- Check the cutoff and center range together with the exact endpoint
test. Integer inequalities avoid conversions in the executable input. -/
@[expose]
def shortRow (m N : ℕ) : Bool :=
  decide
      (128 ≤ N ∧
        N ≤ 1600 ∧ 14 * 10 ^ 9 ≤ m ∧ m ≤ 5999 * 10 ^ 9 ∧ m + 65 * 10 ^ 9 ≤ 4 * N * 10 ^ 9) &&
    shortTest m N

/-- A successful integer row gives a critical zero within the radius
required for the certified prefix of optimal centers. -/
theorem short_row_zero {m N : ℕ} (h : shortRow m N = true) :
    ∃ t : ℝ,
      |t - ((m / (10 ^ 9 : ℚ) : ℚ) : ℝ)| ≤ 0.000001 ∧
        riemannZeta (↑(1 / 2 : ℝ) + ↑t * Complex.I) = 0 := by
  obtain ⟨hh, hd⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hn, hm, hl, hu, ht⟩ := of_decide_eq_true hh
  have he : ((m / (10 ^ 9 : ℚ) : ℚ) : ℝ) = m / 10 ^ 9 := by
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  have h₁ : (14 : ℝ) * 10 ^ 9 ≤ m := by exact_mod_cast hl
  have h₂ : (m : ℝ) ≤ 5999 * 10 ^ 9 := by exact_mod_cast hu
  have h₃ : (m : ℝ) + 65 * 10 ^ 9 ≤ 4 * N * 10 ^ 9 := by exact_mod_cast ht
  obtain ⟨t, ⟨ha, hb⟩, hz⟩ :=
    zero_of_short_test he hn hm
      (by
        rw [he]; linarith only [h₁])
      (by
        rw [he]; linarith only [h₂])
      (by
        rw [he]; linarith only [h₃])
      hd
  exact ⟨t, abs_le.mpr ⟨by linarith only [ha], by linarith only [hb]⟩, hz⟩

/-- With a verified field table, accepting the two integer endpoints suffices for the
reference row test. Convert their sign comparison and use the exact prefix identities. -/
theorem short_row_of_half {field : ℕ → ℕ}
    (h : ∀ i, 0 < i → i ≤ 1600 → shortFieldOK i (field i) = true) {m N : ℕ}
    (hd : shortHalfRow field m N = true) : shortRow m N = true := by
  obtain ⟨hc, ht⟩ := Bool.and_eq_true_iff.mp hd
  obtain ⟨hn, hu, _, hb, _⟩ := of_decide_eq_true hc
  have hm : (m : ℝ) / 10 ^ 9 ≤ 6000 := by
    have ha : (m : ℝ) ≤ 5999 * 10 ^ 9 := by exact_mod_cast hb
    linarith only [ha]
  have hp := lt_of_lt_of_le (by decide : 0 < 128) hn
  rw [short_dot_eq, short_half_value_eq h hm hp hu, short_half_value_eq h hm hp hu] at ht
  exact Bool.and_eq_true_iff.mpr ⟨hc, ht⟩

/-- Check a block of 32 adjacent inputs starting at one plus the block offset. -/
private def checkInputs (b : ℕ) : Bool :=
  (List.range 32).all fun j =>
    let i := b * 32 + j + 1
    shortFieldOK i (shortInput i)

/-- Each block verifies its own inputs against the integer formulas. -/
private theorem input_blocks : (List.range 50).all checkInputs = true := by
  decide +kernel

/-- The input check covers all bases needed by any admissible cutoff. -/
theorem short_input_ok (i : ℕ) (hi : 0 < i) (hu : i ≤ 1600) :
    shortFieldOK i (shortInput i) = true := by
  have hb : (i - 1) / 32 < 50 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.sub_lt_right_of_lt_add hi (Nat.lt_succ_of_le hu))
  have hc := List.all_eq_true.mp input_blocks _ (List.mem_range.mpr hb)
  have hd := List.all_eq_true.mp hc _ (List.mem_range.mpr (Nat.mod_lt (i - 1) (by decide : 0 < 32)))
  dsimp only at hd
  rw [Nat.mul_comm, Nat.div_add_mod, Nat.sub_add_cancel hi] at hd
  exact hd

/-- A verified interval extends any certified prefix ending at its lower boundary.
The check itself is independent of the proof of the preceding interval. -/
theorem short_batch_extend {b k : ℕ} (hd : shortBatch b k = true) (hp : CertifiedCenters b) :
    CertifiedCenters (b + k) := by
  intro i hi
  rcases Nat.lt_or_ge i b with hl | hl
  · exact hp i hl
  have hj : i - b < k := Nat.sub_lt_left_of_lt_add hl hi
  have ht := List.all_eq_true.mp hd _ (List.mem_range.mpr hj)
  dsimp only at ht
  rw [Nat.add_sub_of_le hl] at ht
  exact short_row_zero (short_row_of_half short_input_ok ht)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
