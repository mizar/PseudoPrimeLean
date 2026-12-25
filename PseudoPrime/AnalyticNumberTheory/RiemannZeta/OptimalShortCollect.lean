/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortSize
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortPowers

/-! # Checked inputs and reuse of rounded products -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A field stores the unit, two earlier indices, or a logarithm and both amplitudes.
Check each of these interpretations against the original integer algorithms. -/
def shortFieldOK (n v : ℕ) : Bool :=
  if v == 0 then decide (n = 1)
  else
    if v < 2 ^ 22 then
      decide
        (shortSplit n = true ∧
          v % 2048 = shortDivisor n ∧
          v / 2048 = n / shortDivisor n ∧ 0 < v % 2048 ∧ v % 2048 < n ∧ 0 < v / 2048 ∧ v / 2048 < n)
    else
      decide
        (2 ≤ n ∧
          shortSplit n ≠ true ∧
          v >>> 96 = (shortLog n).1 ∧
          shortRotCode v false = shortEncode (shortLeft n) ∧
          shortRotCode v true = shortEncode (shortTurn n))

/-- Compute a single encoded power using the archive for both factors of a split. -/
def shortNext (m : ℕ) (right : Bool) (v u : ℕ) : ℕ :=
  if v == 0 then shortPack (2 ^ 50 + 2 ^ 48) (2 ^ 50)
  else
    if v < 2 ^ 22 then shortUnsigned (shortSlot u (v % 2048)) (shortSlot u (v / 2048))
    else shortUnsigned (shortEncode (shortCenter (shortIndex m (v >>> 96)))) (shortRotCode v right)

/-- At one the prescribed encoded constant agrees with the unit in the reference table. -/
private theorem short_unit_code (m : ℕ) (r : ℕ → ℤ × ℤ) :
    shortPack (2 ^ 50 + 2 ^ 48) (2 ^ 50) = shortEncode (shortPowers m r 1) := by
  rw [shortPowers, shortBuild, ite_eq_right (by decide : shortSplit 1 ≠ true), shortStart,
    ite_eq_left (by decide : (1 : ℕ) == 1)]
  rfl

/-- A checked field gives the exact reference digit. Both split factors are available
before this step, and the direct case has the same argument and the same rounded amplitude. -/
theorem short_next_eq {m n v : ℕ} (hm : (m : ℝ) / 10 ^ 9 ≤ 6000) (right : Bool) (hu : n + 1 ≤ 1600)
    (h : shortFieldOK (n + 1) v = true) :
    shortNext m right v (shortArchive (shortPowers m (shortSide right)) n) =
      shortEncode (shortPowers m (shortSide right) (n + 1)) := by
  unfold shortFieldOK at h
  unfold shortNext
  split at h <;> rename_i hz
  · rw [ite_eq_left hz, of_decide_eq_true h]
    exact short_unit_code _ _
  rw [ite_eq_right hz]
  split at h <;> rename_i hv
  · obtain ⟨hs, ha, hb, hp, hpn, hq, hqn⟩ := of_decide_eq_true h
    have hf := fun i hi (hiu : i ≤ n) =>
      short_power_fits hm right i hi ((Nat.le_succ_of_le hiu).trans hu)
    rw [ite_eq_left hv, short_slot_eq hf hp (Nat.le_of_lt_succ hpn),
      short_slot_eq hf hq (Nat.le_of_lt_succ hqn),
      short_unsigned_mul (hf _ hp (Nat.le_of_lt_succ hpn)) (hf _ hq (Nat.le_of_lt_succ hqn)), ha,
      hb, short_split_power m _ hu hs]
  · obtain ⟨hn, hs, he, hl, hr⟩ := of_decide_eq_true h
    have ha : shortRotCode v right = shortEncode (shortSide right (n + 1)) := by
      cases right
      · exact hl
      · exact hr
    rw [ite_eq_right hv, he, ha, direct_seed m _ hn hs]
    exact
      short_unsigned_mul (short_center_fits hm (Nat.succ_pos _) hu)
        (short_side_fits right (Nat.succ_pos _) hu)

/-- Build the archive and packed sum in one pass. Only the most recent pair is needed. -/
def shortCollect (field : ℕ → ℕ) (m : ℕ) (right : Bool) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let prev := shortCollect field m right k
    let y := shortNext m right (field (k + 1)) prev.1
    (prev.1 + (y <<< (128 * (k + 1))), prev.2 + y)

/-- The checked fields give both the exact archive and the sum of all encoded digits. -/
theorem short_collect_eq {field : ℕ → ℕ}
    (h : ∀ i, 0 < i → i ≤ 1600 → shortFieldOK i (field i) = true) {m : ℕ}
    (hm : (m : ℝ) / 10 ^ 9 ≤ 6000) (right : Bool) {k : ℕ} (hu : k ≤ 1600) :
    shortCollect field m right k =
      (shortArchive (shortPowers m (shortSide right)) k,
        shortPackedPrefix (shortPowers m (shortSide right)) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [shortCollect, ih (Nat.le_of_succ_le hu), shortArchive, shortPackedPrefix]
    simp only [short_next_eq hm right hu (h _ (Nat.succ_pos k) hu)]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
