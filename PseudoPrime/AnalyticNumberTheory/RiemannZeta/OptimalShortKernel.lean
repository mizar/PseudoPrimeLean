/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortPhaseCode
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortCollect
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortWords

/-! # Correctness of primitive endpoint updates -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Regrouping each numerator preserves the reference product for arbitrary words.
Both sides of every truncated subtraction agree before the final 48-bit shifts. -/
private theorem word_mul_eq (u v : ℕ) : shortWordMul u v = shortUnsigned u v := by
  have hi (a b c d : ℕ) : 2 ^ 50 * (a + b + c + d) = 2 ^ 50 * (a + c) + 2 ^ 50 * (b + d) := by ring
  have hs (x : ℕ) : x + 2 ^ 101 + 2 ^ 98 + 2 ^ 47 = x + (2 ^ 101 + 2 ^ 98 + 2 ^ 47) := by
    rw [add_assoc x, add_assoc x]
  unfold shortUnsigned
  dsimp only
  rw [hs, hi, add_assoc _ (2 ^ 98) (2 ^ 47)]
  rfl

/-- The low-bit mask is reduction modulo the slot radix for every word and index. -/
private theorem word_slot_eq (u i : ℕ) : shortWordSlot u i = shortSlot u i := by
  exact Nat.and_two_pow_sub_one_eq_mod _ _

/-- Every field gives the same encoded power as the reference evaluator.
The threshold selects the same branch and the phase and product identities preserve its value. -/
theorem short_word_next_eq (m : ℕ) (right : Bool) (v u : ℕ) :
    shortWordNext m right v u = shortNext m right v u := by
  have he : v ≤ 2 ^ 22 - 1 ↔ v < 2 ^ 22 := Nat.lt_succ_iff.symm
  simp only [shortWordNext, Bool.cond_eq_ite, Nat.ble_eq, he, word_mul_eq, word_slot_eq,
    short_center_code_eq]
  rfl

/-- For any input function, center and side, the first k updates agree with
both components of the reference collector by induction on k. -/
theorem short_word_prefix_eq (field : ℕ → ℕ) (m : ℕ) (right : Bool) (k : ℕ) :
    shortWordPrefix field m right k = shortCollect field m right k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [shortWordPrefix, shortCollect, ih]
    simp only [short_word_next_eq]
    rfl

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
