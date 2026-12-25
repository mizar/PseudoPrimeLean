/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortParts
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortKernel
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortPowers

/-! # A fixed half-length archive for endpoint sums -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A proper factor p of n with p at least two leaves a quotient q at least two.
When n is at most N, each factor therefore fits in the first N / 2 slots. -/
private theorem split_half {n p q N : ℕ} (hn : n ≤ N) (hp : 2 ≤ p) (hlt : p < n) (he : n = p * q) :
    p ≤ N / 2 ∧ q ≤ N / 2 := by
  have hq : 2 ≤ q := by
    by_contra h
    have hle := Nat.mul_le_mul_left p (Nat.le_of_lt_succ (Nat.lt_of_not_ge h))
    rw [Nat.mul_one, ← he] at hle
    exact Nat.not_le_of_lt hlt hle
  have hu : p * q ≤ N := he ▸ hn
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2), Nat.le_div_iff_mul_le (by decide : 0 < 2),
    Nat.mul_comm q]
  exact ⟨(Nat.mul_le_mul_left p hq).trans hu, (Nat.mul_le_mul_right q hp).trans hu⟩

/-- For a checked split of n, recover the bound on the two stored indices.
The field equalities identify them with the reference divisor and quotient. -/
private theorem split_slots {v n N : ℕ} (hn : n ≤ N) (hs : shortSplit n = true)
    (ha : v % 2048 = shortDivisor n) (hb : v / 2048 = n / shortDivisor n) :
    v % 2048 ≤ N / 2 ∧ v / 2048 ≤ N / 2 := by
  unfold shortSplit at hs
  obtain ⟨hp, ht, he, _⟩ := of_decide_eq_true hs
  rw [ha, hb]
  exact split_half hn hp ht he

/-- At any step through N the half-length archive supplies the same digit.
Only a split reads the archive. In that case both factors are in both archives. -/
private theorem half_next {m N n v : ℕ} (hm : (m : ℝ) / 10 ^ 9 ≤ 6000) (right : Bool)
    (hu : N ≤ 1600) (hn : n + 1 ≤ N) (h : shortFieldOK (n + 1) v = true) :
    shortWordNext m right v (shortArchive (shortPowers m (shortSide right)) (N / 2)) =
      shortEncode (shortPowers m (shortSide right) (n + 1)) := by
  rw [short_word_next_eq, ← short_next_eq hm right (hn.trans hu) h]
  unfold shortFieldOK at h
  unfold shortNext
  split at h <;> rename_i hz
  · rw [ite_eq_left hz, ite_eq_left hz]
  rw [ite_eq_right hz, ite_eq_right hz]
  split at h <;> rename_i hv
  · obtain ⟨hs, ha, hb, hp, hpn, hq, hqn⟩ := of_decide_eq_true h
    obtain ⟨hp', hq'⟩ := split_slots hn hs ha hb
    have hf := fun i hi (h : i ≤ N / 2) =>
      short_power_fits hm right i hi (h.trans ((Nat.div_le_self _ _).trans hu))
    have hf' := fun i hi (h : i ≤ n) =>
      short_power_fits hm right i hi (h.trans ((Nat.le_of_succ_le hn).trans hu))
    rw [ite_eq_left hv, ite_eq_left hv, short_slot_eq hf hp hp', short_slot_eq hf hq hq',
      short_slot_eq hf' hp (Nat.le_of_lt_succ hpn), short_slot_eq hf' hq (Nat.le_of_lt_succ hqn)]
  · rw [ite_eq_right hv, ite_eq_right hv]

/-- For k additional powers within the cutoff, adding their sum to the stored prefix
gives exactly the packed prefix through N / 2 + k. Each induction step uses the frozen archive. -/
private theorem word_sum_eq {field : ℕ → ℕ}
    (h : ∀ i, 0 < i → i ≤ 1600 → shortFieldOK i (field i) = true) {m N : ℕ}
    (hm : (m : ℝ) / 10 ^ 9 ≤ 6000) (right : Bool) (hu : N ≤ 1600) (k : ℕ) (hk : N / 2 + k ≤ N) :
    shortPackedPrefix (shortPowers m (shortSide right)) (N / 2) +
        shortWordSum field m right (shortArchive (shortPowers m (shortSide right)) (N / 2)) (N / 2)
          k =
      shortPackedPrefix (shortPowers m (shortSide right)) (N / 2 + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ (N / 2) k] at hk ⊢
    have hn := half_next hm right hu hk (h _ (Nat.succ_pos _) (hk.trans hu))
    rw [shortWordSum, shortPackedPrefix]
    change _ + (_ + shortWordNext m right (field (N / 2 + k + 1)) _) = _
    rw [← Nat.add_assoc, ih (Nat.le_of_succ_le hk), hn]

/-- The last term can be recovered directly from the short archive for 0 < N ≤ 1600.
The single-term decoding lemma removes its two offsets without a carry. -/
private theorem half_last {field : ℕ → ℕ}
    (h : ∀ i, 0 < i → i ≤ 1600 → shortFieldOK i (field i) = true) {m N : ℕ}
    (hm : (m : ℝ) / 10 ^ 9 ≤ 6000) (hn : 0 < N) (hu : N ≤ 1600) (right : Bool) :
    shortUnpack
        (shortWordNext m right (field N) (shortArchive (shortPowers m (shortSide right)) (N / 2)))
        1 =
      shortPowers m (shortSide right) N := by
  cases N with
  | zero => exact False.elim (Nat.lt_irrefl _ hn)
  | succ n =>
    rw [half_next hm right hu le_rfl (h _ hn hu),
      short_decode_one (short_power_fits hm right _ hn hu)]

/-- For verified inputs, m/10^9 ≤ 6000 and 0 < N ≤ 1600, the integer endpoint
at any height t decodes to the rational reference value. Decode the separate last
term and the sum through N − 1 directly, using the half-length prefix. -/
theorem short_half_value_eq {field : ℕ → ℕ}
    (h : ∀ i, 0 < i → i ≤ 1600 → shortFieldOK i (field i) = true) {m N : ℕ}
    (hm : (m : ℝ) / 10 ^ 9 ≤ 6000) (hn : 0 < N) (hu : N ≤ 1600) (right : Bool) (t : ℤ) :
    Analysis.gridPair (2 ^ 48) (shortHalfValue field m N right t) =
      shortValue N (shortPowers m (shortSide right)) t := by
  have he := Nat.add_sub_of_le (Nat.le_sub_one_of_lt (Nat.div_lt_self hn (by decide : 1 < 2)))
  have hp := (Nat.sub_le N 1).trans hu
  have hs := word_sum_eq h hm right hu (N - 1 - N / 2) (he.le.trans (Nat.sub_le _ _))
  rw [he] at hs
  simp only [shortHalfValue, short_part_coefficient_eq, short_word_prefix_eq,
    short_collect_eq h hm right ((Nat.div_le_self N 2).trans hu), half_last h hm hn hu, hs,
    shortValue,
    short_unpack_prefix hp (fun i hi hiu => short_power_fits hm right i hi (hiu.trans hp))]

/-- For integer pairs p and q, clearing the common denominator in the rational
endpoint bound gives the exact integer expression. Expand the two scales and
use the absolute value of a positive denominator. -/
private theorem scaled_short_dot (p q : ℤ × ℤ) :
    (shortDotBound p q : ℚ) =
      let u := Analysis.gridPair (2 ^ 48) p
      let v := Analysis.gridPair (2 ^ 48) q
      let e : ℚ := 1 / 10 ^ 11 + 18 / 10 ^ 9
      (2 ^ 48 * 10 ^ 11) ^ 2 *
        (u.1 * v.1 + u.2 * v.2 + e * (|u.1| + |v.1| + |u.2| + |v.2| + 2 * e)) := by
  simp only [shortDotBound, Analysis.gridPair, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_abs, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, abs_div, abs_pow,
    abs_of_pos (by norm_num only : (0 : ℚ) < 2)]
  ring

/-- Testing the integer numerator gives the same strict inequality as the
rational endpoint comparison, since the multiplier is a positive square. -/
theorem short_dot_eq (p q : ℤ × ℤ) :
    decide (shortDotBound p q < 0) =
      shortCompare (Analysis.gridPair (2 ^ 48) p) (Analysis.gridPair (2 ^ 48) q) := by
  apply Bool.eq_iff_iff.mpr
  simp only [shortCompare, decide_eq_true_eq]
  rw [← Int.cast_lt_zero (R := ℚ), scaled_short_dot]
  conv_lhs =>
    rhs
    rw [← mul_zero ((2 ^ 48 * 10 ^ 11 : ℚ) ^ 2)]
  exact mul_lt_mul_iff_right₀ (by norm_num only)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
