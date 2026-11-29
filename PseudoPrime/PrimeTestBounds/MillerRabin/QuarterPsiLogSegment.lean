/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerTickRows

/-! # Exact logarithm sums by interval of the Euler table -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the support interval and exact lower logarithm ticks for one row. -/
def psiRowCheck (a b : ℕ) (r : EulerTickRow) : Bool :=
  let m := r.p ^ (r.k + 1)
  decide (a < m ∧ m ≤ b ∧ (r.lo.den : ℤ) ∣ 10000000000000000)

/-- Check a disjoint interval of the Euler table and its integer logarithm sum. -/
def psiSegmentCheck (a b : ℕ) (rows : List EulerTickRow) (total : ℤ) : Bool :=
  rows.all (psiRowCheck a b) && decide ((rows.map fun r ↦ eulerLogTick r.lo).sum = total)

/-- A checked interval supplies key bounds and the exact rational logarithm sum. -/
theorem psi_segment_sound {a b : ℕ} {rows : List EulerTickRow} {total : ℤ}
    (h : psiSegmentCheck a b rows total = true) :
    (∀ r ∈ rows.map EulerTickRow.toRow, a < r.p ^ (r.k + 1) ∧ r.p ^ (r.k + 1) ≤ b) ∧
      ((rows.map EulerTickRow.toRow).map (·.lo)).sum = (total : ℚ) / 10000000000000000 := by
  obtain ⟨hg, hs⟩ := Bool.and_eq_true_iff.mp h
  have hr (r : EulerTickRow) (hm : r ∈ rows) :
    a < r.p ^ (r.k + 1) ∧ r.p ^ (r.k + 1) ≤ b ∧ (r.lo.den : ℤ) ∣ 10000000000000000 :=
    of_decide_eq_true (List.all_eq_true.mp hg r hm)
  constructor
  · intro r hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    exact ⟨(hr q hq).1, (hr q hq).2.1⟩
  · have ht : (rows.map fun r ↦ eulerLogTick r.lo).sum = total := of_decide_eq_true hs
    rw [← ht]
    simp only [Int.cast_list_sum, List.map_map, Function.comp_def, div_eq_mul_inv]
    rw [← List.sum_map_mul_right]
    congr 1
    exact
      List.map_congr_left
        (fun r hm ↦ by
          change r.lo = _
          simpa only [div_eq_mul_inv] using euler_log_tick_decode r.lo (hr r hm).2.2)

/-- Filtering a certified segment below a later cutoff retains the whole segment. -/
theorem psi_segment_filter_all {rows : List EulerCenterRow} {b B : ℕ} (hb : b ≤ B)
    (h : ∀ r ∈ rows, r.p ^ (r.k + 1) ≤ b) : rows.filter (fun r ↦ r.p ^ (r.k + 1) ≤ B) = rows := by
  exact List.filter_eq_self.mpr (fun r hr ↦ decide_eq_true ((h r hr).trans hb))

/-- Filtering below an interval's excluded lower endpoint gives the empty list. -/
theorem psi_segment_filter_none {rows : List EulerCenterRow} {a B : ℕ} (ha : B ≤ a)
    (h : ∀ r ∈ rows, a < r.p ^ (r.k + 1)) : rows.filter (fun r ↦ r.p ^ (r.k + 1) ≤ B) = [] := by
  exact
    List.filter_eq_nil_iff.mpr
      (fun r hr hd ↦ (not_le_of_gt ((ha.trans_lt (h r hr)))) (of_decide_eq_true hd))

/-- A segment carries its row interval and exact logarithm total. The interval
bounds justify retaining or omitting the entire segment at a cutoff. -/
structure PsiLogSegment where
  rows : List EulerCenterRow
  lo : ℕ
  hi : ℕ
  total : ℤ
  bounds : ∀ r ∈ rows, lo < r.p ^ (r.k + 1) ∧ r.p ^ (r.k + 1) ≤ hi
  sum_eq : (rows.map (·.lo)).sum = (total : ℚ) / 10000000000000000

/-- Package a checked tick interval as a decoded logarithm segment. -/
def psiLogSegment {a b : ℕ} {rows : List EulerTickRow} {total : ℤ}
    (h : psiSegmentCheck a b rows total = true) : PsiLogSegment :=
  ⟨rows.map EulerTickRow.toRow, a, b, total, (psi_segment_sound h).1, (psi_segment_sound h).2⟩

/-- Add segment totals for the intervals wholly included at the cutoff. -/
def psiSegmentPrefix (segments : List PsiLogSegment) (B : ℕ) : ℤ :=
  (segments.map fun s ↦ if s.hi ≤ B then s.total else 0).sum

/-- At a boundary between segments, filtering the decoded list and summing
its rational endpoints agrees with the integer sum of the included segments. -/
theorem psi_segment_prefix_decode (segments : List PsiLogSegment) (B : ℕ)
    (h : ∀ s ∈ segments, s.hi ≤ B ∨ B ≤ s.lo) :
    (((segments.flatMap PsiLogSegment.rows).filter (fun r ↦ r.p ^ (r.k + 1) ≤ B)).map (·.lo)).sum =
      (psiSegmentPrefix segments B : ℚ) / 10000000000000000 := by
  induction segments with
  | nil =>
    simp only [List.flatMap_nil, List.filter_nil, List.map_nil, List.sum_nil, psiSegmentPrefix,
      Int.cast_zero, zero_div]
  | cons s rest ih =>
    have hrest := ih (fun t ht ↦ h t (List.mem_cons_of_mem _ ht))
    simp only [psiSegmentPrefix] at hrest ⊢
    simp only [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, hrest]
    by_cases hb : s.hi ≤ B
    · rw [psi_segment_filter_all hb (fun r hr ↦ (s.bounds r hr).2), s.sum_eq, ite_eq_left hb,
        Int.cast_add, add_div]
    · have ha := (h s List.mem_cons_self).resolve_left hb
      rw [psi_segment_filter_none ha (fun r hr ↦ (s.bounds r hr).1)]
      simp only [List.map_nil, List.sum_nil, ite_eq_right hb, zero_add]

end PseudoPrime.PrimeTestBounds.MillerRabin
