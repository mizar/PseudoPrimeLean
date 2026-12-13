/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.GcdStep
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SignedWalk

/-! # Signed lower bounds for overlapping Gaussian cutoff intervals -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A signed lower bound in ticks for a Gaussian cutoff interval.
The fields left and right delimit the closed interval and floor is the requested bound.
The walk theorem requires a strictly positive interval length. -/
public structure SignedPsiRow where
  left : ℕ
  right : ℕ
  floor : ℤ
  deriving DecidableEq

/-- Use the largest requested floor at each cursor. The maximum handles
overlapping rows without repeating the prefix walk. -/
@[expose]
public def signedRowFloor (fallback : ℤ) (n : ℕ) : List SignedPsiRow → ℤ
  | [] => fallback
  | r :: rs =>
    let rest := signedRowFloor fallback n rs
    if r.left < n ∧ n ≤ r.right then max r.floor rest else rest

/-- Every active row is bounded by the maximum used in the signed walk.
Induction keeps the bound when the head of the list is inactive or overlaps the row. -/
private theorem row_floor_le {fallback : ℤ} {rs : List SignedPsiRow} {r : SignedPsiRow}
    (hr : r ∈ rs) {n : ℕ} (hl : r.left < n) (hu : n ≤ r.right) :
    r.floor ≤ signedRowFloor fallback n rs := by
  induction rs with
  | nil => exact False.elim (List.not_mem_nil hr)
  | cons q qs ih =>
    rw [signedRowFloor]
    rcases List.mem_cons.mp hr with h | h
    · subst q
      rw [ite_eq_left ⟨hl, hu⟩]
      exact le_max_left _ _
    · split
      · exact (ih h).trans (le_max_right _ _)
      · exact ih h

/-- For a point of a nondegenerate closed row, choose a unit interval ending inside
the row. Clamping the successor of the floor includes the integral right endpoint. -/
private theorem signed_cursor_mem {l r : ℕ} (hlt : l < r) {x : ℝ} (hleft : (l : ℝ) ≤ x)
    (hright : x ≤ r) : ∃ n : ℕ, l + 1 ≤ n ∧ n ≤ r ∧ ((n - 1 : ℕ) : ℝ) ≤ x ∧ x ≤ n := by
  let n := min (⌊x⌋₊ + 1) r
  refine ⟨n, le_min (Nat.succ_le_succ (Nat.le_floor hleft)) hlt, min_le_right _ _, ?_, ?_⟩
  · exact
      (Nat.cast_le.mpr (Nat.sub_le_of_le_add (min_le_left _ _))).trans
        (Nat.floor_le ((Nat.cast_nonneg l).trans hleft))
  · simpa only [n, Nat.cast_min, Nat.cast_add, Nat.cast_one] using
      le_min (Nat.lt_floor_add_one x).le hright

/-- A walk that verifies the maximum of the active rows certifies each
row over its entire closed interval. -/
public theorem signed_row_of_walk {a b k : ℕ} {s : AnalyticNumberTheory.JointChebyshev.Edge}
    {fallback : ℤ} {rs : List SignedPsiRow} {r : SignedPsiRow} (hr : r ∈ rs)
    (hs : AnalyticNumberTheory.JointChebyshev.Valid s) (ha : a ≤ s.n) (hb : s.n + k ≤ b)
    (hu : b ≤ 1000001)
    (hc :
      AnalyticNumberTheory.JointChebyshev.signedWalk
          (AnalyticNumberTheory.JointChebyshev.gcdStep a b) (fun n ↦ signedRowFloor fallback n rs) k
          s =
        true)
    (hstart : s.n ≤ r.left + 1) (hend : r.right < s.n + k) (hlt : r.left < r.right) {x : ℝ}
    (hleft : (r.left : ℝ) ≤ x) (hright : x ≤ r.right) :
    (r.floor : ℝ) / AnalyticNumberTheory.JointChebyshev.scale ≤ Chebyshev.psi x - x := by
  obtain ⟨n, hn₁, hn₂, hl, hh⟩ := signed_cursor_mem hlt hleft hright
  have h :=
    AnalyticNumberTheory.JointChebyshev.signed_walk_sound _ k s hs ha hb hu hc n (hstart.trans hn₁)
      (hn₂.trans_lt hend) x hl hh
  have hrow := row_floor_le (fallback := fallback) hr (Nat.lt_of_succ_le hn₁) hn₂
  exact
    (div_le_div_of_nonneg_right (Int.cast_le.mpr hrow)
          (Nat.cast_nonneg AnalyticNumberTheory.JointChebyshev.scale)).trans
      h

end PseudoPrime.PrimeTestBounds.MillerRabin
