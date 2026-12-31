/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.PrimeTestBounds.MillerRabin.PrincipalLowerCertificate
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleEulerPrefix1000
import Mathlib.Tactic.Ring

/-! # Scanning a list of weight endpoints once for sorted queries -/

-- Only the named per-cell theorems expose these internal certificates.
set_option linter.privateModule false

namespace PseudoPrime.PrimeTestBounds.MillerRabin

section

variable {α : Type} (bound cut weight : α → Nat)

/-- Keep the suffix from the first endpoint covering n. Any discarded row
also fails all later searches when the indices are nondecreasing. -/
private noncomputable def suffix (n : Nat) (rs : List α) : List α :=
  rs.dropWhile fun r ↦ decide (bound r < n)

/-- For any row order the first surviving endpoint is the first match of the
original linear search. Empty results agree as well. -/
private theorem suffix_head (n : Nat) (rs : List α) :
    (suffix bound n rs).head? = rs.find? (fun r ↦ decide (n ≤ bound r)) := by
  unfold suffix
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : n ≤ bound r
    · rw [List.dropWhile_cons_of_neg, List.find?_cons_of_pos]
      · rfl
      · exact decide_eq_true h
      · exact fun he ↦ Nat.not_lt_of_ge h (of_decide_eq_true he)
    · rw [List.dropWhile_cons_of_pos, List.find?_cons_of_neg]
      · exact ih
      · exact fun he ↦ h (of_decide_eq_true he)
      · exact decide_eq_true (Nat.lt_of_not_ge h)

/-- If m is at least n, discarding endpoints below n preserves the search
for m. This permits repeated matches at the same endpoint. -/
private theorem suffix_find {n m : Nat} (h : n ≤ m) (rs : List α) :
    (suffix bound n rs).find? (fun r ↦ decide (m ≤ bound r)) =
      rs.find? (fun r ↦ decide (m ≤ bound r)) := by
  unfold suffix
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases hr : bound r < n
    · rw [List.dropWhile_cons_of_pos, List.find?_cons_of_neg (a := r)]
      · exact ih
      · exact fun he ↦ Nat.not_le_of_gt (Nat.lt_of_lt_of_le hr h) (of_decide_eq_true he)
      · exact decide_eq_true hr
    · rw [List.dropWhile_cons_of_neg]
      exact fun he ↦ hr (of_decide_eq_true he)

/-- Each input pair consists of an index and a scaled lower logarithm.
A successful scan returns the integer dot product. Missing rows, a wrong
cutoff and an inexact small endpoint all invalidate the scan. -/
private noncomputable def scan (c : Nat) : List (Nat × Nat) → List α → Option Nat
  | [], _ => some 0
  | x :: xs, rs =>
    let tail := suffix bound x.1 rs
    match tail.head? with
    | none => none
    | some r =>
      if 1 ≤ x.1 ∧ (11 ≤ x.1 ∨ x.1 = bound r) ∧ cut r = c then
        (scan c xs tail).map (fun v ↦ x.2 * weight r + v)
      else none

/-- A successful search at index n provides an actual first matching row,
so the original default cannot affect this contribution. -/
private def Eligible (c n : Nat) (rs : List α) : Prop :=
  ∃ r, rs.find? (fun t ↦ decide (n ≤ bound t)) = some r ∧ 1 ≤ n ∧ (11 ≤ n ∨ n = bound r) ∧ cut r = c

/-- The original contribution uses a new search from the start of the table.
The caller supplies the original default row. -/
private noncomputable def contribution (d : α) (rs : List α) (x : Nat × Nat) : Nat :=
  x.2 * weight ((rs.find? (fun r ↦ decide (x.1 ≤ bound r))).getD d)

/-- A successful search gives all the selection hypotheses for the defaulted
lookup used by the original rational lower bound. -/
private theorem eligible_result {c n : Nat} {rs : List α} (d : α) (h : Eligible bound cut c n rs) :
    let r := (rs.find? (fun t ↦ decide (n ≤ bound t))).getD d
    1 ≤ n ∧ r ∈ rs ∧ n ≤ bound r ∧ (11 ≤ n ∨ n = bound r) ∧ cut r = c := by
  obtain ⟨r, hr, hn, hb, hc⟩ := h
  rw [hr]
  have he := List.find?_some (p := fun t ↦ decide (n ≤ bound t)) hr
  exact ⟨hn, List.mem_of_find?_eq_some hr, of_decide_eq_true he, hb, hc⟩

/-- The head row and the remaining subtotal are obtained from one successful
step. The recursive call keeps the current endpoint for the next key. -/
private theorem scan_step {c z : Nat} {x : Nat × Nat} {xs : List (Nat × Nat)} {rs : List α}
    (h : scan bound cut weight c (x :: xs) rs = some z) :
    ∃ r v,
      rs.find? (fun t ↦ decide (x.1 ≤ bound t)) = some r ∧
        (1 ≤ x.1 ∧ (11 ≤ x.1 ∨ x.1 = bound r) ∧ cut r = c) ∧
        scan bound cut weight c xs (suffix bound x.1 rs) = some v ∧ x.2 * weight r + v = z := by
  rw [scan] at h
  cases hr : (suffix bound x.1 rs).head? with
  | none => simp only [hr, reduceCtorEq] at h
  | some r =>
    simp only [hr] at h
    split at h
    · rename_i hv
      obtain ⟨v, hs, hz⟩ := Option.map_eq_some_iff.mp h
      exact ⟨r, v, (suffix_head bound x.1 rs).symm.trans hr, hv, hs, hz⟩
    · contradiction

/-- A result certifies every original search and the sum obtained from those
searches, with the lower logarithms kept in integer units. -/
private def Checked (c : Nat) (d : α) (xs : List (Nat × Nat)) (rs : List α) (z : Nat) : Prop :=
  (∀ x ∈ xs, Eligible bound cut c x.1 rs) ∧ (xs.map (contribution bound weight d rs)).sum = z

/-- The suffix and the entire list give identical search results at all
remaining keys. Transfer both selection validity and the weighted sum. -/
private theorem checked_of_suffix {c n z : Nat} {d : α} {xs : List (Nat × Nat)} {rs : List α}
    (hn : ∀ x ∈ xs, n ≤ x.1) (h : Checked bound cut weight c d xs (suffix bound n rs) z) :
    Checked bound cut weight c d xs rs z := by
  constructor
  · intro x hx
    have hv := h.1 x hx
    unfold Eligible at hv
    rw [suffix_find bound (hn x hx)] at hv
    exact hv
  · refine Eq.trans (congrArg List.sum (List.map_congr_left ?_)) h.2
    intro x hx
    unfold contribution
    rw [suffix_find bound (hn x hx)]

/-- For nondecreasing input indices, a successful scan checks exactly the
first matching endpoints used by fresh lookups. Its integer sum is independent
of the fallback value. The endpoint rows may be in any order. -/
private theorem scan_sound {c z : Nat} (d : α) {xs : List (Nat × Nat)} {rs : List α}
    (ho : xs.Pairwise (fun x y ↦ x.1 ≤ y.1)) (h : scan bound cut weight c xs rs = some z) :
    Checked bound cut weight c d xs rs z := by
  induction xs generalizing rs z with
  | nil =>
    rw [scan, Option.some.injEq] at h
    exact ⟨fun x hx ↦ False.elim (List.not_mem_nil hx), h⟩
  | cons x xs ih =>
    obtain ⟨r, v, hr, hv, ht, hz⟩ := scan_step bound cut weight h
    obtain ⟨hle, hp⟩ := List.pairwise_cons.mp ho
    have hrest := checked_of_suffix bound cut weight hle (ih hp ht)
    constructor
    · intro y hy
      rcases List.mem_cons.mp hy with he | hy
      · rw [he]
        exact ⟨r, hr, hv⟩
      · exact hrest.1 y hy
    · rw [List.map_cons, List.sum_cons, hrest.2, contribution, hr]
      exact hz

end

/-- Each table entry uses a fixed logarithm scale and an integer weight.
All other coordinates remain available to the original analytic checker. -/
private abbrev CellRow :=
  LowerRow 1000 1000000

/-- Read a lower logarithm in billionths. The equality to the source value
is checked for the support before the dot product is decoded. -/
private noncomputable def loUnits (r : RefinedEulerAtom) : ℕ :=
  ((r.lo * 1000000000).num).toNat

/-- The scan uses a sorted list of distinct prime-power indices. This condition
also records the exact lower logarithm at each index, including any extensions. -/
private def ExactInputs (data : ℕ → RefinedEulerAtom) (ks : List ℕ) : Prop :=
  ks.Pairwise (· < ·) ∧ ∀ n ∈ ks, refinedPsiLower n (data n) = (loUnits (data n) : ℚ) / 1000000000

/-- Attach the corresponding lower logarithm without changing the index order. -/
private noncomputable def withUnits (data : ℕ → RefinedEulerAtom) (n : ℕ) : ℕ × ℕ :=
  (n, loUnits (data n))

/-- The reference search uses the original default d, including the case
of a missing endpoint. A successful scan rules out this case. -/
private noncomputable def pickEndpoint (rs : List CellRow) (d : CellRow) (n : ℕ) : CellRow :=
  (rs.find? (fun r ↦ decide (n ≤ r.b))).getD d

/-- Divide the integer dot product by its fixed scale of 10^15. Induct on
the remaining inputs to avoid any rearrangement of the rational sum. -/
private theorem decode_sum (data : ℕ → RefinedEulerAtom) (rs : List CellRow) (d : CellRow)
    (ks : List ℕ) (h : ExactInputs data ks) :
    (ks.map fun n ↦ refinedPsiLower n (data n) * ((pickEndpoint rs d n).weight / 1000000 : ℚ)).sum =
      (((ks.map (withUnits data)).map (contribution LowerRow.b LowerRow.weight d rs)).sum : ℕ) /
        (1000000000000000 : ℚ) := by
  induction ks with
  | nil => simp only [List.map_nil, List.sum_nil, Nat.cast_zero, zero_div]
  | cons n ks
    ih =>
    have ht : ExactInputs data ks :=
      ⟨(List.pairwise_cons.mp h.1).2, fun j hj ↦ h.2 j (List.mem_cons_of_mem n hj)⟩
    have hx := h.2 n List.mem_cons_self
    rw [List.map_cons, List.sum_cons, List.map_cons, List.map_cons, List.sum_cons, Nat.cast_add,
      add_div, hx, ih ht, contribution, Nat.cast_mul, withUnits, pickEndpoint]
    ring

/-- The two original goals for a support, a table and a lower bound q.
The application later supplies the actual fallback and the unmodified row table. -/
private def CellResult (c : ℕ) (data : ℕ → RefinedEulerAtom) (s : Finset ℕ) (rs : List CellRow)
    (d : CellRow) (q : ℚ) : Prop :=
  (∀ n ∈ s,
      1 ≤ n ∧
        pickEndpoint rs d n ∈ rs ∧
        n ≤ (pickEndpoint rs d n).b ∧
        (11 ≤ n ∨ n = (pickEndpoint rs d n).b) ∧ (pickEndpoint rs d n).cut = c) ∧
    q < ∑ n ∈ s, refinedPsiLower n (data n) * ((pickEndpoint rs d n).weight / 1000000 : ℚ)

/-- Given exact input data and a checked integer z, the fresh lookups all
succeed and the original rational sum exceeds q. Distinct indices identify
the finite set sum with the list sum. -/
private theorem cell_result (c : ℕ) (data : ℕ → RefinedEulerAtom) {ks : List ℕ} {s : Finset ℕ}
    (rs : List CellRow) (d : CellRow) (q : ℚ) (z : ℕ) (hs : s = ks.toFinset)
    (h : ExactInputs data ks)
    (hv : scan LowerRow.b LowerRow.cut LowerRow.weight c (ks.map (withUnits data)) rs = some z)
    (hq : q < (z : ℚ) / 1000000000000000) : CellResult c data s rs d q := by
  have ho : (ks.map (withUnits data)).Pairwise (fun x y ↦ x.1 ≤ y.1) :=
    List.pairwise_map.mpr (h.1.imp (fun hlt ↦ Nat.le_of_lt hlt))
  have ht := scan_sound LowerRow.b LowerRow.cut LowerRow.weight d ho hv
  rw [hs]
  constructor
  · intro n hn
    have he := ht.1 (withUnits data n) (List.mem_map_of_mem (List.mem_toFinset.mp hn))
    exact eligible_result LowerRow.b LowerRow.cut d he
  · rw [List.sum_toFinset _ (h.1.imp ne_of_lt), decode_sum data rs d ks h, ht.2]
    exact hq

/-- The certified common Euler keys before the cutoff is applied. -/
private noncomputable def allKeys : List ℕ :=
  refinedEulerRows.map Prod.fst

/-- Filter the common list in its original order for ordinary cells. -/
private noncomputable def selectedKeys (c : ℕ) : List ℕ :=
  allKeys.filter fun n ↦ decide (n ≤ c)

/-- All 193 original rows have an exact lower logarithm in billionths.
This test is independent of the endpoint order and all cell cutoffs. -/
private theorem units_exact :
    (refinedEulerRows.all fun r ↦ decide (r.2.lo = (loUnits r.2 : ℚ) / 1000000000)) = true := by
  decide +kernel

/-- The table supplies prime powers and the lookup returns the listed atom.
Consequently the lower contribution can use the verified grid value. -/
private theorem all_exact : ExactInputs refinedEulerData allKeys := by
  refine ⟨List.isChain_iff_pairwise.mp prefix_keys_chain, ?_⟩
  intro n hn
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
  obtain ⟨i, hi, _, _⟩ := row_bucket hr
  have hp := refined_euler_checked_prime_pow (List.all_eq_true.mp (bucket_check i) r hi)
  rw [row_lookup r hr, refinedPsiLower, ite_eq_left hp]
  exact of_decide_eq_true (List.all_eq_true.mp units_exact r hr)

/-- The common support filtered by the cutoff is exactly the set of selected
keys. This is the finite set used in every ordinary selection theorem. -/
private theorem selected_eq (c : ℕ) :
    refinedEulerPrefixSet.filter (fun n ↦ n ≤ c) = (selectedKeys c).toFinset := by
  ext n
  simp only [Finset.mem_filter, refinedEulerPrefixSet, List.mem_toFinset, selectedKeys,
    List.mem_filter, decide_eq_true_eq, allKeys]

/-- Filtering preserves order, distinctness and the exact lower logarithms. -/
private theorem selected_exact (c : ℕ) : ExactInputs refinedEulerData (selectedKeys c) := by
  exact ⟨all_exact.1.filter _, fun n hn ↦ all_exact.2 n (List.mem_filter.mp hn).1⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
