/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.HighKernel

/-! # Event replay with the original Joint cell guards -/

namespace PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint

/-- Traversing a block with zero Mangoldt markers only advances the cursor. -/
private theorem walk_skip_zero {a b k : ℕ} (s : Edge) (hb : 101 < b)
    (h : ∀ n, s.n ≤ n → n < s.n + k → markerAt a b n = 0) :
    walk (segmentStep a b) k s = { s with n := s.n + k } := by
  induction k generalizing s with
  | zero =>
    cases s
    rfl
  | succ k ih =>
    have hs := h s.n le_rfl (Nat.lt_add_of_pos_right (Nat.succ_pos k))
    have hindex : s.n + 1 + k = s.n + (k + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 k]
    rw [walk, segmentStep, ite_eq_right (Nat.not_le_of_gt hb), hs, advance, ite_eq_left rfl]
    have htail : ∀ n, s.n + 1 ≤ n → n < s.n + 1 + k → markerAt a b n = 0 := by
      intro n ha hn
      exact h n ((Nat.le_succ s.n).trans ha) (hindex ▸ hn)
    rw [ih _ htail, hindex]

/-- A valid marker for a non-power must be zero. -/
private theorem zero_of_nonpower {n p : ℕ} (hm : Marker n p) (hn : ¬IsPrimePow n) : p = 0 := by
  cases hm with
  | other => rfl
  | prime hp => exact (hn hp.isPrimePow).elim
  | power he hp hk _ =>
    exact (hn ((isPrimePow_nat_iff n).mpr ⟨_, _, hp, Nat.pos_of_ne_zero hk, he.symm⟩)).elim

/-- A certified exclusion of prime powers makes the gap eligible for one cursor jump. -/
private theorem walk_skip_nonpowers {a b k : ℕ} (s : Edge) (ha : a ≤ s.n) (hb : s.n + k ≤ b)
    (hwide : 101 < b) (hu : b ≤ 1000001) (h : ∀ n, s.n ≤ n → n < s.n + k → ¬IsPrimePow n) :
    walk (gcdStep a b) k s = { s with n := s.n + k } := by
  rw [gcdStep_eq]
  apply walk_skip_zero s hwide
  intro n hlow hhigh
  have hn := h n hlow hhigh
  have hm :=
    markerAt_sound (ha.trans hlow) (hhigh.trans_le hb)
      (Nat.lt_succ_iff.mp ((hhigh.trans_le hb).trans_le hu))
  exact zero_of_nonpower hm hn

/-- Consecutive portions of the same scalar walk compose. -/
private theorem walk_append (step : Edge → Edge) (s : Edge) (m n : ℕ) :
    walk step (m + n) s = walk step n (walk step m s) := by
  induction m generalizing s with
  | zero => simp only [Nat.zero_add, walk]
  | succ m ih => simp only [Nat.succ_add, walk, ih]

/-- One certified event advances past a gap and updates just its prime-power contribution. -/
private theorem walk_to_event {a b k p : ℕ} (s : Edge) (ha : a ≤ s.n) (hb : s.n + k < b)
    (hwide : 101 < b) (hu : b ≤ 1000001) (hgap : ∀ n, s.n ≤ n → n < s.n + k → ¬IsPrimePow n)
    (hmarker : markerAt a b (s.n + k) = p) :
    walk (gcdStep a b) (k + 1) s = advance certifiedTicks { s with n := s.n + k } p := by
  rw [walk_append _ s k 1, walk_skip_nonpowers s ha hb.le hwide hu hgap, walk, walk, gcdStep_eq,
    segmentStep, ite_eq_right (Nat.not_le_of_gt hwide)]
  change advance certifiedTicks { s with n := s.n + k } (markerAt a b (s.n + k)) = _
  rw [hmarker]

/-- Consume supplied events in order and jump over the intervening cursor positions. -/
public def eventWalk (next : ℕ → ℕ → ℕ) (marker : ℕ → ℕ) (k : ℕ) (s : Edge) : Edge :=
  let d := next s.n k
  if h : d < k then
    let t := advance certifiedTicks { s with n := s.n + d } (marker (s.n + d))
    eventWalk next marker (k - (d + 1)) t
  else { s with n := s.n + k }
termination_by k
decreasing_by exact Nat.sub_lt (Nat.zero_lt_of_lt h) (Nat.succ_pos _)

/-- Each event update increments the cursor at the supplied event position. -/
private theorem advance_cursor (ticks : ℕ → ℕ × ℕ) (s : Edge) (p : ℕ) :
    (advance ticks s p).n = s.n + 1 := by
  unfold advance
  split
  · rfl
  · split <;> rfl

/-- A complete event supplier reproduces the scalar walk throughout the certified interval. -/
public theorem event_walk_eq {a b : ℕ} (next : ℕ → ℕ → ℕ) (marker : ℕ → ℕ) (hwide : 101 < b)
    (hu : b ≤ 1000001)
    (hgap : ∀ x k, a ≤ x → x + k ≤ b → ∀ i < min (next x k) k, ¬IsPrimePow (x + i))
    (hmarker : ∀ x, a ≤ x → x < b → markerAt a b x = marker x) (k : ℕ) (s : Edge) (ha : a ≤ s.n)
    (hb : s.n + k ≤ b) : eventWalk next marker k s = walk (gcdStep a b) k s := by
  induction k using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    let d := next s.n k
    by_cases hd : d < k
    · have he : d + 1 ≤ k := hd
      have hsplit : d + 1 + (k - (d + 1)) = k := Nat.add_sub_of_le he
      have hentry : a ≤ s.n + d := ha.trans (Nat.le_add_right _ _)
      have hexit : s.n + d < b := (Nat.add_lt_add_left hd s.n).trans_le hb
      have hnone : ∀ n, s.n ≤ n → n < s.n + d → ¬IsPrimePow n := by
        intro n hn hn'
        have heq : s.n + (n - s.n) = n := Nat.add_sub_of_le hn
        have hi : n - s.n < min d k := by
          rw [min_eq_left hd.le]
          apply Nat.lt_of_add_lt_add_left (n := s.n)
          rw [heq]
          exact hn'
        rw [← heq]
        exact hgap _ _ ha hb _ hi
      let t := advance certifiedTicks { s with n := s.n + d } (marker (s.n + d))
      have ht : t.n = s.n + d + 1 := advance_cursor _ _ _
      have ha' : a ≤ t.n := by
        rw [ht]
        exact hentry.trans (Nat.le_succ _)
      have hb' : t.n + (k - (d + 1)) ≤ b := by
        rw [ht, Nat.add_assoc s.n d 1, Nat.add_assoc s.n (d + 1), hsplit]
        exact hb
      have hc : walk (gcdStep a b) (d + 1) s = t :=
        walk_to_event s ha hexit hwide hu hnone (hmarker _ hentry hexit)
      calc
        eventWalk next marker k s = eventWalk next marker (k - (d + 1)) t := by
          rw [eventWalk, dite_eq_left hd]
        _ = walk (gcdStep a b) (k - (d + 1)) t :=
          ih _ (Nat.sub_lt (Nat.zero_lt_of_lt hd) (Nat.succ_pos d)) t ha' hb'
        _ = walk (gcdStep a b) k s := by rw [← hc, ← walk_append, hsplit]
    · rw [eventWalk, dite_eq_right hd]
      symm
      apply walk_skip_nonpowers s ha hb hwide hu
      intro n hn hn'
      have heq : s.n + (n - s.n) = n := Nat.add_sub_of_le hn
      have hi : n - s.n < min d k := by
        rw [min_eq_right (Nat.le_of_not_gt hd)]
        apply Nat.lt_of_add_lt_add_left (n := s.n)
        rw [heq]
        exact hn'
      rw [← heq]
      exact hgap _ _ ha hb _ hi

/-- Replay the existing cell checks with a supplied bulk traversal inside each cell. -/
public def replayWithJump (step : Edge → Edge) (jump : ℕ → Edge → Edge) (a b : ℕ) (extra : ℕ → ℕ)
    (coef : ℕ → ℕ × ℕ) : ℕ → Edge → Option Edge
  | 0, s => some s
  | count + 1, s =>
    let k := extra s.n
    let c := coef s.n
    if a ≤ s.n ∧ s.n + (k + 1) ≤ b ∧ 1 ≤ s.n ∧ 0 < c.2 ∧ c.1 ≤ 2 * c.2 then
      let f := step s
      let t := jump k f
      if cellCheck s.n t.n c.1 c.2 f.psiLo (f.psiLo - f.powerLo) t.psiHi t.powerHi then
        replayWithJump step jump a b extra coef count t
      else none
    else none

/-- Replacing the interior traversal preserves every guard and the final state. -/
private theorem replay_with_jump_eq {step : Edge → Edge} {jump : ℕ → Edge → Edge} {a b : ℕ}
    (hstep : ∀ s, (step s).n = s.n + 1)
    (hjump : ∀ k s, a ≤ s.n → s.n + k ≤ b → jump k s = walk step k s) (extra : ℕ → ℕ)
    (coef : ℕ → ℕ × ℕ) (count : ℕ) (s : Edge) :
    replayWithJump step jump a b extra coef count s = replayWith step a b extra coef count s := by
  induction count generalizing s with
  | zero => rfl
  | succ count ih =>
    rw [replayWithJump, replayWith]
    dsimp only
    split
    next h =>
      have ha : a ≤ (step s).n := hstep s ▸ h.1.trans (Nat.le_succ s.n)
      have hb : (step s).n + extra s.n ≤ b := by
        rw [hstep, Nat.add_assoc, Nat.add_comm 1]
        exact h.2.1
      rw [hjump _ _ ha hb]
      split
      · exact ih _
      · rfl
    next => rfl

private theorem gcd_step_cursor (a b : ℕ) (s : Edge) : (gcdStep a b s).n = s.n + 1 := by
  rw [gcdStep_eq, segmentStep]
  exact advance_cursor _ s _

/-- A certified bulk traversal gives the same high-range bounds with the existing cell guards. -/
public theorem high_batch_of_jump {s t : Edge} (lo : 3500 ≤ s.n) (hi : t.n ≤ 1000000)
    (extra : ℕ → ℕ) (count : ℕ) (jump : ℕ → Edge → Edge)
    (hjump : ∀ k e, s.n ≤ e.n → e.n + k ≤ t.n → jump k e = walk (gcdStep s.n t.n) k e)
    (check :
      replayWithJump (gcdStep s.n t.n) jump s.n t.n extra (fun _ ↦ (4, 5)) count s = some t) :
    Segment Valid highEstimate s t := by
  rw [replay_with_jump_eq (gcd_step_cursor s.n t.n) hjump] at check
  exact gcd_batch lo hi extra count check

end PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint
