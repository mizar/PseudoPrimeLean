/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.SignedWalk

/-! # Checkpointed signed Chebyshev walks -/

namespace PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint

/-- Run the signed checks and check the final cursor in the same traversal. -/
@[expose]
public def signedWalkEnd (step : Edge → Edge) (lower : ℕ → ℤ) (finish : Edge → Bool) :
    ℕ → Edge → Bool
  | 0, s => finish s
  | k + 1, s =>
    decide (lower s.n + (scale : ℤ) * s.n ≤ (s.psiLo : ℤ)) &&
      signedWalkEnd step lower finish k (step s)

/-- A successful endpoint check certifies both the floors and the terminal state. -/
private theorem signed_walk_end_eq (step lower finish) (k : ℕ) (s : Edge) :
    signedWalkEnd step lower finish k s =
      (signedWalk step lower k s && finish (walk step k s)) := by
  induction k generalizing s with
  | zero => simp only [signedWalkEnd, signedWalk, walk, Bool.true_and]
  | succ k ih => simp only [signedWalkEnd, signedWalk, walk, ih, Bool.and_assoc]

/-- Signed walk checks compose over consecutive portions of the same walk. -/
public theorem signed_walk_append (step lower) (m n : ℕ) (s : Edge) :
    signedWalk step lower (m + n) s =
      (signedWalk step lower m s && signedWalk step lower n (walk step m s)) := by
  induction m generalizing s with
  | zero => simp only [Nat.zero_add, signedWalk, walk, Bool.true_and]
  | succ m ih => simp only [Nat.succ_add, signedWalk, walk, ih, Bool.and_assoc]

/-- Certify a longer signed walk from a checked endpoint and the next signed walk. -/
public theorem signed_walk_join_end [DecidableEq Edge] (step : Edge → Edge) (lower : ℕ → ℤ)
    {s t : Edge} {m n : ℕ}
    (h : signedWalkEnd step lower (fun atEnd ↦ decide (atEnd = t)) m s = true)
    (ht : signedWalk step lower n t = true) : signedWalk step lower (m + n) s = true := by
  rw [signed_walk_end_eq, Bool.and_eq_true] at h
  rw [signed_walk_append, (of_decide_eq_true h.2 : walk step m s = t), h.1, ht]
  rfl

end PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint
