/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Data.List.Range

/-! # Combining consecutive ranges of verified phase checks -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Certify each index below n for the supplied Boolean predicate. Splitting
the range allows separate kernel reductions with bounded memory. -/
def PhasePrefix (p : ℕ → Bool) (n : ℕ) : Prop :=
  ∀ k < n, p k = true

/-- Start a range without performing any checks. -/
theorem phase_prefix_zero (p : ℕ → Bool) : PhasePrefix p 0 := by
  exact fun _ hk ↦ (Nat.not_lt_zero _ hk).elim

/-- Extend a prefix by w consecutive tests, starting exactly where the
previous checks ended. The new group needs just one kernel reduction. -/
theorem phase_prefix_group {p : ℕ → Bool} {n w : ℕ} (h : PhasePrefix p n)
    (ht : (List.range w).all (fun i ↦ p (n + i)) = true) : PhasePrefix p (n + w) := by
  intro k hk
  rcases Nat.lt_or_ge k n with hl | hl
  · exact h k hl
  · have he : k - n < w :=
      Nat.lt_of_add_lt_add_left ((Nat.add_sub_of_le hl).symm ▸ hk : n + (k - n) < n + w)
    simpa only [Nat.add_sub_of_le hl] using List.all_eq_true.mp ht _ (List.mem_range.mpr he)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
