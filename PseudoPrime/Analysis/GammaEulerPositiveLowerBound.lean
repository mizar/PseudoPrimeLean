/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev

/-! # Splitting finite prefixes at a natural cutoff -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Input: ordered natural endpoints and a real-valued sequence. Claim: its
prefix splits over the two adjacent intervals. Use disjoint interval union.
Role: share the exact split for the Euler prefix and Chebyshev psi. -/
theorem gamma_prefix_split {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Ioc 0 b, f n) = (∑ n ∈ Finset.Ioc 0 a, f n) + ∑ n ∈ Finset.Ioc a b, f n := by
  have hd : Disjoint (Finset.Ioc 0 a) (Finset.Ioc a b) := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    exact (not_lt_of_ge (Finset.mem_Ioc.mp hn).2) (Finset.mem_Ioc.mp hm).1
  rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) hab, Finset.sum_union hd]

end PseudoPrime.Analysis
