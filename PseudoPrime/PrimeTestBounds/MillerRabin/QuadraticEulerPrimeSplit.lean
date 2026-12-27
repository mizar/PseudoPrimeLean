/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Gamma.FiniteEulerIntervals

/-! # Separate prime and composite-prime-power Euler contributions -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Fast-decision prime lists on any natural interval represent the exact
mathematical prime finset. Membership and decision soundness transfer the
computed list without evaluating the default slow decision. This bridges
each certified prime block to the actual weighted finite sum. -/
theorem fast_prime_list_finset (start len : ℕ) :
    ((List.range' start len).filter (fun n ↦ @decide n.Prime (Nat.decidablePrime' n))).toFinset =
      (Finset.Ico start (start + len)).filter Nat.Prime := by
  ext n
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1, decide_eq_true_eq,
    Finset.mem_filter, Finset.mem_Ico]

end PseudoPrime.PrimeTestBounds.MillerRabin
