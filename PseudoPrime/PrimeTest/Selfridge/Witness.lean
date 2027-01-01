/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.Selfridge.Candidates

/-!
# Selfridge witness interfaces for PrimeTest

These lemmas separate the production of a stopping witness from the
minimization of its stopping set.
-/

@[expose] public section

namespace PseudoPrime.PrimeTest

/-- Every member of a candidate predicate is odd. -/
def CandidateOdd (C : ℕ → Prop) : Prop :=
  ∀ ⦃i : ℕ⦄, C i → Odd i

/-- Classical Selfridge candidates are odd. -/
theorem isClassicalCandidate_odd : CandidateOdd isClassicalCandidate := by
  intro i hi
  exact hi.2

end PseudoPrime.PrimeTest
