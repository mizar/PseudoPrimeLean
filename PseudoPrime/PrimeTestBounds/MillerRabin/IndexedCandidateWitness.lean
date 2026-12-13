/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CountCandidateLogCheck
public import PseudoPrime.PrimeTestBounds.MillerRabin.IndexedPrimeSupplies

/-! # Indexed repeated-product candidate checks -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check a candidate's logarithm bounds and its membership in the indexed prime supply
table. The Boolean also checks that the prime cutoff exceeds one. -/
def CountRow.indexedCheck (d : CountRow) : Bool :=
  d.check &&
    decide (1 < d.candidate.bound ∧ (d.candidate.bound, d.candidate.count) ∈ indexedSupplies)

/-- A successful indexed candidate check supplies the prime count and logarithm check.
The prime index table provides the count independently of the candidate's degree. -/
theorem CountRow.indexed_sound (d : CountRow) (h : d.indexedCheck = true) : d.Valid := by
  have hc := Bool.and_eq_true_iff.mp h
  have hi : 1 < d.candidate.bound ∧ (d.candidate.bound, d.candidate.count) ∈ indexedSupplies :=
    of_decide_eq_true hc.2
  exact ⟨hc.1, hi.1, indexedSupplies_sound _ hi.2⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
