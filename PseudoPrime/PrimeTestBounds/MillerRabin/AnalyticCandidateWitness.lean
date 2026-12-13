/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CountCandidateLogCheck
public import PseudoPrime.PrimeTestBounds.MillerRabin.AnalyticPrimeSupplyData

/-! # Analytic repeated-product candidate checks -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check a candidate's logarithms, cutoff and membership in the analytic prime supply
table. Membership is determined by the square cutoff and count, independently of degree. -/
def CountRow.analyticCheck (d : CountRow) : Bool :=
  d.check && decide (1 < d.candidate.bound) &&
    analyticSupplies.any
      (fun s ↦ decide (s.root ^ 2 = d.candidate.bound ∧ s.count = d.candidate.count))

/-- Under RH, a successful analytic candidate check gives its prime supply and checked
logarithms. Locate the matching supply in the certified table and transfer its count. -/
theorem CountRow.analytic_sound (hRH : RiemannHypothesis) (d : CountRow)
    (h : d.analyticCheck = true) : d.Valid := by
  have hparts := Bool.and_eq_true_iff.mp h
  have hleft := Bool.and_eq_true_iff.mp hparts.1
  have hB : 1 < d.candidate.bound := of_decide_eq_true hleft.2
  obtain ⟨s, hs, heq⟩ := List.any_eq_true.mp hparts.2
  have hs' : s.root ^ 2 = d.candidate.bound ∧ s.count = d.candidate.count := of_decide_eq_true heq
  have hpi := analyticSupplies_sound hRH s hs
  rw [hs'.1, hs'.2] at hpi
  exact ⟨hleft.1, hB, hpi⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
