/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformKorseltTriple
public import PseudoPrime.PrimeTest.MillerRabin.Decomposition
public import PseudoPrime.AnalyticNumberTheory.GRH.Definition
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNonuniform200
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterJointPrimitive
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterSmallInputs
public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime

/-! # Nonuniform quarter-square bounds -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, every nonuniform odd composite with logarithm at least 8 admits a
rejecting prime at most one quarter of the logarithm squared. The bounds below
and above 200 supply the two cases independently. -/
theorem quarter_nonuniform_log8 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hu : ¬UniformKorseltTriple n) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : (8 : ℝ) ≤ Real.log n) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) ≤ (1 / 4 : ℝ) * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  by_cases hU : Real.log n ≤ 200
  · exact quarter_nonuniform_8_200 hn ho hc hu hGRH hL hU
  · exact quarter_nonuniform_high hn ho hc hu hGRH (le_of_not_ge hU)

/-- Under GRH, non-UKT odd composites have a rejecting prime base at most
the larger of two and the quarter-square cutoff. The finite small-input
check joins the non-UKT half-line without an upper logarithmic restriction. -/
theorem quarter_nonuniform_witness {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hu : ¬UniformKorseltTriple n) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    HasRejectingPrime n (max 2 ((1 / 4 : ℝ) * Real.log n ^ 2)) := by
  by_cases h8 : Real.log n ≤ 8
  · exact quarter_witness_log_le_eight hn ho hc h8
  exact HasRejectingPrime.mono (quarter_nonuniform_log8 hn ho hc hu hGRH (le_of_not_ge h8))
    (le_max_right _ _)

/-- Under GRH, a quarter-square witness for the UKT case suffices to cover an
odd composite greater than one. The complementary case uses the unrestricted
non-UKT witness theorem. -/
theorem quarter_witness_of_ukt {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hukt : UniformKorseltTriple n →
      HasRejectingPrime n (max 2 ((1 / 4 : ℝ) * Real.log n ^ 2))) :
    HasRejectingPrime n (max 2 ((1 / 4 : ℝ) * Real.log n ^ 2)) := by
  by_cases hu : UniformKorseltTriple n
  · exact hukt hu
  · exact quarter_nonuniform_witness hn ho hc hu hGRH

end PseudoPrime.PrimeTestBounds.MillerRabin
