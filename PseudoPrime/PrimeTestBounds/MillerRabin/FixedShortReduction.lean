/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTransition
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortHigh

/-! # Reduction of the corrected cutoff to the three finite comparisons -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For odd composites under GRH it suffices to verify three closed intervals.
Only the first comparison is needed for nonuniform inputs. The other cases
use the affine radii, compressed prefix coefficients and the constant bounds. -/
theorem fixedShort_witness_of_ranges {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (low :
      24.5 ≤ Real.log n →
        Real.log n ≤ 645.606 → HasRejectingPrime n (fixedShortCutoff (Real.log n)))
    (mid :
      UniformKorseltTriple n →
        727.75 ≤ Real.log n →
        Real.log n ≤ 6000 → HasRejectingPrime n (fixedShortCutoff (Real.log n)))
    (late :
      UniformKorseltTriple n →
        8000 ≤ Real.log n →
        Real.log n ≤ 11000 → HasRejectingPrime n (fixedShortCutoff (Real.log n))) :
    HasRejectingPrime n (fixedShortCutoff (Real.log n)) := by
  rcases le_total (Real.log n) 24.5 with h | ha
  · exact fixedShort_to_245 hn ho hc hg h
  rcases le_total (Real.log n) 645.606 with h | hb
  · exact low ha h
  rcases le_total (Real.log n) 727.75 with h | hd
  · exact fixedShort_transition hn ho hc hg hb h
  by_cases hu : UniformKorseltTriple n
  · rcases le_total (Real.log n) 6000 with h | he
    · exact mid hu hd h
    rcases le_total (Real.log n) 8000 with h | hf
    · exact fixedShort_6000_8000 hn ho hc hg he h
    rcases le_total (Real.log n) 11000 with h | h
    · exact late hu hf h
    exact fixedShort_from_11000 hn ho hc hg h
  exact fixedShort_nonuniform hn ho hc hg hu hb

/-- The corrected cutoff gives an unconditional-in-height test under GRH
once the low comparison and the two remaining uniform ranges are supplied.
Apply the witness reduction to composites and log-square acceptance to primes. -/
theorem fixedShort_criterion_of_ranges {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (low :
      ¬n.Prime →
        24.5 ≤ Real.log n →
        Real.log n ≤ 645.606 → HasRejectingPrime n (fixedShortCutoff (Real.log n)))
    (mid :
      ¬n.Prime →
        UniformKorseltTriple n →
        727.75 ≤ Real.log n →
        Real.log n ≤ 6000 → HasRejectingPrime n (fixedShortCutoff (Real.log n)))
    (late :
      ¬n.Prime →
        UniformKorseltTriple n →
        8000 ≤ Real.log n →
        Real.log n ≤ 11000 → HasRejectingPrime n (fixedShortCutoff (Real.log n))) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ fixedShortCutoff (Real.log n) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  exact
    fixedShort_criterion_of_witness hn ho fun hc ↦
      fixedShort_witness_of_ranges hn ho hc hg (low hc) (mid hc) (late hc)

end PseudoPrime.PrimeTestBounds.MillerRabin
