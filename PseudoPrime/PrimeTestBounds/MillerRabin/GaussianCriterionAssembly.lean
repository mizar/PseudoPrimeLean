/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianBridgeAffine
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianCompressedCutoff
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianUniformCells
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCriterion
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNonuniformLog8
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUniformTo663
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianCompressedCutoff

/-! # Assembly of the Gaussian Miller–Rabin criterion -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, join the Gaussian witness ranges for an odd uniform Korselt
triple above log 663. The compressed prefix is supplied under GRH. Each tail uses its own cutoff,
which is then bounded by the target Gaussian cutoff. -/
theorem uniform_gaussian_witness_of_cutoff {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hL : 663 ≤ Real.log n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hbridge :
      UniformKorseltTriple n →
        9055 / 4 ≤ Real.log n →
        Real.log n ≤ 8000 → HasRejectingPrime n (gaussianBridgeScale (Real.log n) ^ 2))
    (htail :
      UniformKorseltTriple n →
        8000 ≤ Real.log n → HasRejectingPrime n (gaussianWitnessCutoff (Real.log n))) :
    HasRejectingPrime n (gaussianWitnessCutoff (Real.log n)) := by
  by_cases hLow : Real.log n ≤ 2657 / 4
  · exact gaussian_k137_witness hn ho hu hGRH ⟨hL, hLow⟩
  by_cases hHigh : Real.log n ≤ 9055 / 4
  · exact
      uniform_gaussian_cells hn ho hu hGRH (lt_of_not_ge hLow) hHigh
        (fun i hi ↦ gaussian_compressed_cutoff i hi.le)
  by_cases hb : Real.log n ≤ 8000
  · have ha := le_of_not_ge hHigh
    exact (hbridge hu ha hb).mono (gaussian_bridge_bound ha le_rfl)
  have ha := le_of_not_ge hb
  exact htail hu ha

end PseudoPrime.PrimeTestBounds.MillerRabin
