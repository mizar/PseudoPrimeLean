/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSupply449
public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiWeightedCoefficient
public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalEvenNumerics
import PseudoPrime.PrimeTestBounds.MillerRabin.PairSmallWitness
public import PseudoPrime.Analysis.LogTaylorBounds

/-! # Scaled semiprime cells from checked counts and local corrections -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The scale-ten count, finite logarithm, and local shift certify a closed
semiprime cell. The factor cutoff also bounds each prime in the count supply. -/
public theorem BoundOn.semi449_cell {c a b D : ℚ} {B next H C j : ℕ} {r δ : ℝ} (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hB : (B : ℝ) ≤ (c : ℝ) * (a : ℝ) ^ 2) (hend : (b : ℝ) ≤ r + δ + (D : ℝ))
    (hbudget : Real.log 2 + (H : ℝ) / 10 ≤ r + δ)
    (hcount : (weightedPrimeFamily (semiLabels449 B).toFinset semiWeight449 H).card = C)
    (hlog : Analysis.rationalLogIntervalCheck ((2 * C : ℕ) : ℚ) j 24 D 22 = true)
    (hpositive : ∀ q ∈ semiLabels449 B, 1 ≤ semiWeight449 q) (hr : 8 ≤ r)
    (hδ : δ < LLS.PaperStatements.fullEndpointEvenGapCorrection r) (hnext : r ^ 2 < (next : ℝ))
    (hprimes : ∀ p : Fin next, p.val.Prime → p.val ≤ B) : BoundOn SemiFactors c a b := by
  have hD :
    (D : ℝ) ≤
      Real.log
        ((2 * (weightedPrimeFamily (semiLabels449 B).toFinset semiWeight449 H).card : ℕ) : ℝ) := by
    rw [hcount]
    simpa only [Rat.cast_natCast] using (Analysis.rationalLogIntervalCheck_sound hlog).1
  exact
    BoundOn.semi_weighted (semiLabels449 B).toFinset semiWeight449 ha hc hB hend (by norm_num only)
      (fun q hq ↦ hpositive q (List.mem_toFinset.mp hq))
      (fun _ hq ↦ (semi_supply449 (List.mem_toFinset.mp hq)).1)
      (fun _ hq ↦ (semi_supply449 (List.mem_toFinset.mp hq)).2.1)
      (fun _ hq ↦ (semi_supply449 (List.mem_toFinset.mp hq)).2.2) hbudget hD
      (fun hn ho hp hq hpq he hg hl ↦
        semiprime_shift_cutoff hn ho hp hq hpq he hg hr hδ hl hnext hprimes)

end PseudoPrime.PrimeTestBounds.MillerRabin
