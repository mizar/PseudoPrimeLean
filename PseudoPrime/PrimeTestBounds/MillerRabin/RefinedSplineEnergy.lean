/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineEnergyBlock10
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples

/-! # Exact fixed energy of the refined Miller–Rabin spline -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Exact integer energy of all 289,279 interior samples. The previous
height is shared between successive verified blocks. -/
public theorem refined_spline_energy_sum :
    (∑ i ∈ Finset.range 289279, (2 * refinedSplineSample (i + 1) ^ 2 +
      refinedSplineSample (i + 1) * refinedSplineSample (i + 2))) =
        65623488297146577903834475870882086 := by
  have h := congrArg Prod.fst (refined_energy_block_eq 1 289279)
  rw [refined_spline_first_sample, refined_energy_through_70] at h
  simpa only [Nat.add_comm 1, Nat.add_assoc] using h.symm

end PseudoPrime.PrimeTestBounds.MillerRabin
