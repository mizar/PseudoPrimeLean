/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandRotation
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandRoot25
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandRoot34

/-! # Certified rotations for the two exceptional rows -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Outward integer bounds for the hundredth step on row 25. -/
def bandPhase25 : BandPhase :=
  ⟨⟨9999763990102503522097606237929340145834, 9999763990102503522097606237929340145835⟩,
   ⟨99999213299103878746627214116209615023, 99999213299103878746627214116209615024⟩⟩

/-- Both rotation coefficients on row 25 are certified by rational
comparisons with the degree 15 and 17 sine polynomials. -/
theorem band_phase_25 : bandPhase25.check bandLeft25 bandRight25 := by
  decide +kernel

/-- Outward integer bounds for the hundredth step on row 34. -/
def bandPhase34 : BandPhase :=
  ⟨⟨9999801366586644416815985394167630788133, 9999801366586644416815985394167630788134⟩,
   ⟨99999337887745360956037673880833333557, 99999337887745360956037673880833333558⟩⟩

/-- Both rotation coefficients on row 34 are certified by rational
comparisons with the degree 15 and 17 sine polynomials. -/
theorem band_phase_34 : bandPhase34.check bandLeft34 bandRight34 := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
