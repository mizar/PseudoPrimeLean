/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandBox
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandRoot25
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow25

/-! # Certified divided differences for row 25 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Integer enclosures for the squared root, three divided differences
and inverse slope of row 25. The third enclosure is uniform on [0,1]. -/
def bandBox25 : BandBox :=
  ⟨⟨4720216516936983565418580531229615446210, 4720216516936983565418580531229615446211⟩,
   ⟨-580688254882986318067955175280087291923, -580688254882986318067955175280087291916⟩,
   ⟨767639550021295835270710039659818856418, 767639550021295835270710039659818856434⟩,
   ⟨-482707745995155318647665563090998955149, -328296501049339170507894561473675662103⟩,
   ⟨-172209441398381410007139398488736607539980, -172209441398381410007139398488736607537903⟩⟩

private theorem box_check :
    bandBox25.check lowRow25 bandLeft25 bandRight25 := by
  decide +kernel

/-- The bracket alone suffices for the coefficient enclosures on
row 25. The kernel evaluates the 36 simultaneous Horner steps. -/
theorem band_box_25 {a : ℝ} (ha : a ∈ Set.Icc (bandLeft25 : ℝ) (bandRight25 : ℝ)) :
    bandBox25.Valid lowRow25 (a ^ 2) := by
  apply BandBox.valid _ box_check ha
  unfold ShortRow.Paired
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
