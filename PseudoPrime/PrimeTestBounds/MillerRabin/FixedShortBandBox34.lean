/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandBox
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandRoot34
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow34

/-! # Certified divided differences for row 34 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Integer enclosures for the squared root, three divided differences
and inverse slope of row 34. The third enclosure is uniform on [0,1]. -/
def bandBox34 : BandBox :=
  ⟨⟨3972681418925627911381073602046551673012, 3972681418925627911381073602046551673013⟩,
   ⟨-754078668711358663749001906490573860552, -754078668711358663749001906490573860547⟩,
   ⟨1090266493528837573758271318897225848596, 1090266493528837573758271318897225848608⟩,
   ⟨-734883814928903399937848301919444720920, -480989757334105738908212881184214088239⟩,
   ⟨-132612158584050002688551663629664844661668, -132612158584050002688551663629664844660788⟩⟩

private theorem box_check :
    bandBox34.check lowRow34 bandLeft34 bandRight34 := by
  decide +kernel

/-- The bracket alone suffices for the coefficient enclosures on
row 34. The kernel evaluates the 36 simultaneous Horner steps. -/
theorem band_box_34 {a : ℝ} (ha : a ∈ Set.Icc (bandLeft34 : ℝ) (bandRight34 : ℝ)) :
    bandBox34.Valid lowRow34 (a ^ 2) := by
  apply BandBox.valid _ box_check ha
  unfold ShortRow.Paired
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
