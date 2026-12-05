/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples

/-! # First block certificate for the refined spline energy -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Replay the integer block claims on grid indices 1 through 4096. -/
public theorem refined_energy_group_0 :
    refinedEnergyBlock 1 754651876 4096 =
      (39975183778725157744268, -2286904886) := by
  exact checked_refined_energy_eq
    [(512, 17063315382261879502764, 3082586592),
     (512, 7074696793207114380693, -186269327),
     (512, 3934378088590232342861, -1871491819),
     (512, 2128187919608013794660, 1752272),
     (512, 1158947843637244590595, 1307520372),
     (512, 2676827595894503564917, 922602245),
     (512, 460750228914868686097, -890774742),
     (512, 5478079926611300881681, -2286904886)]
    1 _ 754651876 _ _ (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
