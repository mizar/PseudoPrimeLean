/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdStartTest
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdStarts1000
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdStarts2000
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdStarts3000
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdStarts3500
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdStartTest

/-! # All initial checks for the transform from 700 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- All 3500 starting amplitudes, rotations and residuals pass the rational
checks at origin 700 and spacing 1/2842. Combine the verified prefixes. -/
theorem third_chirp_checks :
    ∀ i : Fin 3500,
      seedColumnCheck (optimalCenter i.val) 700 (1 / (2842 : ℕ)) (startColumn (thirdChirpData i))
          (startStep (thirdChirpData i)) =
        true := by
  have h0 := phase_prefix_zero thirdStartTest
  have h1000 := third_starts_1000 h0
  have h2000 := third_starts_2000 h1000
  have h3000 := third_starts_3000 h2000
  have h3500 := third_starts_3500 h3000
  exact
    start_checks_of_prefix (r := fun i ↦ optimalCenter i.val) (data := thirdChirpData) (a := 700)
      (h := 1 / (2842 : ℕ)) h3500

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
