/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastStartTest
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastStarts480
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastStartTest

/-! # All initial checks for the transform from 1600 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- All 480 starting amplitudes, rotations and residuals pass the rational
checks at origin 1600 and spacing 1/504. Combine the verified prefixes. -/
theorem last_chirp_checks :
    ∀ i : Fin 480,
      seedColumnCheck (optimalCenter i.val) 1600 (1 / (504 : ℕ)) (startColumn (lastChirpData i))
          (startStep (lastChirpData i)) =
        true := by
  have h0 := phase_prefix_zero lastStartTest
  have h480 := last_starts_480 h0
  exact
    start_checks_of_prefix (r := fun i ↦ optimalCenter i.val) (data := lastChirpData) (a := 1600)
      (h := 1 / (504 : ℕ)) h480

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
