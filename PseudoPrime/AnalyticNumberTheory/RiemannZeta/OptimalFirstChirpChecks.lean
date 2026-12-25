/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstStartTest
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstStarts1000
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstStarts2000
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstStarts3000
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstStarts3500
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstStartTest

/-! # All initial checks for the transform from 21 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- All 3500 starting amplitudes, rotations and residuals pass the rational
checks at origin 21 and spacing 1/2562. Combine the verified prefixes. -/
theorem first_chirp_checks :
    ∀ i : Fin 3500,
      seedColumnCheck (optimalCenter i.val) 21 (1 / (2562 : ℕ)) (startColumn (firstChirpData i))
          (startStep (firstChirpData i)) =
        true := by
  have h0 := phase_prefix_zero firstStartTest
  have h1000 := first_starts_1000 h0
  have h2000 := first_starts_2000 h1000
  have h3000 := first_starts_3000 h2000
  have h3500 := first_starts_3500 h3000
  exact
    start_checks_of_prefix (r := fun i ↦ optimalCenter i.val) (data := firstChirpData) (a := 21)
      (h := 1 / (2562 : ℕ)) h3500

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
