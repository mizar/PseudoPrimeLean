/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondStartTest
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondStarts1000
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondStarts2000
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondStarts3000
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondStarts4000
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondStarts5000
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondStarts5500
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondStartTest

/-! # All initial checks for the transform from 200 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- All 5500 starting amplitudes, rotations and residuals pass the rational
checks at origin 200 and spacing 1/3809. Combine the verified prefixes. -/
theorem second_chirp_checks :
    ∀ i : Fin 5500,
      seedColumnCheck (optimalCenter i.val) 200 (1 / (3809 : ℕ)) (startColumn (secondChirpData i))
          (startStep (secondChirpData i)) =
        true := by
  have h0 := phase_prefix_zero secondStartTest
  have h1000 := second_starts_1000 h0
  have h2000 := second_starts_2000 h1000
  have h3000 := second_starts_3000 h2000
  have h4000 := second_starts_4000 h3000
  have h5000 := second_starts_5000 h4000
  have h5500 := second_starts_5500 h5000
  exact
    start_checks_of_prefix (r := fun i ↦ optimalCenter i.val) (data := secondChirpData) (a := 200)
      (h := 1 / (3809 : ℕ)) h5500

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
