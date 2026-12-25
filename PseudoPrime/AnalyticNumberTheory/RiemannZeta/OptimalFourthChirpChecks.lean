/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthStartTest
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthStarts1000
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthStarts1335
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthStartTest

/-! # All initial checks for the transform from 1200 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- All 1335 starting amplitudes, rotations and residuals pass the rational
checks at origin 1200 and spacing 1/1146. Combine the verified prefixes. -/
theorem fourth_chirp_checks :
    ∀ i : Fin 1335,
      seedColumnCheck (optimalCenter i.val) 1200 (1 / (1146 : ℕ)) (startColumn (fourthChirpData i))
          (startStep (fourthChirpData i)) =
        true := by
  have h0 := phase_prefix_zero fourthStartTest
  have h1000 := fourth_starts_1000 h0
  have h1335 := fourth_starts_1335 h1000
  exact
    start_checks_of_prefix (r := fun i ↦ optimalCenter i.val) (data := fourthChirpData) (a := 1200)
      (h := 1 / (1146 : ℕ)) h1335

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
