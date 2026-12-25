/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthChirpData
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpData
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenters

/-! # Checking the starting records at 1200 against the shared centers -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Check a column against its existing rational center at spacing 1/1146. -/
def fourthStartTest : ℕ → Bool :=
  startTest (fun i ↦ optimalCenter i.val) 1200 (1 / (1146 : ℕ)) fourthChirpData

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
