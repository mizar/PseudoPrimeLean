/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastChirpData
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpData
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenters

/-! # Checking the starting records at 1600 against the shared centers -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Check a column against its existing rational center at spacing 1/504. -/
def lastStartTest : ℕ → Bool :=
  startTest (fun i ↦ optimalCenter i.val) 1600 (1 / (504 : ℕ)) lastChirpData

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
