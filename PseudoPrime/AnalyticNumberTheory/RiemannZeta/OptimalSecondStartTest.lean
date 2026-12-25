/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondChirpData
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpData
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenters

/-! # Checking the starting records at 200 against the shared centers -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Check a column against its existing rational center at spacing 1/3809. -/
def secondStartTest : ℕ → Bool :=
  startTest (fun i ↦ optimalCenter i.val) 200 (1 / (3809 : ℕ)) secondChirpData

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
