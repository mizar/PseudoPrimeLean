/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat640
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat704
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat768
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat832
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat896
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat960
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat1024
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat576
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortPrefix

/-! # Endpoint certificates through center 1024 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The next 64 rows extend the verified prefix through center 576. -/
theorem short_prefix_576 : CertifiedCenters 576 := by
  exact short_batch_extend flat_through_576 short_prefix_512

/-- Combine seven independent checks covering centers 577 through 1024. -/
theorem flat_577_to_1024 : shortBatch 576 448 = true := by
  have a := short_batch_join (k := 64) flat_through_640 flat_through_704
  have b := short_batch_join (k := 64) flat_through_768 flat_through_832
  have c := short_batch_join (k := 64) flat_through_896 flat_through_960
  exact
    short_batch_join (k := 192) (short_batch_join (k := 128) a b)
      (short_batch_join (k := 64) c flat_through_1024)

/-- Extend the certified prefix by the 448 newly checked pairs of endpoints. -/
theorem short_prefix_1024 : CertifiedCenters 1024 := by
  exact short_batch_extend flat_577_to_1024 short_prefix_576

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
