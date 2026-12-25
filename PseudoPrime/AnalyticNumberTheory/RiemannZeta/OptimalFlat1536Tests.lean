/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat1088
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat1152
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat1216
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat1280
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat1344
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat1408
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat1472
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat1536
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat1024Tests

/-! # Endpoint certificates through center 1536 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Join the eight independent intervals covering centers 1025 through 1536. -/
theorem flat_1025_to_1536 : shortBatch 1024 512 = true := by
  have a := short_batch_join (k := 64) flat_through_1088 flat_through_1152
  have b := short_batch_join (k := 64) flat_through_1216 flat_through_1280
  have c := short_batch_join (k := 64) flat_through_1344 flat_through_1408
  have d := short_batch_join (k := 64) flat_through_1472 flat_through_1536
  exact
    short_batch_join (k := 256) (short_batch_join (k := 128) a b) (short_batch_join (k := 128) c d)

/-- Extend the certified prefix by 512 pairs of endpoints. -/
theorem short_prefix_1536 : CertifiedCenters 1536 := by
  exact short_batch_extend flat_1025_to_1536 short_prefix_1024

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
