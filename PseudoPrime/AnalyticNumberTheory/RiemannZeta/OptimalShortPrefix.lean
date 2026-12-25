/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortRow
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortJoin
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat128
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat256
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat384
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat512

/-! # The first 512 certified zeros from four independent intervals -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Join the first four certificates in pairs and extend the empty prefix.
This supplies all 480 boxes for the low and last bands as well as the
first 512 boxes of the larger intervals. -/
theorem short_prefix_512 : CertifiedCenters 512 := by
  have h : shortBatch 0 512 = true :=
    short_batch_join (j := 256) (k := 256)
      (short_batch_join (k := 128) flat_through_128 flat_through_256)
      (short_batch_join (k := 128) flat_through_384 flat_through_512)
  exact short_batch_extend h fun i hi => (Nat.not_lt_zero i hi).elim

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
