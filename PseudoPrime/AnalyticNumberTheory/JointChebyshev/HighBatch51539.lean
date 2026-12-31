/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.JointSharpTypes
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.EventReplay
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.PackedEventReplay
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.JointSharpReplay
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.JointPackedMask
import Mathlib.Tactic.NormNum

/-! # Packed joint certificate on [51539, 56539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 11 cells on [51539, 53170). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart51539 :
    Segment Valid (sharpEstimate 0)
      ⟨51539, 51522757957835874, 51523239117218398, 262975175719775, 262977893348012⟩
      ⟨53170, 53158044312134108, 53158536545701607, 268408897695290, 268411624941880⟩ := by
  apply
    sharp_batch (w := 816) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x962849b294912a47c2308d2088c 11
  decide +kernel

/-- Check 12 cells on [53170, 54943). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart53170 :
    Segment Valid (sharpEstimate 0)
      ⟨53170, 53158044312134108, 53158536545701607, 268408897695290, 268411624941880⟩
      ⟨54943, 54918030938722648, 54918531103852982, 273859936122240, 273862672658375⟩ := by
  apply
    sharp_batch (w := 886) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x260a22348d208a225c781c89829ca9 12
  decide +kernel

/-- Check 12 cells on [54943, 56539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart54943 :
    Segment Valid (sharpEstimate 0)
      ⟨54943, 54918030938722648, 54918531103852982, 273859936122240, 273862672658375⟩
      ⟨56539, 56557371116941355, 56557880493476111, 273859936122240, 273862672658375⟩ := by
  apply
    sharp_batch (w := 798) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x23898230831ac581d88f28ca325c56 12
  decide +kernel

/-- Replay 35 packed cells from the specified valid prefix at 51539.
Join the checked segments at their common edges to obtain the exit at 56539. -/
public theorem sharpBatch51539 :
    Segment Valid (sharpEstimate 0)
      ⟨51539, 51522757957835874, 51523239117218398, 262975175719775, 262977893348012⟩
      ⟨56539, 56557371116941355, 56557880493476111, 273859936122240, 273862672658375⟩ := by
  exact segment_comp sharpPart51539 (segment_comp sharpPart53170 sharpPart54943)

/-- Weaken the sharp segment on [51539, 56539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch51539 :
    Segment Valid highEstimate
      ⟨51539, 51522757957835874, 51523239117218398, 262975175719775, 262977893348012⟩
      ⟨56539, 56557371116941355, 56557880493476111, 273859936122240, 273862672658375⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch51539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
