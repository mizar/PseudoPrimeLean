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

/-! # Packed joint certificate on [71539, 76539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 9 cells on [71539, 73120). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart71539 :
    Segment Valid (sharpEstimate 0)
      ⟨71539, 71527462009707256, 71528092128377610, 306973203214881, 306976483863075⟩
      ⟨73120, 73133087782440381, 73133730879129534, 312567912361636, 312571372360162⟩ := by
  apply
    sharp_batch (w := 791) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0xb229ca82b0bf2f09c2d4ab 9
  decide +kernel

/-- Check 10 cells on [73120, 74814). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart73120 :
    Segment Valid (sharpEstimate 0)
      ⟨73120, 73133087782440381, 73133730879129534, 312567912361636, 312571372360162⟩
      ⟨74814, 74798019274296281, 74798682710118430, 318170025089659, 318173836614825⟩ := by
  apply
    sharp_batch (w := 847) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x33491288a72a09c214a82ccc9 10
  decide +kernel

/-- Check 10 cells on [74814, 76539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart74814 :
    Segment Valid (sharpEstimate 0)
      ⟨74814, 74798019274296281, 74798682710118430, 318170025089659, 318173836614825⟩
      ⟨76539, 76516825709496550, 76517511241989268, 318170025089659, 318173836614825⟩ := by
  apply
    sharp_batch (w := 862) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x2ccbe298b32a4b3324bf2f847 10
  decide +kernel

/-- Replay 29 packed cells from the specified valid prefix at 71539.
Join the checked segments at their common edges to obtain the exit at 76539. -/
public theorem sharpBatch71539 :
    Segment Valid (sharpEstimate 0)
      ⟨71539, 71527462009707256, 71528092128377610, 306973203214881, 306976483863075⟩
      ⟨76539, 76516825709496550, 76517511241989268, 318170025089659, 318173836614825⟩ := by
  exact segment_comp sharpPart71539 (segment_comp sharpPart73120 sharpPart74814)

/-- Weaken the sharp segment on [71539, 76539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch71539 :
    Segment Valid highEstimate
      ⟨71539, 71527462009707256, 71528092128377610, 306973203214881, 306976483863075⟩
      ⟨76539, 76516825709496550, 76517511241989268, 318170025089659, 318173836614825⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch71539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
