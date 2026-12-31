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

/-! # Packed joint certificate on [66539, 71539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 12 cells on [66539, 68392). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart66539 :
    Segment Valid (sharpEstimate 0)
      ⟨66539, 66492899855141710, 66493451560970070, 297687483794043, 297690390601889⟩
      ⟨68392, 68349758725067813, 68350340826453137, 297687483794043, 297690390601889⟩ := by
  apply
    sharp_batch (w := 927) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x2247a210852389126cbc2909b2e4b7 12
  decide +kernel

/-- Check 15 cells on [68392, 70019). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart68392 :
    Segment Valid (sharpEstimate 0)
      ⟨68392, 68349758725067813, 68350340826453137, 297687483794043, 297690390601889⟩
      ⟨70019, 69885847168450143, 69886453904884171, 306973203214881, 306976483863075⟩ := by
  apply
    sharp_batch (w := 813) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x9026c8526c881e88a1bc9b10842108420dc2c 15
  decide +kernel

/-- Check 16 cells on [70019, 71539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart70019 :
    Segment Valid (sharpEstimate 0)
      ⟨70019, 69885847168450143, 69886453904884171, 306973203214881, 306976483863075⟩
      ⟨71539, 71527462009707256, 71528092128377610, 306973203214881, 306976483863075⟩ := by
  apply
    sharp_batch (w := 760) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x108371345918c5918c6418c4e15c651e87a19079 16
  decide +kernel

/-- Replay 43 packed cells from the specified valid prefix at 66539.
Join the checked segments at their common edges to obtain the exit at 71539. -/
public theorem sharpBatch66539 :
    Segment Valid (sharpEstimate 0)
      ⟨66539, 66492899855141710, 66493451560970070, 297687483794043, 297690390601889⟩
      ⟨71539, 71527462009707256, 71528092128377610, 306973203214881, 306976483863075⟩ := by
  exact segment_comp sharpPart66539 (segment_comp sharpPart68392 sharpPart70019)

/-- Weaken the sharp segment on [66539, 71539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch66539 :
    Segment Valid highEstimate
      ⟨66539, 66492899855141710, 66493451560970070, 297687483794043, 297690390601889⟩
      ⟨71539, 71527462009707256, 71528092128377610, 306973203214881, 306976483863075⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch66539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
