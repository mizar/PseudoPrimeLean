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

/-! # Packed joint certificate on [171539, 176539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 10 cells on [171539, 173358). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart171539 :
    Segment Valid (sharpEstimate 0)
      ⟨171539, 171372592019184065, 171374042348927662, 470479516074996, 470485208784114⟩
      ⟨173358, 173265653022575156, 173267116203964191, 470479516074996, 470485208784114⟩ := by
  apply
    sharp_batch (w := 910) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x234a82a09b2a0c02d0f1300cc 10
  decide +kernel

/-- Check 10 cells on [173358, 175158). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart173358 :
    Segment Valid (sharpEstimate 0)
      ⟨173358, 173265653022575156, 173267116203964191, 470479516074996, 470485208784114⟩
      ⟨175158, 175015554354274096, 175017030270533450, 470479516074996, 470485208784114⟩ := by
  apply
    sharp_batch (w := 900) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x3309c2a0a92d0b4300b4300a9 10
  decide +kernel

/-- Check 15 cells on [175158, 176539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart175158 :
    Segment Valid (sharpEstimate 0)
      ⟨175158, 175015554354274096, 175017030270533450, 470479516074996, 470485208784114⟩
      ⟨176539, 176458855475595456, 176460348802168409, 476517386870567, 476523105582838⟩ := by
  apply
    sharp_batch (w := 690) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x9c1805f150350c03b0ec3c11c54180782408d 15
  decide +kernel

/-- Replay 35 packed cells from the specified valid prefix at 171539.
Join the checked segments at their common edges to obtain the exit at 176539. -/
public theorem sharpBatch171539 :
    Segment Valid (sharpEstimate 0)
      ⟨171539, 171372592019184065, 171374042348927662, 470479516074996, 470485208784114⟩
      ⟨176539, 176458855475595456, 176460348802168409, 476517386870567, 476523105582838⟩ := by
  exact segment_comp sharpPart171539 (segment_comp sharpPart173358 sharpPart175158)

/-- Weaken the sharp segment on [171539, 176539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch171539 :
    Segment Valid highEstimate
      ⟨171539, 171372592019184065, 171374042348927662, 470479516074996, 470485208784114⟩
      ⟨176539, 176458855475595456, 176460348802168409, 476517386870567, 476523105582838⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch171539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
