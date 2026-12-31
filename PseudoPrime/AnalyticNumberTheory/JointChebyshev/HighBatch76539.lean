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

/-! # Packed joint certificate on [76539, 81539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 10 cells on [76539, 78166). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart76539 :
    Segment Valid (sharpEstimate 1938)
      ⟨76539, 76516825709496550, 76517511241989268, 318170025089659, 318173836614825⟩
      ⟨78166, 78167463630544187, 78168172648596853, 325403478465870, 325407458946499⟩ := by
  apply
    sharp_batch (w := 814) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x2bc9c28c9c21c9c274972ccbd 10
  decide +kernel

/-- Check 10 cells on [78166, 79900). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart78166 :
    Segment Valid (sharpEstimate 1938)
      ⟨78166, 78167463630544187, 78168172648596853, 325403478465870, 325407458946499⟩
      ⟨79900, 79879814664478599, 79880544986975858, 334803033235739, 334807020093935⟩ := by
  apply
    sharp_batch (w := 867) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x2ccd42d0b32fc8c248b4258a7 10
  decide +kernel

/-- Check 10 cells on [79900, 81539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart79900 :
    Segment Valid (sharpEstimate 1938)
      ⟨79900, 79879814664478599, 79880544986975858, 334803033235739, 334807020093935⟩
      ⟨81539, 81557656554439411, 81558397564588102, 340448479726655, 340452523982820⟩ := by
  apply
    sharp_batch (w := 819) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x2d4b3318b42a0bc26c9526c4c 10
  decide +kernel

/-- Replay 30 packed cells from the specified valid prefix at 76539.
Join the checked segments at their common edges to obtain the exit at 81539. -/
public theorem sharpBatch76539 :
    Segment Valid (sharpEstimate 1938)
      ⟨76539, 76516825709496550, 76517511241989268, 318170025089659, 318173836614825⟩
      ⟨81539, 81557656554439411, 81558397564588102, 340448479726655, 340452523982820⟩ := by
  exact segment_comp sharpPart76539 (segment_comp sharpPart78166 sharpPart79900)

/-- Weaken the sharp segment on [76539, 81539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch76539 :
    Segment Valid highEstimate
      ⟨76539, 76516825709496550, 76517511241989268, 318170025089659, 318173836614825⟩
      ⟨81539, 81557656554439411, 81558397564588102, 340448479726655, 340452523982820⟩ := by
  exact sharp_to_high sharpBatch76539

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
