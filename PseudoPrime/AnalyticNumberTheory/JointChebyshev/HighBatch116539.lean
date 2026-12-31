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

/-! # Packed joint certificate on [116539, 121539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 10 cells on [116539, 118134). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart116539 :
    Segment Valid (sharpEstimate 0)
      ⟨116539, 116486170396305392, 116487141911824128, 387405952542179, 387410641104636⟩
      ⟨118134, 118075646635069093, 118076622994479224, 389351862691232, 389356551253692⟩ := by
  apply
    sharp_batch (w := 798) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x328971fc9725c9722c8b294d1 10
  decide +kernel

/-- Check 12 cells on [118134, 119854). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart118134 :
    Segment Valid (sharpEstimate 0)
      ⟨118134, 118075646635069093, 118076622994479224, 389351862691232, 389356551253692⟩
      ⟨119854, 119770271713657299, 119771255177876382, 389351862691232, 389356551253692⟩ := by
  apply
    sharp_batch (w := 860) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x2e8af2b88c25c9728c8b2005117080 12
  decide +kernel

/-- Check 11 cells on [119854, 121539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart119854 :
    Segment Valid (sharpEstimate 0)
      ⟨119854, 119770271713657299, 119771255177876382, 389351862691232, 389356551253692⟩
      ⟨121539, 121519610010896173, 121520601328614569, 395201187251517, 395205913841299⟩ := by
  apply
    sharp_batch (w := 842) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0xa328ca322c7a1d08c28cdd28c79 11
  decide +kernel

/-- Replay 33 packed cells from the specified valid prefix at 116539.
Join the checked segments at their common edges to obtain the exit at 121539. -/
public theorem sharpBatch116539 :
    Segment Valid (sharpEstimate 0)
      ⟨116539, 116486170396305392, 116487141911824128, 387405952542179, 387410641104636⟩
      ⟨121539, 121519610010896173, 121520601328614569, 395201187251517, 395205913841299⟩ := by
  exact segment_comp sharpPart116539 (segment_comp sharpPart118134 sharpPart119854)

/-- Weaken the sharp segment on [116539, 121539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch116539 :
    Segment Valid highEstimate
      ⟨116539, 116486170396305392, 116487141911824128, 387405952542179, 387410641104636⟩
      ⟨121539, 121519610010896173, 121520601328614569, 395201187251517, 395205913841299⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch116539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
