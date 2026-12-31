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

/-! # Packed joint certificate on [301539, 306539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 19 cells on [301539, 302821). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart301539 :
    Segment Valid (sharpEstimate 0)
      ⟨301539, 301278727200321726, 301281083501084600, 617179685752607, 617187194586000⟩
      ⟨302821, 302439647279795522, 302442031416771718, 617179685752607, 617187194586000⟩ := by
  apply
    sharp_batch (w := 641) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x832287e25871190700c8310940c05c330c4250600c06019 19
  decide +kernel

/-- Check 17 cells on [302821, 304538). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart302821 :
    Segment Valid (sharpEstimate 0)
      ⟨302821, 302439647279795522, 302442031416771718, 617179685752607, 617187194586000⟩
      ⟨304538, 304358443286461314, 304360839438807947, 617179685752607, 617187194586000⟩ := by
  apply
    sharp_batch (w := 859) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0xa03425094310f8711c43e1907c22cbc290a328ca3 17
  decide +kernel

/-- Check 8 cells on [304538, 306539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart304538 :
    Segment Valid (sharpEstimate 0)
      ⟨304538, 304358443286461314, 304360839438807947, 617179685752607, 617187194586000⟩
      ⟨306539, 306454995417763145, 306457397240772409, 617179685752607, 617187194586000⟩ := by
  apply
    sharp_batch (w := 1000) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x358c9424fb45522454da 8
  decide +kernel

/-- Replay 44 packed cells from the specified valid prefix at 301539.
Join the checked segments at their common edges to obtain the exit at 306539. -/
public theorem sharpBatch301539 :
    Segment Valid (sharpEstimate 0)
      ⟨301539, 301278727200321726, 301281083501084600, 617179685752607, 617187194586000⟩
      ⟨306539, 306454995417763145, 306457397240772409, 617179685752607, 617187194586000⟩ := by
  exact segment_comp sharpPart301539 (segment_comp sharpPart302821 sharpPart304538)

/-- Weaken the sharp segment on [301539, 306539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch301539 :
    Segment Valid highEstimate
      ⟨301539, 301278727200321726, 301281083501084600, 617179685752607, 617187194586000⟩
      ⟨306539, 306454995417763145, 306457397240772409, 617179685752607, 617187194586000⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch301539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
