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

/-! # Packed joint certificate on [61539, 66539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 11 cells on [61539, 63210). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart61539 :
    Segment Valid (sharpEstimate 0)
      ⟨61539, 61556418269392894, 61556951470195781, 285919808194029, 285922634206487⟩
      ⟨63210, 63173841720477523, 63174380136076966, 291445260548407, 291448159726847⟩ := by
  apply
    sharp_batch (w := 836) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x741eca720c7d23cb529cb6294a0 11
  decide +kernel

/-- Check 11 cells on [63210, 64827). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart63210 :
    Segment Valid (sharpEstimate 0)
      ⟨63210, 63173841720477523, 63174380136076966, 291445260548407, 291448159726847⟩
      ⟨64827, 64767360004897475, 64767904832161413, 291445260548407, 291448159726847⟩ := by
  apply
    sharp_batch (w := 808) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x8f238961ec5923c952a4be2689a 11
  decide +kernel

/-- Check 12 cells on [64827, 66539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart64827 :
    Segment Valid (sharpEstimate 0)
      ⟨64827, 64767360004897475, 64767904832161413, 291445260548407, 291448159726847⟩
      ⟨66539, 66492899855141710, 66493451560970070, 297687483794043, 297690390601889⟩ := by
  apply
    sharp_batch (w := 856) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x1e4781bc9b2108426ca72b4b921474 12
  decide +kernel

/-- Replay 34 packed cells from the specified valid prefix at 61539.
Join the checked segments at their common edges to obtain the exit at 66539. -/
public theorem sharpBatch61539 :
    Segment Valid (sharpEstimate 0)
      ⟨61539, 61556418269392894, 61556951470195781, 285919808194029, 285922634206487⟩
      ⟨66539, 66492899855141710, 66493451560970070, 297687483794043, 297690390601889⟩ := by
  exact segment_comp sharpPart61539 (segment_comp sharpPart63210 sharpPart64827)

/-- Weaken the sharp segment on [61539, 66539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch61539 :
    Segment Valid highEstimate
      ⟨61539, 61556418269392894, 61556951470195781, 285919808194029, 285922634206487⟩
      ⟨66539, 66492899855141710, 66493451560970070, 297687483794043, 297690390601889⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch61539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
