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

/-! # Packed joint certificate on [166539, 171539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 8 cells on [166539, 168258). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart166539 :
    Segment Valid (sharpEstimate 0)
      ⟨166539, 166382984002285436, 166384385504926919, 464465800923861, 464471490629316⟩
      ⟨168258, 168133019842432257, 168134447545395658, 470479516074996, 470485208784114⟩ := by
  apply
    sharp_batch (w := 860) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x21cbe334e43d5083c0cc 8
  decide +kernel

/-- Check 14 cells on [168258, 169788). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart168258 :
    Segment Valid (sharpEstimate 0)
      ⟨168258, 168133019842432257, 168134447545395658, 470479516074996, 470485208784114⟩
      ⟨169788, 169601649241425683, 169603080058634948, 470479516074996, 470485208784114⟩ := by
  apply
    sharp_batch (w := 765) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x29c83240781ac6017c5f180531b05f14861 14
  decide +kernel

/-- Check 12 cells on [169788, 171539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart169788 :
    Segment Valid (sharpEstimate 0)
      ⟨169788, 169601649241425683, 169603080058634948, 470479516074996, 470485208784114⟩
      ⟨171539, 171372592019184065, 171374042348927662, 470479516074996, 470485208784114⟩ := by
  apply
    sharp_batch (w := 875) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x1ac6c20c78240bf2709c330c02a03e 12
  decide +kernel

/-- Replay 34 packed cells from the specified valid prefix at 166539.
Join the checked segments at their common edges to obtain the exit at 171539. -/
public theorem sharpBatch166539 :
    Segment Valid (sharpEstimate 0)
      ⟨166539, 166382984002285436, 166384385504926919, 464465800923861, 464471490629316⟩
      ⟨171539, 171372592019184065, 171374042348927662, 470479516074996, 470485208784114⟩ := by
  exact segment_comp sharpPart166539 (segment_comp sharpPart168258 sharpPart169788)

/-- Weaken the sharp segment on [166539, 171539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch166539 :
    Segment Valid highEstimate
      ⟨166539, 166382984002285436, 166384385504926919, 464465800923861, 464471490629316⟩
      ⟨171539, 171372592019184065, 171374042348927662, 470479516074996, 470485208784114⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch166539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
