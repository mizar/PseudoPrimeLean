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

/-! # Packed joint certificate on [136539, 141539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 9 cells on [136539, 138246). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart136539 :
    Segment Valid (sharpEstimate 0)
      ⟨136539, 136620934511478539, 136622021341265911, 422348991608372, 422354214641944⟩
      ⟨138246, 138312707432641748, 138313814572168911, 422348991608372, 422354214641944⟩ := by
  apply
    sharp_batch (w := 854) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0xba2a4bf2dca92cccb384c1 9
  decide +kernel

/-- Check 8 cells on [138246, 139830). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart138246 :
    Segment Valid (sharpEstimate 0)
      ⟨138246, 138312707432641748, 138313814572168911, 422348991608372, 422354214641944⟩
      ⟨139830, 139869987592305154, 139871122199787647, 428270569200360, 428275884536636⟩ := by
  apply
    sharp_batch (w := 792) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x2e4992bcad3bcd735cdd 8
  decide +kernel

/-- Check 10 cells on [139830, 141539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart139830 :
    Segment Valid (sharpEstimate 0)
      ⟨139830, 139869987592305154, 139871122199787647, 428270569200360, 428275884536636⟩
      ⟨141539, 141624410084419827, 141625553194246354, 428270569200360, 428275884536636⟩ := by
  apply
    sharp_batch (w := 854) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x384df30cb929c9d2f48b2cc28 10
  decide +kernel

/-- Replay 27 packed cells from the specified valid prefix at 136539.
Join the checked segments at their common edges to obtain the exit at 141539. -/
public theorem sharpBatch136539 :
    Segment Valid (sharpEstimate 0)
      ⟨136539, 136620934511478539, 136622021341265911, 422348991608372, 422354214641944⟩
      ⟨141539, 141624410084419827, 141625553194246354, 428270569200360, 428275884536636⟩ := by
  exact segment_comp sharpPart136539 (segment_comp sharpPart138246 sharpPart139830)

/-- Weaken the sharp segment on [136539, 141539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch136539 :
    Segment Valid highEstimate
      ⟨136539, 136620934511478539, 136622021341265911, 422348991608372, 422354214641944⟩
      ⟨141539, 141624410084419827, 141625553194246354, 428270569200360, 428275884536636⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch136539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
