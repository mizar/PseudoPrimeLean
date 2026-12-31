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

/-! # Packed joint certificate on [106539, 111539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 9 cells on [106539, 108279). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart106539 :
    Segment Valid (sharpEstimate 0)
      ⟨106539, 106549429284512030, 106550353297655247, 375783751498545, 375788393804346⟩
      ⟨108279, 108252330781709636, 108253261960579849, 375783751498545, 375788393804346⟩ := by
  apply
    sharp_batch (w := 870) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0xce2f4a32c5192b4ad2e0b9 9
  decide +kernel

/-- Check 8 cells on [108279, 109872). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart108279 :
    Segment Valid (sharpEstimate 0)
      ⟨108279, 108252330781709636, 108253261960579849, 375783751498545, 375788393804346⟩
      ⟨109872, 109893719505690947, 109894657455652964, 381585869620603, 381590553754195⟩ := by
  apply
    sharp_batch (w := 797) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x340b82b4a239ce1304d1 8
  decide +kernel

/-- Check 9 cells on [109872, 111539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart109872 :
    Segment Valid (sharpEstimate 0)
      ⟨109872, 109893719505690947, 109894657455652964, 381585869620603, 381590553754195⟩
      ⟨111539, 111484944561403024, 111485890653785676, 381585869620603, 381590553754195⟩ := by
  apply
    sharp_batch (w := 833) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0xd1404d0288c52e4c431030 9
  decide +kernel

/-- Replay 26 packed cells from the specified valid prefix at 106539.
Join the checked segments at their common edges to obtain the exit at 111539. -/
public theorem sharpBatch106539 :
    Segment Valid (sharpEstimate 0)
      ⟨106539, 106549429284512030, 106550353297655247, 375783751498545, 375788393804346⟩
      ⟨111539, 111484944561403024, 111485890653785676, 381585869620603, 381590553754195⟩ := by
  exact segment_comp sharpPart106539 (segment_comp sharpPart108279 sharpPart109872)

/-- Weaken the sharp segment on [106539, 111539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch106539 :
    Segment Valid highEstimate
      ⟨106539, 106549429284512030, 106550353297655247, 375783751498545, 375788393804346⟩
      ⟨111539, 111484944561403024, 111485890653785676, 381585869620603, 381590553754195⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch106539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
