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

/-! # Packed joint certificate on [91539, 96539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 10 cells on [91539, 93228). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart91539 :
    Segment Valid (sharpEstimate 0)
      ⟨91539, 91524323397062698, 91525148737217362, 348961863957856, 348966058918126⟩
      ⟨93228, 93262279131069984, 93263115820539823, 348961863957856, 348966058918126⟩ := by
  apply
    sharp_batch (w := 845) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x3249f2509f250aa2e4952e4af 10
  decide +kernel

/-- Check 10 cells on [93228, 94950). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart93228 :
    Segment Valid (sharpEstimate 0)
      ⟨93228, 93262279131069984, 93263115820539823, 348961863957856, 348966058918126⟩
      ⟨94950, 94997247017086018, 94998096753586600, 354688711387439, 354692955040586⟩ := by
  apply
    sharp_batch (w := 861) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x24c7d2ccd12e4c129c9b2dca9 10
  decide +kernel

/-- Check 14 cells on [94950, 96539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart94950 :
    Segment Valid (sharpEstimate 0)
      ⟨94950, 94997247017086018, 94998096753586600, 354688711387439, 354692955040586⟩
      ⟨96539, 96648815437795990, 96649678592660318, 354688711387439, 354692955040586⟩ := by
  apply
    sharp_batch (w := 794) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x26c8323c631c4771546b134591dc5d2246c 14
  decide +kernel

/-- Replay 34 packed cells from the specified valid prefix at 91539.
Join the checked segments at their common edges to obtain the exit at 96539. -/
public theorem sharpBatch91539 :
    Segment Valid (sharpEstimate 0)
      ⟨91539, 91524323397062698, 91525148737217362, 348961863957856, 348966058918126⟩
      ⟨96539, 96648815437795990, 96649678592660318, 354688711387439, 354692955040586⟩ := by
  exact segment_comp sharpPart91539 (segment_comp sharpPart93228 sharpPart94950)

/-- Weaken the sharp segment on [91539, 96539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch91539 :
    Segment Valid highEstimate
      ⟨91539, 91524323397062698, 91525148737217362, 348961863957856, 348966058918126⟩
      ⟨96539, 96648815437795990, 96649678592660318, 354688711387439, 354692955040586⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch91539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
