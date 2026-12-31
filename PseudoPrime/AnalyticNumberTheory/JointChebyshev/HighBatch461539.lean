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

/-! # Packed joint certificate on [461539, 466539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 10 cells on [461539, 463220). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart461539 :
    Segment Valid (sharpEstimate 0)
      ⟨461539, 461324724473296167, 461328128623490929, 771190383594335, 771200121195691⟩
      ⟨463220, 462811756978023419, 462815164754328663, 771190383594335, 771200121195691⟩ := by
  apply
    sharp_batch (w := 841) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x43cdd2a0a91d082270c22a44d 10
  decide +kernel

/-- Check 11 cells on [463220, 464787). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart463220 :
    Segment Valid (sharpEstimate 0)
      ⟨463220, 462811756978023419, 462815164754328663, 771190383594335, 771200121195691⟩
      ⟨464787, 464507947880915987, 464511364203341618, 771190383594335, 771200121195691⟩ := by
  apply
    sharp_batch (w := 783) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x4e19c75204822049b270b62d4c4 11
  decide +kernel

/-- Check 7 cells on [464787, 466539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart464787 :
    Segment Valid (sharpEstimate 0)
      ⟨464787, 464507947880915987, 464511364203341618, 771190383594335, 771200121195691⟩
      ⟨466539, 466250265461667456, 466253696779499100, 777716877009608, 777726748583835⟩ := by
  apply
    sharp_batch (w := 876) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0xd041138479054109e 7
  decide +kernel

/-- Replay 28 packed cells from the specified valid prefix at 461539.
Join the checked segments at their common edges to obtain the exit at 466539. -/
public theorem sharpBatch461539 :
    Segment Valid (sharpEstimate 0)
      ⟨461539, 461324724473296167, 461328128623490929, 771190383594335, 771200121195691⟩
      ⟨466539, 466250265461667456, 466253696779499100, 777716877009608, 777726748583835⟩ := by
  exact segment_comp sharpPart461539 (segment_comp sharpPart463220 sharpPart464787)

/-- Weaken the sharp segment on [461539, 466539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch461539 :
    Segment Valid highEstimate
      ⟨461539, 461324724473296167, 461328128623490929, 771190383594335, 771200121195691⟩
      ⟨466539, 466250265461667456, 466253696779499100, 777716877009608, 777726748583835⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch461539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
