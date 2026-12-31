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

/-! # Packed joint certificate on [86539, 91539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 9 cells on [86539, 88292). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart86539 :
    Segment Valid (sharpEstimate 0)
      ⟨86539, 86566559281221489, 86567344155290023, 348961863957856, 348966058918126⟩
      ⟨88292, 88239187624727008, 88239989791819886, 348961863957856, 348966058918126⟩ := by
  apply
    sharp_batch (w := 877) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0xe3328b62d4b4280c62fcdf 9
  decide +kernel

/-- Check 13 cells on [88292, 89889). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart88292 :
    Segment Valid (sharpEstimate 0)
      ⟨88292, 88239187624727008, 88239989791819886, 348961863957856, 348966058918126⟩
      ⟨89889, 89823468107608420, 89824281948667279, 348961863957856, 348966058918126⟩ := by
  apply
    sharp_batch (w := 798) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x9f1c45a13c4313c7d1c49e22088220c1 13
  decide +kernel

/-- Check 9 cells on [89889, 91539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart89889 :
    Segment Valid (sharpEstimate 0)
      ⟨89889, 89823468107608420, 89824281948667279, 348961863957856, 348966058918126⟩
      ⟨91539, 91524323397062698, 91525148737217362, 348961863957856, 348966058918126⟩ := by
  apply
    sharp_batch (w := 825) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x942ecd1344d5308aa2d881 9
  decide +kernel

/-- Replay 31 packed cells from the specified valid prefix at 86539.
Join the checked segments at their common edges to obtain the exit at 91539. -/
public theorem sharpBatch86539 :
    Segment Valid (sharpEstimate 0)
      ⟨86539, 86566559281221489, 86567344155290023, 348961863957856, 348966058918126⟩
      ⟨91539, 91524323397062698, 91525148737217362, 348961863957856, 348966058918126⟩ := by
  exact segment_comp sharpPart86539 (segment_comp sharpPart88292 sharpPart89889)

/-- Weaken the sharp segment on [86539, 91539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch86539 :
    Segment Valid highEstimate
      ⟨86539, 86566559281221489, 86567344155290023, 348961863957856, 348966058918126⟩
      ⟨91539, 91524323397062698, 91525148737217362, 348961863957856, 348966058918126⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch86539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
