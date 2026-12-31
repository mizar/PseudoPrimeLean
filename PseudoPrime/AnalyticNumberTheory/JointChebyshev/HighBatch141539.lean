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

/-! # Packed joint certificate on [141539, 146539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 10 cells on [141539, 142992). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart141539 :
    Segment Valid (sharpEstimate 0)
      ⟨141539, 141624410084419827, 141625553194246354, 428270569200360, 428275884536636⟩
      ⟨142992, 143095704767610721, 143096876831246963, 428270569200360, 428275884536636⟩ := by
  apply
    sharp_batch (w := 727) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x25079204771e4872d49b2cc9b 10
  decide +kernel

/-- Check 7 cells on [142992, 144762). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart142992 :
    Segment Valid (sharpEstimate 0)
      ⟨142992, 143095704767610721, 143096876831246963, 428270569200360, 428275884536636⟩
      ⟨144762, 144740655504682940, 144741838989147606, 434208105237132, 434213452403432⟩ := by
  apply
    sharp_batch (w := 885) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0xf940cd73ed193e104 7
  decide +kernel

/-- Check 8 cells on [144762, 146539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart144762 :
    Segment Valid (sharpEstimate 0)
      ⟨144762, 144740655504682940, 144741838989147606, 434208105237132, 434213452403432⟩
      ⟨146539, 146524007745593682, 146525211438669482, 434208105237132, 434213452403432⟩ := by
  apply
    sharp_batch (w := 888) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x3e8f9350d63e4ed40066 8
  decide +kernel

/-- Replay 25 packed cells from the specified valid prefix at 141539.
Join the checked segments at their common edges to obtain the exit at 146539. -/
public theorem sharpBatch141539 :
    Segment Valid (sharpEstimate 0)
      ⟨141539, 141624410084419827, 141625553194246354, 428270569200360, 428275884536636⟩
      ⟨146539, 146524007745593682, 146525211438669482, 434208105237132, 434213452403432⟩ := by
  exact segment_comp sharpPart141539 (segment_comp sharpPart142992 sharpPart144762)

/-- Weaken the sharp segment on [141539, 146539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch141539 :
    Segment Valid highEstimate
      ⟨141539, 141624410084419827, 141625553194246354, 428270569200360, 428275884536636⟩
      ⟨146539, 146524007745593682, 146525211438669482, 434208105237132, 434213452403432⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch141539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
