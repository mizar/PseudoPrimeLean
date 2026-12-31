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

/-! # Packed joint certificate on [101539, 106539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 12 cells on [101539, 103092). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart101539 :
    Segment Valid (sharpEstimate 0)
      ⟨101539, 101601127196570818, 101602017656699515, 371933603896840, 371938246202635⟩
      ⟨103092, 103169971522743085, 103170872993577054, 371933603896840, 371938246202635⟩ := by
  apply
    sharp_batch (w := 777) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x2d8a722c751946b1e868164852348b 12
  decide +kernel

/-- Check 8 cells on [103092, 104803). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart103092 :
    Segment Valid (sharpEstimate 0)
      ⟨103092, 103169971522743085, 103170872993577054, 371933603896840, 371938246202635⟩
      ⟨104803, 104848891533613141, 104849803985716766, 375783751498545, 375788393804346⟩ := by
  apply
    sharp_batch (w := 855) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x388f0344cf2f0d73b8b4 8
  decide +kernel

/-- Check 8 cells on [104803, 106539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart104803 :
    Segment Valid (sharpEstimate 0)
      ⟨104803, 104848891533613141, 104849803985716766, 375783751498545, 375788393804346⟩
      ⟨106539, 106549429284512030, 106550353297655247, 375783751498545, 375788393804346⟩ := by
  apply
    sharp_batch (w := 868) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x308ef344cc3f4d630cdc 8
  decide +kernel

/-- Replay 28 packed cells from the specified valid prefix at 101539.
Join the checked segments at their common edges to obtain the exit at 106539. -/
public theorem sharpBatch101539 :
    Segment Valid (sharpEstimate 0)
      ⟨101539, 101601127196570818, 101602017656699515, 371933603896840, 371938246202635⟩
      ⟨106539, 106549429284512030, 106550353297655247, 375783751498545, 375788393804346⟩ := by
  exact segment_comp sharpPart101539 (segment_comp sharpPart103092 sharpPart104803)

/-- Weaken the sharp segment on [101539, 106539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch101539 :
    Segment Valid highEstimate
      ⟨101539, 101601127196570818, 101602017656699515, 371933603896840, 371938246202635⟩
      ⟨106539, 106549429284512030, 106550353297655247, 375783751498545, 375788393804346⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch101539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
