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

/-! # Packed joint certificate on [256539, 261539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 15 packed cells from the specified valid prefix at 256539.
The exit prefix at 261539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch256539 :
    Segment Valid (sharpEstimate 0)
      ⟨256539, 256605331295637934, 256607231429693859, 577800715583523, 577807356830686⟩
      ⟨261539, 261447865457459711, 261449783722830360, 584033163277008, 584039853733679⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1505e54f575435415a51d615a5694d94450ce0 15
  decide +kernel

/-- Weaken the sharp segment on [256539, 261539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch256539 :
    Segment Valid highEstimate
      ⟨256539, 256605331295637934, 256607231429693859, 577800715583523, 577807356830686⟩
      ⟨261539, 261447865457459711, 261449783722830360, 584033163277008, 584039853733679⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch256539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
