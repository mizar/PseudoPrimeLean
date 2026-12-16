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

/-! # Packed joint certificate on [816539, 821539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 9 packed cells from the specified valid prefix at 816539.
The exit prefix at 821539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch816539 :
    Segment Valid (sharpEstimate 0)
      ⟨816539, 816495703074948022, 816501664248279778, 996452017626611, 996464214691058⟩
      ⟨821539, 821588046766904406, 821594041367152941, 996452017626611, 996464214691058⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x25e9ee57aa2209c6599b450 9
  decide +kernel

/-- Weaken the sharp segment on [816539, 821539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch816539 :
    Segment Valid highEstimate
      ⟨816539, 816495703074948022, 816501664248279778, 996452017626611, 996464214691058⟩
      ⟨821539, 821588046766904406, 821594041367152941, 996452017626611, 996464214691058⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch816539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
