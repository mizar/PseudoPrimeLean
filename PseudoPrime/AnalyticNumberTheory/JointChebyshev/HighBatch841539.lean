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

/-! # Packed joint certificate on [841539, 846539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 10 packed cells from the specified valid prefix at 841539.
The exit prefix at 846539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch841539 :
    Segment Valid (sharpEstimate 0)
      ⟨841539, 841613699477514666, 841619776629808475, 1012022610967268, 1012035023523210⟩
      ⟨846539, 846587630139856280, 846593726294926399, 1018845896939750, 1018858338951882⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x979db895f9825b57c6499ecb4 10
  decide +kernel

/-- Weaken the sharp segment on [841539, 846539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch841539 :
    Segment Valid highEstimate
      ⟨841539, 841613699477514666, 841619776629808475, 1012022610967268, 1012035023523210⟩
      ⟨846539, 846587630139856280, 846593726294926399, 1018845896939750, 1018858338951882⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch841539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
