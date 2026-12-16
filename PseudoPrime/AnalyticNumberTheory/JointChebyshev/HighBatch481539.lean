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

/-! # Packed joint certificate on [481539, 486539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 13 packed cells from the specified valid prefix at 481539.
The exit prefix at 486539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch481539 :
    Segment Valid (sharpEstimate 0)
      ⟨481539, 481599705875598538, 481603188962441608, 784255016805820, 784264897886886⟩
      ⟨486539, 486351290299917030, 486354791375405153, 784255016805820, 784264897886886⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1c86a55d6d59763d8d7f5d56214744892 13
  decide +kernel

/-- Weaken the sharp segment on [481539, 486539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch481539 :
    Segment Valid highEstimate
      ⟨481539, 481599705875598538, 481603188962441608, 784255016805820, 784264897886886⟩
      ⟨486539, 486351290299917030, 486354791375405153, 784255016805820, 784264897886886⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch481539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
