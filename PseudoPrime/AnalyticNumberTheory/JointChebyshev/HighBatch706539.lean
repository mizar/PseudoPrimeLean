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

/-! # Packed joint certificate on [706539, 711539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 10 packed cells from the specified valid prefix at 706539.
The exit prefix at 711539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch706539 :
    Segment Valid (sharpEstimate 0)
      ⟨706539, 706503475488883296, 706508802955717116, 938937610224217, 938949341719052⟩
      ⟨711539, 711639544889051334, 711644881009029805, 942304906054199, 942316637549039⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x8d65082611926158ede57c470 10
  decide +kernel

/-- Weaken the sharp segment on [706539, 711539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch706539 :
    Segment Valid highEstimate
      ⟨706539, 706503475488883296, 706508802955717116, 938937610224217, 938949341719052⟩
      ⟨711539, 711639544889051334, 711644881009029805, 942304906054199, 942316637549039⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch706539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
