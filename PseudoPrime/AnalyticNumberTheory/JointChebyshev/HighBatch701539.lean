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

/-! # Packed joint certificate on [701539, 706539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 11 packed cells from the specified valid prefix at 701539.
The exit prefix at 706539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch701539 :
    Segment Valid (sharpEstimate 0)
      ⟨701539, 701362245240628828, 701367519381235723, 927716763830316, 927728395365848⟩
      ⟨706539, 706503475488883296, 706508802955717116, 938937610224217, 938949341719052⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1a65e185725a1681b57c64395193 11
  decide +kernel

/-- Weaken the sharp segment on [701539, 706539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch701539 :
    Segment Valid highEstimate
      ⟨701539, 701362245240628828, 701367519381235723, 927716763830316, 927728395365848⟩
      ⟨706539, 706503475488883296, 706508802955717116, 938937610224217, 938949341719052⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch701539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
