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

/-! # Packed joint certificate on [971539, 976539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 8 packed cells from the specified valid prefix at 971539.
The exit prefix at 976539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch971539 :
    Segment Valid (sharpEstimate 0)
      ⟨971539, 971597689847870591, 971604302142994180, 1088618862387204, 1088631673355392⟩
      ⟨976539, 976603172512363965, 976609795810791725, 1088618862387204, 1088631673355392⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x952339d6f5a0a629be3c 8
  decide +kernel

/-- Weaken the sharp segment on [971539, 976539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch971539 :
    Segment Valid highEstimate
      ⟨971539, 971597689847870591, 971604302142994180, 1088618862387204, 1088631673355392⟩
      ⟨976539, 976603172512363965, 976609795810791725, 1088618862387204, 1088631673355392⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch971539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
