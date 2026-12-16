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

/-! # Packed joint certificate on [976539, 981539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 9 packed cells from the specified valid prefix at 976539.
The exit prefix at 981539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch976539 :
    Segment Valid (sharpEstimate 0)
      ⟨976539, 976603172512363965, 976609795810791725, 1088618862387204, 1088631673355392⟩
      ⟨981539, 981348438476331104, 981355090621901309, 1088618862387204, 1088631673355392⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x2d8a9234a5a7a8d5c671cfd 9
  decide +kernel

/-- Weaken the sharp segment on [976539, 981539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch976539 :
    Segment Valid highEstimate
      ⟨976539, 976603172512363965, 976609795810791725, 1088618862387204, 1088631673355392⟩
      ⟨981539, 981348438476331104, 981355090621901309, 1088618862387204, 1088631673355392⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch976539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
