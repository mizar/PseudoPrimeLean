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

/-! # Packed joint certificate on [91539, 96539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 34 packed cells from the specified valid prefix at 91539.
The exit prefix at 96539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch91539 :
    Segment Valid (sharpEstimate 0)
      ⟨91539, 91524323397062698, 91525148737217362, 348961863957856, 348966058918126⟩
      ⟨96539, 96648815437795990, 96649678592660318, 354688711387439, 354692955040586⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      (0xe4af24c7d2ccd12e4c129c9b2dca926c8323c631c4771546b134591dc5d2246c +
        0x3249f2509f250aa2e4952 * 2 ^ 256)
      34
  decide +kernel

/-- Weaken the sharp segment on [91539, 96539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch91539 :
    Segment Valid highEstimate
      ⟨91539, 91524323397062698, 91525148737217362, 348961863957856, 348966058918126⟩
      ⟨96539, 96648815437795990, 96649678592660318, 354688711387439, 354692955040586⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch91539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
