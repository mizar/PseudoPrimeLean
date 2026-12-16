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

/-! # Packed joint certificate on [776539, 781539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 10 packed cells from the specified valid prefix at 776539.
The exit prefix at 781539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch776539 :
    Segment Valid (sharpEstimate 0)
      ⟨776539, 776411802478420273, 776417541711842328, 982880847623670, 982893007239747⟩
      ⟨781539, 781532914755499894, 781538680576363060, 989664172811091, 989676338238130⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x7d9e880dd980e548ae0a7a150 10
  decide +kernel

/-- Weaken the sharp segment on [776539, 781539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch776539 :
    Segment Valid highEstimate
      ⟨776539, 776411802478420273, 776417541711842328, 982880847623670, 982893007239747⟩
      ⟨781539, 781532914755499894, 781538680576363060, 989664172811091, 989676338238130⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch776539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
