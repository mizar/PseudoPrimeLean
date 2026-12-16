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

/-! # Packed joint certificate on [781539, 786539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 9 packed cells from the specified valid prefix at 781539.
The exit prefix at 786539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch781539 :
    Segment Valid (sharpEstimate 0)
      ⟨781539, 781532914755499894, 781538680576363060, 989664172811091, 989676338238130⟩
      ⟨786539, 786473191412509356, 786479016874675260, 989664172811091, 989676338238130⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x254a365491e55a2a459d46a 9
  decide +kernel

/-- Weaken the sharp segment on [781539, 786539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch781539 :
    Segment Valid highEstimate
      ⟨781539, 781532914755499894, 781538680576363060, 989664172811091, 989676338238130⟩
      ⟨786539, 786473191412509356, 786479016874675260, 989664172811091, 989676338238130⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch781539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
