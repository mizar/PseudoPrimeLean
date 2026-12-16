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

/-! # Packed joint certificate on [3295, 3500) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 11 packed cells from the specified valid prefix at 3295.
The exit prefix at 3500 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch3295 :
    Segment Valid (sharpEstimate 1900)
      ⟨3295, 3260353634560292, 3260393550099137, 70344876078865, 70344876078989⟩
      ⟨3500, 3483879109733892, 3483920680466223, 74422413522765, 74422413522895⟩ := by
  apply
    sharp_batch (w := 103) (v := 1900) (by decide) (by decide) (by decide)
      (by
        intro _; norm_num only)
      0x301c0f060200802001c080600a 11
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
