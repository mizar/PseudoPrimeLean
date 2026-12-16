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

/-! # Packed joint certificate on [3100, 3295) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 11 packed cells from the specified valid prefix at 3100.
The exit prefix at 3295 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch3100 :
    Segment Valid (sharpEstimate 1868)
      ⟨3100, 3097355316838818, 3097393709094831, 68735438166433, 68735438166554⟩
      ⟨3295, 3260353634560292, 3260393550099137, 70344876078865, 70344876078989⟩ := by
  apply
    sharp_batch (w := 97) (v := 1868) (by decide) (by decide) (by decide)
      (by
        intro _; norm_num only)
      0x2005c070200f03c1005c0803c16 11
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
