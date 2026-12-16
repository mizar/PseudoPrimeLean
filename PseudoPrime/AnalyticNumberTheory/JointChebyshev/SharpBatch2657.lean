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

/-! # Packed joint certificate on [2657, 3100) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 21 packed cells from the specified valid prefix at 2657.
The exit prefix at 3100 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch2657 :
    Segment Valid (sharpEstimate 1789)
      ⟨2657, 2624016843000490, 2624050214203841, 64765146252886, 64765146253001⟩
      ⟨3100, 3097355316838818, 3097393709094831, 68735438166433, 68735438166554⟩ := by
  apply
    sharp_batch (w := 222) (v := 1789) (by decide) (by decide) (by decide)
      (by
        intro _; norm_num only)
      0x101c0701c0e0601806c130541104c1505c170742107c2007c0c 21
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
