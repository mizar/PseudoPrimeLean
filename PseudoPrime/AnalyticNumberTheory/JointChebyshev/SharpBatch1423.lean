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

/-! # Packed joint certificate on [1423, 2657) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 52 packed cells from the specified valid prefix at 1423.
The exit prefix at 2657 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch1423 :
    Segment Valid (sharpEstimate 0)
      ⟨1423, 1392699616554902, 1392717814837628, 47137607493057, 47137607493143⟩
      ⟨2657, 2624016843000490, 2624050214203841, 64765146252886, 64765146253001⟩ := by
  apply
    sharp_batch (w := 617) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      (0x381e0741707816098170741e0781e0581603c120581908c1f05c260581003c03 +
        0xc060380d0541507414058180380e0641e0681907417074180481d0741e0380f0 * 2 ^ 256)
      52
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
