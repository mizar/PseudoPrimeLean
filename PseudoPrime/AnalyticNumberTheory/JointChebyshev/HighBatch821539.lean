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

/-! # Packed joint certificate on [821539, 826539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 12 packed cells from the specified valid prefix at 821539.
The exit prefix at 826539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch821539 :
    Segment Valid (sharpEstimate 0)
      ⟨821539, 821588046766904406, 821594041367152941, 996452017626611, 996464214691058⟩
      ⟨826539, 826800389560951416, 826806391435947923, 1005208069614610, 1005220342038805⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x9ca11825e96adf76856951d574f480 12
  decide +kernel

/-- Weaken the sharp segment on [821539, 826539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch821539 :
    Segment Valid highEstimate
      ⟨821539, 821588046766904406, 821594041367152941, 996452017626611, 996464214691058⟩
      ⟨826539, 826800389560951416, 826806391435947923, 1005208069614610, 1005220342038805⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch821539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
