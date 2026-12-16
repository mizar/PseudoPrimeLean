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

/-! # Packed joint certificate on [321539, 326539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 17 packed cells from the specified valid prefix at 321539.
The exit prefix at 326539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch321539 :
    Segment Valid (sharpEstimate 0)
      ⟨321539, 321593397510605728, 321595949965862868, 629835526100654, 629843334818269⟩
      ⟨326539, 326618065632642258, 326620662106426693, 642526791887481, 642534922671444⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x13248d3f4dd3b5856765d7955d1d49cff394cb53402 17
  decide +kernel

/-- Weaken the sharp segment on [321539, 326539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch321539 :
    Segment Valid highEstimate
      ⟨321539, 321593397510605728, 321595949965862868, 629835526100654, 629843334818269⟩
      ⟨326539, 326618065632642258, 326620662106426693, 642526791887481, 642534922671444⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch321539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
