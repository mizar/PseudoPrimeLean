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

/-! # Packed joint certificate on [351539, 356539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 38 packed cells from the specified valid prefix at 351539.
The exit prefix at 356539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch351539 :
    Segment Valid (sharpEstimate 0)
      ⟨351539, 351754154763738223, 351756956336323203, 655259656683198, 655267971326173⟩
      ⟨356539, 356781923285159961, 356784746846589057, 661644851080582, 661653167150248⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      (0x84a71fc691b47b1c45b18c410b0200ac7d1dc631244d174531546919c8f29456 +
        0x378e33b4b322cbd2a4ab34cc3314bf2 * 2 ^ 256)
      38
  decide +kernel

/-- Weaken the sharp segment on [351539, 356539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch351539 :
    Segment Valid highEstimate
      ⟨351539, 351754154763738223, 351756956336323203, 655259656683198, 655267971326173⟩
      ⟨356539, 356781923285159961, 356784746846589057, 661644851080582, 661653167150248⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch351539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
