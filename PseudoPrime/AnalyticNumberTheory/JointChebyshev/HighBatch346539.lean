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

/-! # Packed joint certificate on [346539, 351539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 20 packed cells from the specified valid prefix at 346539.
The exit prefix at 351539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch346539 :
    Segment Valid (sharpEstimate 0)
      ⟨346539, 346700011368420178, 346702767638907207, 655259656683198, 655267971326173⟩
      ⟨351539, 351754154763738223, 351756956336323203, 655259656683198, 655267971326173⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x3791f3351345ce53ccef3c511494e5414d13f52c478d73ccc6 20
  decide +kernel

/-- Weaken the sharp segment on [346539, 351539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch346539 :
    Segment Valid highEstimate
      ⟨346539, 346700011368420178, 346702767638907207, 655259656683198, 655267971326173⟩
      ⟨351539, 351754154763738223, 351756956336323203, 655259656683198, 655267971326173⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch346539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
