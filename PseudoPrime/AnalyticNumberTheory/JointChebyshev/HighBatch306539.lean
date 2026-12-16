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

/-! # Packed joint certificate on [306539, 311539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 22 packed cells from the specified valid prefix at 306539.
The exit prefix at 311539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch306539 :
    Segment Valid (sharpEstimate 0)
      ⟨306539, 306454995417763145, 306457397240772409, 617179685752607, 617187194586000⟩
      ⟨311539, 311264949902066446, 311267422545720665, 623502246523567, 623510040891681⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x4dd144c1544bcd52f4bd38cbc358f0420f0358c32f4bd388ca25c72 22
  decide +kernel

/-- Weaken the sharp segment on [306539, 311539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch306539 :
    Segment Valid highEstimate
      ⟨306539, 306454995417763145, 306457397240772409, 617179685752607, 617187194586000⟩
      ⟨311539, 311264949902066446, 311267422545720665, 623502246523567, 623510040891681⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch306539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
