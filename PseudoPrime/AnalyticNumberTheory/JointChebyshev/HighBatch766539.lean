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

/-! # Packed joint certificate on [766539, 771539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 9 packed cells from the specified valid prefix at 766539.
The exit prefix at 771539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch766539 :
    Segment Valid (sharpEstimate 0)
      ⟨766539, 766515860919167815, 766521545846317146, 969323284128657, 969335329903535⟩
      ⟨771539, 771564332433043628, 771570066296020882, 976099789998232, 976111948968637⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x25a91a1e8e2388ca2b8e5bb 9
  decide +kernel

/-- Weaken the sharp segment on [766539, 771539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch766539 :
    Segment Valid highEstimate
      ⟨766539, 766515860919167815, 766521545846317146, 969323284128657, 969335329903535⟩
      ⟨771539, 771564332433043628, 771570066296020882, 976099789998232, 976111948968637⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch766539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
