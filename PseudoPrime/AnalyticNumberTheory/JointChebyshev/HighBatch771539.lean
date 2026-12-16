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

/-! # Packed joint certificate on [771539, 776539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 9 packed cells from the specified valid prefix at 771539.
The exit prefix at 776539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch771539 :
    Segment Valid (sharpEstimate 0)
      ⟨771539, 771564332433043628, 771570066296020882, 976099789998232, 976111948968637⟩
      ⟨776539, 776411802478420273, 776417541711842328, 982880847623670, 982893007239747⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x26a9de6191a5491663840eb 9
  decide +kernel

/-- Weaken the sharp segment on [771539, 776539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch771539 :
    Segment Valid highEstimate
      ⟨771539, 771564332433043628, 771570066296020882, 976099789998232, 976111948968637⟩
      ⟨776539, 776411802478420273, 776417541711842328, 982880847623670, 982893007239747⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch771539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
