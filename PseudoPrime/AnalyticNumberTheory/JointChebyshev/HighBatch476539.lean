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

/-! # Packed joint certificate on [476539, 481539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 12 packed cells from the specified valid prefix at 476539.
The exit prefix at 481539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch476539 :
    Segment Valid (sharpEstimate 0)
      ⟨476539, 476622914592591850, 476626382889250586, 777716877009608, 777726748583835⟩
      ⟨481539, 481599705875598538, 481603188962441608, 784255016805820, 784264897886886⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x6d215709d66d5ab775a95edb566c6a 12
  decide +kernel

/-- Weaken the sharp segment on [476539, 481539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch476539 :
    Segment Valid highEstimate
      ⟨476539, 476622914592591850, 476626382889250586, 777716877009608, 777726748583835⟩
      ⟨481539, 481599705875598538, 481603188962441608, 784255016805820, 784264897886886⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch476539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
