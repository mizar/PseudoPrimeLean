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

/-! # Packed joint certificate on [471539, 476539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 13 packed cells from the specified valid prefix at 471539.
The exit prefix at 476539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch471539 :
    Segment Valid (sharpEstimate 0)
      ⟨471539, 471434476897369183, 471437918336622150, 777716877009608, 777726748583835⟩
      ⟨476539, 476622914592591850, 476626382889250586, 777716877009608, 777726748583835⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x18f6edbc6517a68994685af6b9726143c 13
  decide +kernel

/-- Weaken the sharp segment on [471539, 476539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch471539 :
    Segment Valid highEstimate
      ⟨471539, 471434476897369183, 471437918336622150, 777716877009608, 777726748583835⟩
      ⟨476539, 476622914592591850, 476626382889250586, 777716877009608, 777726748583835⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch471539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
