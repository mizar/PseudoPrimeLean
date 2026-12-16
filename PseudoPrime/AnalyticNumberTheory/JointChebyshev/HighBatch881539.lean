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

/-! # Packed joint certificate on [881539, 886539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 12 packed cells from the specified valid prefix at 881539.
The exit prefix at 886539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch881539 :
    Segment Valid (sharpEstimate 0)
      ⟨881539, 881909430338492309, 881915694672363901, 1032522688658498, 1032535178279526⟩
      ⟨886539, 886818139254799858, 886824436236879330, 1039369630891237, 1039382218633003⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x6719d66dc1665ad675f17add569cac 12
  decide +kernel

/-- Weaken the sharp segment on [881539, 886539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch881539 :
    Segment Valid highEstimate
      ⟨881539, 881909430338492309, 881915694672363901, 1032522688658498, 1032535178279526⟩
      ⟨886539, 886818139254799858, 886824436236879330, 1039369630891237, 1039382218633003⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch881539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
