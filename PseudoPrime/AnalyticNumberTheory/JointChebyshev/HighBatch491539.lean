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

/-! # Packed joint certificate on [491539, 496539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 12 packed cells from the specified valid prefix at 491539.
The exit prefix at 496539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch491539 :
    Segment Valid (sharpEstimate 0)
      ⟨491539, 491558605298468616, 491562135455576305, 790807522475477, 790817582073658⟩
      ⟨496539, 496649842794941820, 496653379998464633, 795176969632206, 795187111413169⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x772036c18976dca715eb60d575c4c4 12
  decide +kernel

/-- Weaken the sharp segment on [491539, 496539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch491539 :
    Segment Valid highEstimate
      ⟨491539, 491558605298468616, 491562135455576305, 790807522475477, 790817582073658⟩
      ⟨496539, 496649842794941820, 496653379998464633, 795176969632206, 795187111413169⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch491539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
