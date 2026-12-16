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

/-! # Packed joint certificate on [486539, 491539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 13 packed cells from the specified valid prefix at 486539.
The exit prefix at 491539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch486539 :
    Segment Valid (sharpEstimate 0)
      ⟨486539, 486351290299917030, 486354791375405153, 784255016805820, 784264897886886⟩
      ⟨491539, 491558605298468616, 491562135455576305, 790807522475477, 790817582073658⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1435856155188651bd6f5bd7c5e479016 13
  decide +kernel

/-- Weaken the sharp segment on [486539, 491539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch486539 :
    Segment Valid highEstimate
      ⟨486539, 486351290299917030, 486354791375405153, 784255016805820, 784264897886886⟩
      ⟨491539, 491558605298468616, 491562135455576305, 790807522475477, 790817582073658⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch486539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
