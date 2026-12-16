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

/-! # Packed joint certificate on [431539, 436539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 15 packed cells from the specified valid prefix at 431539.
The exit prefix at 436539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch431539 :
    Segment Valid (sharpEstimate 0)
      ⟨431539, 431443924113567568, 431447191929929561, 745176489933631, 745186159243371⟩
      ⟨436539, 436733609062523898, 436736905534581059, 751667213436352, 751676893203048⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x176679c26fd996e5636154d454ef3a4f34b450 15
  decide +kernel

/-- Weaken the sharp segment on [431539, 436539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch431539 :
    Segment Valid highEstimate
      ⟨431539, 431443924113567568, 431447191929929561, 745176489933631, 745186159243371⟩
      ⟨436539, 436733609062523898, 436736905534581059, 751667213436352, 751676893203048⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch431539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
