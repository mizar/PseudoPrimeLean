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

/-! # Packed joint certificate on [436539, 441539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 13 packed cells from the specified valid prefix at 436539.
The exit prefix at 441539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch436539 :
    Segment Valid (sharpEstimate 0)
      ⟨436539, 436733609062523898, 436736905534581059, 751667213436352, 751676893203048⟩
      ⟨441539, 441586288667678169, 441589611114374059, 758160967129436, 758170675943213⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1224d54956db1675d175db17259d5c502 13
  decide +kernel

/-- Weaken the sharp segment on [436539, 441539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch436539 :
    Segment Valid highEstimate
      ⟨436539, 436733609062523898, 436736905534581059, 751667213436352, 751676893203048⟩
      ⟨441539, 441586288667678169, 441589611114374059, 758160967129436, 758170675943213⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch436539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
