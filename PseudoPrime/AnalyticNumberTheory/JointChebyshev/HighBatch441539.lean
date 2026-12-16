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

/-! # Packed joint certificate on [441539, 446539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 20 packed cells from the specified valid prefix at 441539.
The exit prefix at 446539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch441539 :
    Segment Valid (sharpEstimate 0)
      ⟨441539, 441586288667678169, 441589611114374059, 758160967129436, 758170675943213⟩
      ⟨446539, 446709666635591964, 446713004250775895, 758160967129436, 758170675943213⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x739b35fd4f41d0938cd1354bb2aca7254a33ccdd3a53146c42 20
  decide +kernel

/-- Weaken the sharp segment on [441539, 446539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch441539 :
    Segment Valid highEstimate
      ⟨441539, 441586288667678169, 441589611114374059, 758160967129436, 758170675943213⟩
      ⟨446539, 446709666635591964, 446713004250775895, 758160967129436, 758170675943213⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch441539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
