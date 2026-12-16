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

/-! # Packed joint certificate on [446539, 451539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 13 packed cells from the specified valid prefix at 446539.
The exit prefix at 451539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch446539 :
    Segment Valid (sharpEstimate 0)
      ⟨446539, 446709666635591964, 446713004250775895, 758160967129436, 758170675943213⟩
      ⟨451539, 451642371235837931, 451645740542203779, 758160967129436, 758170675943213⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x17257da36d5ff6b9927b99e6152d51c8e 13
  decide +kernel

/-- Weaken the sharp segment on [446539, 451539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch446539 :
    Segment Valid highEstimate
      ⟨446539, 446709666635591964, 446713004250775895, 758160967129436, 758170675943213⟩
      ⟨451539, 451642371235837931, 451645740542203779, 758160967129436, 758170675943213⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch446539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
