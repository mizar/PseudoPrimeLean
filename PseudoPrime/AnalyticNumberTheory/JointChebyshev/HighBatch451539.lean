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

/-! # Packed joint certificate on [451539, 456539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 13 packed cells from the specified valid prefix at 451539.
The exit prefix at 456539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch451539 :
    Segment Valid (sharpEstimate 0)
      ⟨451539, 451642371235837931, 451645740542203779, 758160967129436, 758170675943213⟩
      ⟨456539, 456442439456991137, 456445821762249399, 764672712457974, 764682422378976⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x14c51d8181dae64da06b57957dba6b493 13
  decide +kernel

/-- Weaken the sharp segment on [451539, 456539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch451539 :
    Segment Valid highEstimate
      ⟨451539, 451642371235837931, 451645740542203779, 758160967129436, 758170675943213⟩
      ⟨456539, 456442439456991137, 456445821762249399, 764672712457974, 764682422378976⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch451539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
