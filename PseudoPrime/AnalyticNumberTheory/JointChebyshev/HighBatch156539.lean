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

/-! # Packed joint certificate on [156539, 161539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 23 packed cells from the specified valid prefix at 156539.
The exit prefix at 161539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch156539 :
    Segment Valid (sharpEstimate 0)
      ⟨156539, 156595255550532633, 156596572739483630, 450090008633458, 450095613867576⟩
      ⟨161539, 161579996956010881, 161581356023361584, 464465800923861, 464471490629316⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0xba3bcdd2249b294b52c4dd34ccb3a51f45cfb344e53fcfb34cc53ccec 23
  decide +kernel

/-- Weaken the sharp segment on [156539, 161539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch156539 :
    Segment Valid highEstimate
      ⟨156539, 156595255550532633, 156596572739483630, 450090008633458, 450095613867576⟩
      ⟨161539, 161579996956010881, 161581356023361584, 464465800923861, 464471490629316⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch156539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
