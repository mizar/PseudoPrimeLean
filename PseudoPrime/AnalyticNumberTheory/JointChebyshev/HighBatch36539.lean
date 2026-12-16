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

/-! # Packed joint certificate on [36539, 41539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 45 packed cells from the specified valid prefix at 36539.
The exit prefix at 41539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch36539 :
    Segment Valid (sharpEstimate 1938)
      ⟨36539, 36515041254833651, 36515384263520497, 227341083034046, 227343370272661⟩
      ⟨41539, 41499131825914016, 41499532330518635, 243180280503640, 243182711459752⟩ := by
  apply
    sharp_batch (w := 2500) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _; norm_num only)
      (0x505e1f883224731fc872288e1947d22483254691d0691285417855150692286a +
        0x701f477184591bc711b45d0f43f0dc6f17c6726c711fc881 * 2 ^ 256)
      45
  decide +kernel

/-- Weaken the sharp segment on [36539, 41539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch36539 :
    Segment Valid highEstimate
      ⟨36539, 36515041254833651, 36515384263520497, 227341083034046, 227343370272661⟩
      ⟨41539, 41499131825914016, 41499532330518635, 243180280503640, 243182711459752⟩ := by
  exact sharp_to_high sharpBatch36539

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
