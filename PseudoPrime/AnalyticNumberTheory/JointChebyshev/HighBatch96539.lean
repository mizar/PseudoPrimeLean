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

/-! # Packed joint certificate on [96539, 101539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 28 packed cells from the specified valid prefix at 96539.
The exit prefix at 101539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch96539 :
    Segment Valid (sharpEstimate 0)
      ⟨96539, 96648815437795990, 96649678592660318, 354688711387439, 354692955040586⟩
      ⟨101539, 101601127196570818, 101602017656699515, 371933603896840, 371938246202635⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      (0xdc64250a92ac95304a735cd736cdd304a129cab2cca1334e32ccd13bccf32c8c + 0x208731 * 2 ^ 256) 28
  decide +kernel

/-- Weaken the sharp segment on [96539, 101539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch96539 :
    Segment Valid highEstimate
      ⟨96539, 96648815437795990, 96649678592660318, 354688711387439, 354692955040586⟩
      ⟨101539, 101601127196570818, 101602017656699515, 371933603896840, 371938246202635⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch96539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
