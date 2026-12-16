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

/-! # Packed joint certificate on [461539, 466539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 28 packed cells from the specified valid prefix at 461539.
The exit prefix at 466539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch461539 :
    Segment Valid (sharpEstimate 0)
      ⟨461539, 461324724473296167, 461328128623490929, 771190383594335, 771200121195691⟩
      ⟨466539, 466250265461667456, 466253696779499100, 777716877009608, 777726748583835⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      (0xa0a91d082270c22a44d138671d4812088126c9c2d8b5310d041138479054109e + 0x43cdd2 * 2 ^ 256) 28
  decide +kernel

/-- Weaken the sharp segment on [461539, 466539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch461539 :
    Segment Valid highEstimate
      ⟨461539, 461324724473296167, 461328128623490929, 771190383594335, 771200121195691⟩
      ⟨466539, 466250265461667456, 466253696779499100, 777716877009608, 777726748583835⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch461539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
