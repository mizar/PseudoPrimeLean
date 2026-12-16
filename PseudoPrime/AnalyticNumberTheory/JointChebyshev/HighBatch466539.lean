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

/-! # Packed joint certificate on [466539, 471539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 21 packed cells from the specified valid prefix at 466539.
The exit prefix at 471539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch466539 :
    Segment Valid (sharpEstimate 0)
      ⟨466539, 466250265461667456, 466253696779499100, 777716877009608, 777726748583835⟩
      ⟨471539, 471434476897369183, 471437918336622150, 777716877009608, 777726748583835⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0xc73409c2388f19c81274e93ad1e3e14547d37415124e56c620d5 21
  decide +kernel

/-- Weaken the sharp segment on [466539, 471539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch466539 :
    Segment Valid highEstimate
      ⟨466539, 466250265461667456, 466253696779499100, 777716877009608, 777726748583835⟩
      ⟨471539, 471434476897369183, 471437918336622150, 777716877009608, 777726748583835⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch466539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
