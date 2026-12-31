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

/-- Check 11 cells on [96539, 98226). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart96539 :
    Segment Valid (sharpEstimate 0)
      ⟨96539, 96648815437795990, 96649678592660318, 354688711387439, 354692955040586⟩
      ⟨98226, 98222427806888778, 98223301948211282, 366174703478599, 366179217373799⟩ := by
  apply
    sharp_batch (w := 844) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x821cc77190942a4ab254c129cd7 11
  decide +kernel

/-- Check 9 cells on [98226, 99922). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart98226 :
    Segment Valid (sharpEstimate 0)
      ⟨98226, 98222427806888778, 98223301948211282, 366174703478599, 366179217373799⟩
      ⟨99922, 99982478059664003, 99983360079015532, 366174703478599, 366179217373799⟩ := by
  apply
    sharp_batch (w := 848) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0xd736cdd304a129cab2cca1 9
  decide +kernel

/-- Check 8 cells on [99922, 101539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart99922 :
    Segment Valid (sharpEstimate 0)
      ⟨99922, 99982478059664003, 99983360079015532, 366174703478599, 366179217373799⟩
      ⟨101539, 101601127196570818, 101602017656699515, 371933603896840, 371938246202635⟩ := by
  apply
    sharp_batch (w := 808) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x334e32ccd13bccf32c8c 8
  decide +kernel

/-- Replay 28 packed cells from the specified valid prefix at 96539.
Join the checked segments at their common edges to obtain the exit at 101539. -/
public theorem sharpBatch96539 :
    Segment Valid (sharpEstimate 0)
      ⟨96539, 96648815437795990, 96649678592660318, 354688711387439, 354692955040586⟩
      ⟨101539, 101601127196570818, 101602017656699515, 371933603896840, 371938246202635⟩ := by
  exact segment_comp sharpPart96539 (segment_comp sharpPart98226 sharpPart99922)

/-- Weaken the sharp segment on [96539, 101539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch96539 :
    Segment Valid highEstimate
      ⟨96539, 96648815437795990, 96649678592660318, 354688711387439, 354692955040586⟩
      ⟨101539, 101601127196570818, 101602017656699515, 371933603896840, 371938246202635⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch96539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
