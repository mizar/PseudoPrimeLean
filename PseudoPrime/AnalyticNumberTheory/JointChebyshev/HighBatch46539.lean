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

/-! # Packed joint certificate on [46539, 51539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 17 cells on [46539, 48182). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart46539 :
    Segment Valid (sharpEstimate 0)
      ⟨46539, 46486299092317656, 46486745158536790, 248532137647683, 248534672616378⟩
      ⟨48182, 48111874867254095, 48112334520844328, 248532137647683, 248534672616378⟩ := by
  apply
    sharp_batch (w := 822) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x641ac7622c54100601005512c40180601ac751d860 17
  decide +kernel

/-- Check 17 cells on [48182, 49826). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart48182 :
    Segment Valid (sharpEstimate 0)
      ⟨48182, 48111874867254095, 48112334520844328, 248532137647683, 248534672616378⟩
      ⟨49826, 49812861754064099, 49813330958485041, 253939308582457, 253941936526368⟩ := by
  apply
    sharp_batch (w := 822) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x561284b12c5515456100601ac56180801b07623076 17
  decide +kernel

/-- Check 14 cells on [49826, 51539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart49826 :
    Segment Valid (sharpEstimate 0)
      ⟨49826, 49812861754064099, 49813330958485041, 253939308582457, 253941936526368⟩
      ⟨51539, 51522757957835874, 51523239117218398, 262975175719775, 262977893348012⟩ := by
  apply
    sharp_batch (w := 856) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x2448c2789529c971e86c1d86112c6b18042 14
  decide +kernel

/-- Replay 48 packed cells from the specified valid prefix at 46539.
Join the checked segments at their common edges to obtain the exit at 51539. -/
public theorem sharpBatch46539 :
    Segment Valid (sharpEstimate 0)
      ⟨46539, 46486299092317656, 46486745158536790, 248532137647683, 248534672616378⟩
      ⟨51539, 51522757957835874, 51523239117218398, 262975175719775, 262977893348012⟩ := by
  exact segment_comp sharpPart46539 (segment_comp sharpPart48182 sharpPart49826)

/-- Weaken the sharp segment on [46539, 51539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch46539 :
    Segment Valid highEstimate
      ⟨46539, 46486299092317656, 46486745158536790, 248532137647683, 248534672616378⟩
      ⟨51539, 51522757957835874, 51523239117218398, 262975175719775, 262977893348012⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch46539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
