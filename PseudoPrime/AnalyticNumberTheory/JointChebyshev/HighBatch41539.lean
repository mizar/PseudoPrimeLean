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

/-! # Packed joint certificate on [41539, 46539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 19 cells on [41539, 42978). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart41539 :
    Segment Valid (sharpEstimate 0)
      ⟨41539, 41499131825914016, 41499532330518635, 243180280503640, 243182711459752⟩
      ⟨42978, 43086186782332605, 43086606268810329, 243180280503640, 243182711459752⟩ := by
  apply
    sharp_batch (w := 720) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x732547e1fc7d1bc611042d0f44d0d4270ac29074290a423 19
  decide +kernel

/-- Check 17 cells on [42978, 44646). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart42978 :
    Segment Valid (sharpEstimate 0)
      ⟨42978, 43086186782332605, 43086606268810329, 243180280503640, 243182711459752⟩
      ⟨44646, 44673399069488583, 44673830511509721, 248532137647683, 248534672616378⟩ := by
  apply
    sharp_batch (w := 834) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x2108c2b0e43714c6f2246d204a01fc761646d23473 17
  decide +kernel

/-- Check 15 cells on [44646, 46539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart44646 :
    Segment Valid (sharpEstimate 0)
      ⟨44646, 44673399069488583, 44673830511509721, 248532137647683, 248534672616378⟩
      ⟨46539, 46486299092317656, 46486745158536790, 248532137647683, 248534672616378⟩ := by
  apply
    sharp_batch (w := 946) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x7b1cc5f2248d22c9925095258751a8761d446 15
  decide +kernel

/-- Replay 51 packed cells from the specified valid prefix at 41539.
Join the checked segments at their common edges to obtain the exit at 46539. -/
public theorem sharpBatch41539 :
    Segment Valid (sharpEstimate 0)
      ⟨41539, 41499131825914016, 41499532330518635, 243180280503640, 243182711459752⟩
      ⟨46539, 46486299092317656, 46486745158536790, 248532137647683, 248534672616378⟩ := by
  exact segment_comp sharpPart41539 (segment_comp sharpPart42978 sharpPart44646)

/-- Weaken the sharp segment on [41539, 46539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch41539 :
    Segment Valid highEstimate
      ⟨41539, 41499131825914016, 41499532330518635, 243180280503640, 243182711459752⟩
      ⟨46539, 46486299092317656, 46486745158536790, 248532137647683, 248534672616378⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch41539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
