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

/-- Check 16 cells on [36539, 38166). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart36539 :
    Segment Valid (sharpEstimate 1938)
      ⟨36539, 36515041254833651, 36515384263520497, 227341083034046, 227343370272661⟩
      ⟨38166, 38141411388710311, 38141776778025924, 232603773176032, 232606073978024⟩ := by
  apply
    sharp_batch (w := 814) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x1c07d1dc611646f1c46d1743d0fc371bc5f19c9b 16
  decide +kernel

/-- Check 14 cells on [38166, 39886). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart38166 :
    Segment Valid (sharpEstimate 1938)
      ⟨38166, 38141411388710311, 38141776778025924, 232603773176032, 232606073978024⟩
      ⟨39886, 39917531027546576, 39917918477265929, 243180280503640, 243182711459752⟩ := by
  apply
    sharp_batch (w := 860) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x1c47f220541787e20c891cc7f21c8a23865 14
  decide +kernel

/-- Check 15 cells on [39886, 41539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart39886 :
    Segment Valid (sharpEstimate 1938)
      ⟨39886, 39917531027546576, 39917918477265929, 243180280503640, 243182711459752⟩
      ⟨41539, 41499131825914016, 41499532330518635, 243180280503640, 243182711459752⟩ := by
  apply
    sharp_batch (w := 826) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x7d22483254691d0691285417855150692286a 15
  decide +kernel

/-- Replay 45 packed cells from the specified valid prefix at 36539.
Join the checked segments at their common edges to obtain the exit at 41539. -/
public theorem sharpBatch36539 :
    Segment Valid (sharpEstimate 1938)
      ⟨36539, 36515041254833651, 36515384263520497, 227341083034046, 227343370272661⟩
      ⟨41539, 41499131825914016, 41499532330518635, 243180280503640, 243182711459752⟩ := by
  exact segment_comp sharpPart36539 (segment_comp sharpPart38166 sharpPart39886)

/-- Weaken the sharp segment on [36539, 41539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch36539 :
    Segment Valid highEstimate
      ⟨36539, 36515041254833651, 36515384263520497, 227341083034046, 227343370272661⟩
      ⟨41539, 41499131825914016, 41499532330518635, 243180280503640, 243182711459752⟩ := by
  exact sharp_to_high sharpBatch36539

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
