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

/-! # Packed joint certificate on [31539, 36539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 22 cells on [31539, 33043). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart31539 :
    Segment Valid (sharpEstimate 1938)
      ⟨31539, 31490795457507930, 31491082208347120, 211009782613755, 211011781826428⟩
      ⟨33043, 33048956920950034, 33049250097132814, 222088810944469, 222090970863021⟩ := by
  apply
    sharp_batch (w := 752) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x13852148520f4290501e04c180a8330cc3d0cc481745d1f0711b068 22
  decide +kernel

/-- Check 18 cells on [33043, 34756). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart33043 :
    Segment Valid (sharpEstimate 1938)
      ⟨33043, 33048956920950034, 33049250097132814, 222088810944469, 222090970863021⟩
      ⟨34756, 34811803048905625, 34812126836603806, 222088810944469, 222090970863021⟩ := by
  apply
    sharp_batch (w := 857) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x1d0851c47b14c5f13441124631cc711646913c4b12445 18
  decide +kernel

/-- Check 17 cells on [34756, 36539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart34756 :
    Segment Valid (sharpEstimate 1938)
      ⟨34756, 34811803048905625, 34812126836603806, 222088810944469, 222090970863021⟩
      ⟨36539, 36515041254833651, 36515384263520497, 227341083034046, 227343370272661⟩ := by
  apply
    sharp_batch (w := 891) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x5512c6b16467194631ac552646b1cc7d220721cc32 17
  decide +kernel

/-- Replay 57 packed cells from the specified valid prefix at 31539.
Join the checked segments at their common edges to obtain the exit at 36539. -/
public theorem sharpBatch31539 :
    Segment Valid (sharpEstimate 1938)
      ⟨31539, 31490795457507930, 31491082208347120, 211009782613755, 211011781826428⟩
      ⟨36539, 36515041254833651, 36515384263520497, 227341083034046, 227343370272661⟩ := by
  exact segment_comp sharpPart31539 (segment_comp sharpPart33043 sharpPart34756)

/-- Weaken the sharp segment on [31539, 36539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch31539 :
    Segment Valid highEstimate
      ⟨31539, 31490795457507930, 31491082208347120, 211009782613755, 211011781826428⟩
      ⟨36539, 36515041254833651, 36515384263520497, 227341083034046, 227343370272661⟩ := by
  exact sharp_to_high sharpBatch31539

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
