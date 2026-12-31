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

/-! # Packed joint certificate on [21539, 26539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 23 cells on [21539, 23563). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart21539 :
    Segment Valid (sharpEstimate 1938)
      ⟨21539, 21517387920455064, 21517611333191912, 171201049835284, 171202440239984⟩
      ⟨23563, 23561888976589247, 23562129557444751, 181222273141014, 181223891814542⟩ := by
  apply
    sharp_batch (w := 1012) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x521cc5d18c641604514c5b18c651ac59164651342f11c311444119468 23
  decide +kernel

/-- Check 24 cells on [23563, 24498). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart23563 :
    Segment Valid (sharpEstimate 1938)
      ⟨23563, 23561888976589247, 23562129557444751, 181222273141014, 181223891814542⟩
      ⟨24498, 24543571647078460, 24543818648618109, 184589568970996, 184591187644529⟩ := by
  apply
    sharp_batch (w := 468) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x1885313c410fc3d0cc1f0240702c040301102c100600f02c1d0dc350bc3b 24
  decide +kernel

/-- Check 20 cells on [24498, 26539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart24498 :
    Segment Valid (sharpEstimate 1938)
      ⟨24498, 24543571647078460, 24543818648618109, 184589568970996, 184591187644529⟩
      ⟨26539, 26527428612908453, 26527688716979515, 189645814688954, 189647453908190⟩ := by
  apply
    sharp_batch (w := 1020) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0xcc4f194711b06e194641bc6f1bc641bc65194791946518c5a 20
  decide +kernel

/-- Replay 67 packed cells from the specified valid prefix at 21539.
Join the checked segments at their common edges to obtain the exit at 26539. -/
public theorem sharpBatch21539 :
    Segment Valid (sharpEstimate 1938)
      ⟨21539, 21517387920455064, 21517611333191912, 171201049835284, 171202440239984⟩
      ⟨26539, 26527428612908453, 26527688716979515, 189645814688954, 189647453908190⟩ := by
  exact segment_comp sharpPart21539 (segment_comp sharpPart23563 sharpPart24498)

/-- Weaken the sharp segment on [21539, 26539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch21539 :
    Segment Valid highEstimate
      ⟨21539, 21517387920455064, 21517611333191912, 171201049835284, 171202440239984⟩
      ⟨26539, 26527428612908453, 26527688716979515, 189645814688954, 189647453908190⟩ := by
  exact sharp_to_high sharpBatch21539

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
