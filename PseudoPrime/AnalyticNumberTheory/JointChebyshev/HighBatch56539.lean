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

/-! # Packed joint certificate on [56539, 61539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 16 cells on [56539, 58150). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart56539 :
    Segment Valid (sharpEstimate 0)
      ⟨56539, 56557371116941355, 56557880493476111, 273859936122240, 273862672658375⟩
      ⟨58150, 58233739651170545, 58234257078281335, 284821195905362, 284824021917818⟩ := by
  apply
    sharp_batch (w := 806) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x2808d1c47318c5515c4f1947715c471645b12c53 16
  decide +kernel

/-- Check 19 cells on [58150, 59398). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart58150 :
    Segment Valid (sharpEstimate 0)
      ⟨58150, 58233739651170545, 58234257078281335, 284821195905362, 284824021917818⟩
      ⟨59398, 59519670426704537, 59520195476251918, 285919808194029, 285922634206487⟩ := by
  apply
    sharp_batch (w := 624) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x3b07c451042f0c4410ec531148b1bc490e44108c2512c29 19
  decide +kernel

/-- Check 23 cells on [59398, 60100). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart59398 :
    Segment Valid (sharpEstimate 0)
      ⟨59398, 59519670426704537, 59520195476251918, 285919808194029, 285922634206487⟩
      ⟨60100, 60201515708705398, 60202042120499595, 285919808194029, 285922634206487⟩ := by
  apply
    sharp_batch (w := 351) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x290681c03c2b0d427044170340f04c090440702c0502c170b44713447 23
  decide +kernel

/-- Check 15 cells on [60100, 61539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart60100 :
    Segment Valid (sharpEstimate 0)
      ⟨60100, 60201515708705398, 60202042120499595, 285919808194029, 285922634206487⟩
      ⟨61539, 61556418269392894, 61556951470195781, 285919808194029, 285922634206487⟩ := by
  apply
    sharp_batch (w := 719) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x2f10c470fc5917c6b1645317c591e4a12ac4c 15
  decide +kernel

/-- Replay 73 packed cells from the specified valid prefix at 56539.
Join the checked segments at their common edges to obtain the exit at 61539. -/
public theorem sharpBatch56539 :
    Segment Valid (sharpEstimate 0)
      ⟨56539, 56557371116941355, 56557880493476111, 273859936122240, 273862672658375⟩
      ⟨61539, 61556418269392894, 61556951470195781, 285919808194029, 285922634206487⟩ := by
  exact
    segment_comp (segment_comp sharpPart56539 sharpPart58150)
      (segment_comp sharpPart59398 sharpPart60100)

/-- Weaken the sharp segment on [56539, 61539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch56539 :
    Segment Valid highEstimate
      ⟨56539, 56557371116941355, 56557880493476111, 273859936122240, 273862672658375⟩
      ⟨61539, 61556418269392894, 61556951470195781, 285919808194029, 285922634206487⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch56539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
