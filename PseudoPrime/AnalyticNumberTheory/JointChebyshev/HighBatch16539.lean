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

/-! # Packed joint certificate on [16539, 21539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 17 cells on [16539, 18032). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart16539 :
    Segment Valid (sharpEstimate 1938)
      ⟨16539, 16544435023027948, 16544593292855358, 153426883084412, 153427728502157⟩
      ⟨18032, 18024619642602260, 18024801183774436, 160247986339174, 160249106415134⟩ := by
  apply
    sharp_batch (w := 747) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x5a11c6c1404d1346a1385b11056164551646115c61 17
  decide +kernel

/-- Check 20 cells on [18032, 19218). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart18032 :
    Segment Valid (sharpEstimate 1938)
      ⟨18032, 18024619642602260, 18024801183774436, 160247986339174, 160249106415134⟩
      ⟨19218, 19150131811260512, 19150326611263352, 165167967133207, 165169114242048⟩ := by
  apply
    sharp_batch (w := 593) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x15c4d0e4360e83d0bc290ec5715465128440bc280e81d04c11 20
  decide +kernel

/-- Check 21 cells on [19218, 20276). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart19218 :
    Segment Valid (sharpEstimate 1938)
      ⟨19218, 19150131811260512, 19150326611263352, 165167967133207, 165169114242048⟩
      ⟨20276, 20263902970926482, 20264111218811933, 171201049835284, 171202440239984⟩ := by
  apply
    sharp_batch (w := 529) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x1d07826074180241204c1d0e858160320ec3a0e8310ec4d11463 21
  decide +kernel

/-- Check 17 cells on [20276, 21539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart20276 :
    Segment Valid (sharpEstimate 1938)
      ⟨20276, 20263902970926482, 20264111218811933, 171201049835284, 171202440239984⟩
      ⟨21539, 21517387920455064, 21517611333191912, 171201049835284, 171202440239984⟩ := by
  apply
    sharp_batch (w := 631) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x5918859188450ec4e0c43b0ec59110591144513c24 17
  decide +kernel

/-- Replay 75 packed cells from the specified valid prefix at 16539.
Join the checked segments at their common edges to obtain the exit at 21539. -/
public theorem sharpBatch16539 :
    Segment Valid (sharpEstimate 1938)
      ⟨16539, 16544435023027948, 16544593292855358, 153426883084412, 153427728502157⟩
      ⟨21539, 21517387920455064, 21517611333191912, 171201049835284, 171202440239984⟩ := by
  exact
    segment_comp (segment_comp sharpPart16539 sharpPart18032)
      (segment_comp sharpPart19218 sharpPart20276)

/-- Weaken the sharp segment on [16539, 21539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch16539 :
    Segment Valid highEstimate
      ⟨16539, 16544435023027948, 16544593292855358, 153426883084412, 153427728502157⟩
      ⟨21539, 21517387920455064, 21517611333191912, 171201049835284, 171202440239984⟩ := by
  exact sharp_to_high sharpBatch16539

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
