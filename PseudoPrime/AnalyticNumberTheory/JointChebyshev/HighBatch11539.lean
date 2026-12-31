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

/-! # Packed joint certificate on [11539, 16539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 24 cells on [11539, 12461). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart11539 :
    Segment Valid (sharpEstimate 1938)
      ⟨11539, 11521820701190191, 11521949081268747, 131327986379440, 131328717576433⟩
      ⟨12461, 12440828571614412, 12440963386587610, 139154828214801, 139155602278748⟩ := by
  apply
    sharp_batch (w := 461) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0xe83806c1b06c1c020080481206c250741c0b8380e037108250e02e09030 24
  decide +kernel

/-- Check 22 cells on [12461, 13912). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart12461 :
    Segment Valid (sharpEstimate 1938)
      ⟨12461, 12440828571614412, 12440963386587610, 139154828214801, 139155602278748⟩
      ⟨13912, 13934825436650364, 13934970653868553, 143882215797824, 143883029721473⟩ := by
  apply
    sharp_batch (w := 726) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0xe0450fc3b10c3b12c3d0d4410ec391242f11c41164451244513435 22
  decide +kernel

/-- Check 22 cells on [13912, 15194). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart13912 :
    Segment Valid (sharpEstimate 1938)
      ⟨13912, 13934825436650364, 13934970653868553, 143882215797824, 143883029721473⟩
      ⟨15194, 15183525380041014, 15183677482718081, 146280111070619, 146280924994272⟩ := by
  apply
    sharp_batch (w := 641) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x14c501544b0bc260941c070250bc260942f0e4300e856148630e442 22
  decide +kernel

/-- Check 23 cells on [15194, 16539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart15194 :
    Segment Valid (sharpEstimate 1938)
      ⟨15194, 15183525380041014, 15183677482718081, 146280111070619, 146280924994272⟩
      ⟨16539, 16544435023027948, 16544593292855358, 153426883084412, 153427728502157⟩ := by
  apply
    sharp_batch (w := 672) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x4d12c400e84d134310e4310743c0a0330f43509c3b0ac4510c4d1440a 23
  decide +kernel

/-- Replay 91 packed cells from the specified valid prefix at 11539.
Join the checked segments at their common edges to obtain the exit at 16539. -/
public theorem sharpBatch11539 :
    Segment Valid (sharpEstimate 1938)
      ⟨11539, 11521820701190191, 11521949081268747, 131327986379440, 131328717576433⟩
      ⟨16539, 16544435023027948, 16544593292855358, 153426883084412, 153427728502157⟩ := by
  exact
    segment_comp (segment_comp sharpPart11539 sharpPart12461)
      (segment_comp sharpPart13912 sharpPart15194)

/-- Weaken the sharp segment on [11539, 16539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch11539 :
    Segment Valid highEstimate
      ⟨11539, 11521820701190191, 11521949081268747, 131327986379440, 131328717576433⟩
      ⟨16539, 16544435023027948, 16544593292855358, 153426883084412, 153427728502157⟩ := by
  exact sharp_to_high sharpBatch11539

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
