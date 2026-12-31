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

/-! # Packed joint certificate on [3500, 6539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 20 cells on [3500, 4211). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart3500 :
    Segment Valid (sharpEstimate 1931)
      ⟨3500, 3483879109733892, 3483920680466223, 74422413522765, 74422413522895⟩
      ⟨4211, 4198256382399488, 4198302898795247, 79226434567492, 79226434567630⟩ := by
  apply
    sharp_batch (w := 355) (v := 1931) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x5c0f080290a4260742708c2b08c2305c2d07c2308c2307434 20
  decide +kernel

/-- Check 20 cells on [4211, 5020). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart4211 :
    Segment Valid (sharpEstimate 1931)
      ⟨4211, 4198256382399488, 4198302898795247, 79226434567492, 79226434567630⟩
      ⟨5020, 5023515151544620, 5023574411681624, 86264339384509, 86264454168866⟩ := by
  apply
    sharp_batch (w := 405) (v := 1931) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0xa01d0b02d0c4300a42c0a8290a82d0dc2a0c8180441208428 20
  decide +kernel

/-- Check 20 cells on [5020, 5748). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart5020 :
    Segment Valid (sharpEstimate 1931)
      ⟨5020, 5023515151544620, 5023574411681624, 86264339384509, 86264454168866⟩
      ⟨5748, 5753856416396515, 5753923812478850, 94817476857302, 94817790133108⟩ := by
  apply
    sharp_batch (w := 364) (v := 1931) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0xd4250d4250a82b0882106408040110642b0882c0c8180ac2f 20
  decide +kernel

/-- Check 19 cells on [5748, 6539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart5748 :
    Segment Valid (sharpEstimate 1931)
      ⟨5748, 5753856416396515, 5753923812478850, 94817476857302, 94817790133108⟩
      ⟨6539, 6525660194961613, 6525735033785668, 99186924014031, 99187319472619⟩ := by
  apply
    sharp_batch (w := 395) (v := 1931) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x390ac1b05c231102c0ac330d02b0b025074130441d0b841 19
  decide +kernel

/-- Replay 79 packed cells from the specified valid prefix at 3500.
Join the checked segments at their common edges to obtain the exit at 6539. -/
public theorem sharpBatch3500 :
    Segment Valid (sharpEstimate 1931)
      ⟨3500, 3483879109733892, 3483920680466223, 74422413522765, 74422413522895⟩
      ⟨6539, 6525660194961613, 6525735033785668, 99186924014031, 99187319472619⟩ := by
  exact
    segment_comp (segment_comp sharpPart3500 sharpPart4211)
      (segment_comp sharpPart5020 sharpPart5748)

/-- Weaken the sharp segment on [3500, 6539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch3500 :
    Segment Valid highEstimate
      ⟨3500, 3483879109733892, 3483920680466223, 74422413522765, 74422413522895⟩
      ⟨6539, 6525660194961613, 6525735033785668, 99186924014031, 99187319472619⟩ := by
  exact sharp_to_high (sharp_weaken (v := 1931) (by decide) (by decide) sharpBatch3500)

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
