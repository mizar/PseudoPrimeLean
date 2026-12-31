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

/-! # Packed joint certificate on [81539, 86539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 12 cells on [81539, 83176). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart81539 :
    Segment Valid (sharpEstimate 1938)
      ⟨81539, 81557656554439411, 81558397564588102, 340448479726655, 340452523982820⟩
      ⟨83176, 83198803517534205, 83199557712544341, 340448479726655, 340452523982820⟩ := by
  apply
    sharp_batch (w := 819) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x280a722c8f1ac7d1dc651d46d27cb3 12
  decide +kernel

/-- Check 10 cells on [83176, 84912). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart83176 :
    Segment Valid (sharpEstimate 1938)
      ⟨83176, 83198803517534205, 83199557712544341, 340448479726655, 340452523982820⟩
      ⟨84912, 84902459125229386, 84903228487543510, 343281693070707, 343285737326877⟩ := by
  apply
    sharp_batch (w := 868) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x28c812449f2fcd1308942c4d3 10
  decide +kernel

/-- Check 9 cells on [84912, 86539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart84912 :
    Segment Valid (sharpEstimate 1938)
      ⟨84912, 84902459125229386, 84903228487543510, 343281693070707, 343285737326877⟩
      ⟨86539, 86566559281221489, 86567344155290023, 348961863957856, 348966058918126⟩ := by
  apply
    sharp_batch (w := 813) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0xc332ccf2f4da3189f2c448 9
  decide +kernel

/-- Replay 31 packed cells from the specified valid prefix at 81539.
Join the checked segments at their common edges to obtain the exit at 86539. -/
public theorem sharpBatch81539 :
    Segment Valid (sharpEstimate 1938)
      ⟨81539, 81557656554439411, 81558397564588102, 340448479726655, 340452523982820⟩
      ⟨86539, 86566559281221489, 86567344155290023, 348961863957856, 348966058918126⟩ := by
  exact segment_comp sharpPart81539 (segment_comp sharpPart83176 sharpPart84912)

/-- Weaken the sharp segment on [81539, 86539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch81539 :
    Segment Valid highEstimate
      ⟨81539, 81557656554439411, 81558397564588102, 340448479726655, 340452523982820⟩
      ⟨86539, 86566559281221489, 86567344155290023, 348961863957856, 348966058918126⟩ := by
  exact sharp_to_high sharpBatch81539

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
