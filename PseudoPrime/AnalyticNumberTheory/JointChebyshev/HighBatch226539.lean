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

/-! # Packed joint certificate on [226539, 231539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 6 cells on [226539, 228378). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart226539 :
    Segment Valid (sharpEstimate 0)
      ⟨226539, 226564048406585613, 226565830273712052, 542700239780932, 542706527944601⟩
      ⟨228378, 228369020456378446, 228370809479310799, 546811113645100, 546817401808775⟩ := by
  apply
    sharp_batch (w := 920) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x459534e4e95853d 6
  decide +kernel

/-- Check 8 cells on [228378, 230088). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart228378 :
    Segment Valid (sharpEstimate 0)
      ⟨228378, 228369020456378446, 228370809479310799, 546811113645100, 546817401808775⟩
      ⟨230088, 230275930945108364, 230277731495999759, 552982813167160, 552989211302836⟩ := by
  apply
    sharp_batch (w := 855) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x4a4f5424e933c9128495 8
  decide +kernel

/-- Check 12 cells on [230088, 231539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart230088 :
    Segment Valid (sharpEstimate 0)
      ⟨230088, 230275930945108364, 230277731495999759, 552982813167160, 552989211302836⟩
      ⟨231539, 231745495560216332, 231747298600661942, 552982813167160, 552989211302836⟩ := by
  apply
    sharp_batch (w := 725) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x2246f16c6b1c47718c67194bd2846c 12
  decide +kernel

/-- Replay 26 packed cells from the specified valid prefix at 226539.
Join the checked segments at their common edges to obtain the exit at 231539. -/
public theorem sharpBatch226539 :
    Segment Valid (sharpEstimate 0)
      ⟨226539, 226564048406585613, 226565830273712052, 542700239780932, 542706527944601⟩
      ⟨231539, 231745495560216332, 231747298600661942, 552982813167160, 552989211302836⟩ := by
  exact segment_comp sharpPart226539 (segment_comp sharpPart228378 sharpPart230088)

/-- Weaken the sharp segment on [226539, 231539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch226539 :
    Segment Valid highEstimate
      ⟨226539, 226564048406585613, 226565830273712052, 542700239780932, 542706527944601⟩
      ⟨231539, 231745495560216332, 231747298600661942, 552982813167160, 552989211302836⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch226539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
