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

/-! # Packed joint certificate on [6539, 11539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 20 cells on [6539, 7460). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart6539 :
    Segment Valid (sharpEstimate 1938)
      ⟨6539, 6525660194961613, 6525735033785668, 99186924014031, 99187319472619⟩
      ⟨7460, 7427900948446982, 7427981056169941, 107648815290569, 107649285109672⟩ := by
  apply
    sharp_batch (w := 461) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0xa0400b0340e8350c43307c1b05c230bc3b0c03e0d43e06811 20
  decide +kernel

/-- Check 20 cells on [7460, 8449). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart7460 :
    Segment Valid (sharpEstimate 1938)
      ⟨7460, 7427900948446982, 7427981056169941, 107648815290569, 107649285109672⟩
      ⟨8449, 8438742061560759, 8438831045374508, 112830598355847, 112831132741076⟩ := by
  apply
    sharp_batch (w := 494) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x681b0682c0dc360d8450e8361202f08c360b02d0d43f0b42c 20
  decide +kernel

/-- Check 20 cells on [8449, 9430). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart8449 :
    Segment Valid (sharpEstimate 1938)
      ⟨8449, 8438742061560759, 8438831045374508, 112830598355847, 112831132741076⟩
      ⟨9430, 9435068586531771, 9435172631846543, 117405308960503, 117405897599212⟩ := by
  apply
    sharp_batch (w := 491) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0xd81b0681a0681b08c230d83f0ec420d8480d8360d83f0d83a 20
  decide +kernel

/-- Check 20 cells on [9430, 10368). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart9430 :
    Segment Valid (sharpEstimate 1938)
      ⟨9430, 9435068586531771, 9435172631846543, 117405308960503, 117405897599212⟩
      ⟨10368, 10405629748497616, 10405745308445952, 122020429146485, 122021067785201⟩ := by
  apply
    sharp_batch (w := 469) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0xa42508c420f8370d82d090230841f1043c0e8290cc2f08022 20
  decide +kernel

/-- Check 19 cells on [10368, 11539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart10368 :
    Segment Valid (sharpEstimate 1938)
      ⟨10368, 10405629748497616, 10405745308445952, 122020429146485, 122021067785201⟩
      ⟨11539, 11521820701190191, 11521949081268747, 131327986379440, 131328717576433⟩ := by
  apply
    sharp_batch (w := 585) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x390c43311c370d43b12c3d118501044912841100370cc18 19
  decide +kernel

/-- Replay 99 packed cells from the specified valid prefix at 6539.
Join the checked segments at their common edges to obtain the exit at 11539. -/
public theorem sharpBatch6539 :
    Segment Valid (sharpEstimate 1938)
      ⟨6539, 6525660194961613, 6525735033785668, 99186924014031, 99187319472619⟩
      ⟨11539, 11521820701190191, 11521949081268747, 131327986379440, 131328717576433⟩ := by
  exact
    segment_comp (segment_comp sharpPart6539 sharpPart7460)
      (segment_comp sharpPart8449 (segment_comp sharpPart9430 sharpPart10368))

/-- Weaken the sharp segment on [6539, 11539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch6539 :
    Segment Valid highEstimate
      ⟨6539, 6525660194961613, 6525735033785668, 99186924014031, 99187319472619⟩
      ⟨11539, 11521820701190191, 11521949081268747, 131327986379440, 131328717576433⟩ := by
  exact sharp_to_high sharpBatch6539

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
