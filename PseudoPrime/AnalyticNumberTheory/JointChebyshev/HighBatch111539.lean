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

/-! # Packed joint certificate on [111539, 116539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 9 cells on [111539, 113156). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart111539 :
    Segment Valid (sharpEstimate 0)
      ⟨111539, 111484944561403024, 111485890653785676, 381585869620603, 381590553754195⟩
      ⟨113156, 113147968003317128, 113148923272114423, 381585869620603, 381590553754195⟩ := by
  apply
    sharp_batch (w := 809) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0xc32b8c52e4e82e4ae1fc8b 9
  decide +kernel

/-- Check 10 cells on [113156, 114956). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart113156 :
    Segment Valid (sharpEstimate 0)
      ⟨113156, 113147968003317128, 113148923272114423, 381585869620603, 381590553754195⟩
      ⟨114956, 114853882165662023, 114854846578581918, 387405952542179, 387410641104636⟩ := by
  apply
    sharp_batch (w := 900) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x384fa2fcba2b8a22e87322ca2 10
  decide +kernel

/-- Check 11 cells on [114956, 116539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart114956 :
    Segment Valid (sharpEstimate 0)
      ⟨114956, 114853882165662023, 114854846578581918, 387405952542179, 387410641104636⟩
      ⟨116539, 116486170396305392, 116487141911824128, 387405952542179, 387410641104636⟩ := by
  apply
    sharp_batch (w := 791) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x8b2008b2b8681fc8b3a4c52b812 11
  decide +kernel

/-- Replay 30 packed cells from the specified valid prefix at 111539.
Join the checked segments at their common edges to obtain the exit at 116539. -/
public theorem sharpBatch111539 :
    Segment Valid (sharpEstimate 0)
      ⟨111539, 111484944561403024, 111485890653785676, 381585869620603, 381590553754195⟩
      ⟨116539, 116486170396305392, 116487141911824128, 387405952542179, 387410641104636⟩ := by
  exact segment_comp sharpPart111539 (segment_comp sharpPart113156 sharpPart114956)

/-- Weaken the sharp segment on [111539, 116539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch111539 :
    Segment Valid highEstimate
      ⟨111539, 111484944561403024, 111485890653785676, 381585869620603, 381590553754195⟩
      ⟨116539, 116486170396305392, 116487141911824128, 387405952542179, 387410641104636⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch111539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
