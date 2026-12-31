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

/-! # Packed joint certificate on [311539, 316539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 12 cells on [311539, 313158). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart311539 :
    Segment Valid (sharpEstimate 0)
      ⟨311539, 311264949902066446, 311267422545720665, 623502246523567, 623510040891681⟩
      ⟨313158, 312935001012975227, 312937474573162041, 623502246523567, 623510040891681⟩ := by
  apply
    sharp_batch (w := 810) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x220711f870164711f4a422897290b0 12
  decide +kernel

/-- Check 8 cells on [313158, 314804). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart313158 :
    Segment Valid (sharpEstimate 0)
      ⟨313158, 312935001012975227, 312937474573162041, 623502246523567, 623510040891681⟩
      ⟨314804, 314656364590969740, 314658843357677497, 623502246523567, 623510040891681⟩ := by
  apply
    sharp_batch (w := 823) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x2c0bd22cbc2f4f0458ef 8
  decide +kernel

/-- Check 9 cells on [314804, 316539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart314804 :
    Segment Valid (sharpEstimate 0)
      ⟨314804, 314656364590969740, 314658843357677497, 623502246523567, 623510040891681⟩
      ⟨316539, 316365808709960758, 316368301162602864, 623502246523567, 623510040891681⟩ := by
  apply
    sharp_batch (w := 867) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0xfd358ca2f4d52f8ca38c24 9
  decide +kernel

/-- Replay 29 packed cells from the specified valid prefix at 311539.
Join the checked segments at their common edges to obtain the exit at 316539. -/
public theorem sharpBatch311539 :
    Segment Valid (sharpEstimate 0)
      ⟨311539, 311264949902066446, 311267422545720665, 623502246523567, 623510040891681⟩
      ⟨316539, 316365808709960758, 316368301162602864, 623502246523567, 623510040891681⟩ := by
  exact segment_comp sharpPart311539 (segment_comp sharpPart313158 sharpPart314804)

/-- Weaken the sharp segment on [311539, 316539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch311539 :
    Segment Valid highEstimate
      ⟨311539, 311264949902066446, 311267422545720665, 623502246523567, 623510040891681⟩
      ⟨316539, 316365808709960758, 316368301162602864, 623502246523567, 623510040891681⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch311539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
