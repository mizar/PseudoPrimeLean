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

/-! # Packed joint certificate on [351539, 356539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 10 cells on [351539, 353488). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart351539 :
    Segment Valid (sharpEstimate 0)
      ⟨351539, 351754154763738223, 351756956336323203, 655259656683198, 655267971326173⟩
      ⟨353488, 353702009137528215, 353704824935810284, 661644851080582, 661653167150248⟩ := by
  apply
    sharp_batch (w := 975) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x378e33b4b322cbd2a4ab34cc3 10
  decide +kernel

/-- Check 14 cells on [353488, 355126). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart353488 :
    Segment Valid (sharpEstimate 0)
      ⟨353488, 353702009137528215, 353704824935810284, 661644851080582, 661653167150248⟩
      ⟨355126, 355516483882331974, 355519302279565680, 661644851080582, 661653167150248⟩ := by
  apply
    sharp_batch (w := 819) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x314bf284a71fc691b47b1c45b18c410b020 14
  decide +kernel

/-- Check 14 cells on [355126, 356539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart355126 :
    Segment Valid (sharpEstimate 0)
      ⟨355126, 355516483882331974, 355519302279565680, 661644851080582, 661653167150248⟩
      ⟨356539, 356781923285159961, 356784746846589057, 661644851080582, 661653167150248⟩ := by
  apply
    sharp_batch (w := 706) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0xac7d1dc631244d174531546919c8f29456 14
  decide +kernel

/-- Replay 38 packed cells from the specified valid prefix at 351539.
Join the checked segments at their common edges to obtain the exit at 356539. -/
public theorem sharpBatch351539 :
    Segment Valid (sharpEstimate 0)
      ⟨351539, 351754154763738223, 351756956336323203, 655259656683198, 655267971326173⟩
      ⟨356539, 356781923285159961, 356784746846589057, 661644851080582, 661653167150248⟩ := by
  exact segment_comp sharpPart351539 (segment_comp sharpPart353488 sharpPart355126)

/-- Weaken the sharp segment on [351539, 356539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch351539 :
    Segment Valid highEstimate
      ⟨351539, 351754154763738223, 351756956336323203, 655259656683198, 655267971326173⟩
      ⟨356539, 356781923285159961, 356784746846589057, 661644851080582, 661653167150248⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch351539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
