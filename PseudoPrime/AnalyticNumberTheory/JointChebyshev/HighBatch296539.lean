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

/-! # Packed joint certificate on [296539, 301539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 12 cells on [296539, 298506). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart296539 :
    Segment Valid (sharpEstimate 0)
      ⟨296539, 296300504889641223, 296302817040882213, 606670545532904, 606677924376081⟩
      ⟨298506, 298228785000502460, 298231103298411394, 606670545532904, 606677924376081⟩ := by
  apply
    sharp_batch (w := 984) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x258b0384d628c9628c7d25c962588a 12
  decide +kernel

/-- Check 23 cells on [298506, 300102). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart298506 :
    Segment Valid (sharpEstimate 0)
      ⟨298506, 298228785000502460, 298231103298411394, 606670545532904, 606677924376081⟩
      ⟨300102, 299735584498383210, 299737916129252915, 612974994279642, 612982388328821⟩ := by
  apply
    sharp_batch (w := 798) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x7115c701f85712c4a0f838094311283315c3e0c84a0f8320c4250c831 23
  decide +kernel

/-- Check 24 cells on [300102, 301539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart300102 :
    Segment Valid (sharpEstimate 0)
      ⟨300102, 299735584498383210, 299737916129252915, 612974994279642, 612982388328821⟩
      ⟨301539, 301278727200321726, 301281083501084600, 617179685752607, 617187194586000⟩ := by
  apply
    sharp_batch (w := 718) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x60190901906031060190c425094250f4190f8320f8681c47d190701946a 24
  decide +kernel

/-- Replay 59 packed cells from the specified valid prefix at 296539.
Join the checked segments at their common edges to obtain the exit at 301539. -/
public theorem sharpBatch296539 :
    Segment Valid (sharpEstimate 0)
      ⟨296539, 296300504889641223, 296302817040882213, 606670545532904, 606677924376081⟩
      ⟨301539, 301278727200321726, 301281083501084600, 617179685752607, 617187194586000⟩ := by
  exact segment_comp sharpPart296539 (segment_comp sharpPart298506 sharpPart300102)

/-- Weaken the sharp segment on [296539, 301539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch296539 :
    Segment Valid highEstimate
      ⟨296539, 296300504889641223, 296302817040882213, 606670545532904, 606677924376081⟩
      ⟨301539, 301278727200321726, 301281083501084600, 617179685752607, 617187194586000⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch296539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
