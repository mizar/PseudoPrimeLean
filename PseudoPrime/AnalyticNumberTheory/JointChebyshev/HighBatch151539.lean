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

/-! # Packed joint certificate on [151539, 156539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 13 cells on [151539, 153246). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart151539 :
    Segment Valid (sharpEstimate 0)
      ⟨151539, 151638276828159825, 151639551791847855, 450090008633458, 450095613867576⟩
      ⟨153246, 153344819734944193, 153346097744770459, 450090008633458, 450095613867576⟩ := by
  apply
    sharp_batch (w := 854) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x841f4671f8981c47d22c75224771fcb3 13
  decide +kernel

/-- Check 11 cells on [153246, 154848). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart153246 :
    Segment Valid (sharpEstimate 0)
      ⟨153246, 153344819734944193, 153346097744770459, 450090008633458, 450095613867576⟩
      ⟨154848, 154969323361333631, 154970620182119004, 450090008633458, 450095613867576⟩ := by
  apply
    sharp_batch (w := 801) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x9f1c4771e4b12449b204a926c95 11
  decide +kernel

/-- Check 12 cells on [154848, 156539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart154848 :
    Segment Valid (sharpEstimate 0)
      ⟨154848, 154969323361333631, 154970620182119004, 450090008633458, 450095613867576⟩
      ⟨156539, 156595255550532633, 156596572739483630, 450090008633458, 450095613867576⟩ := by
  apply
    sharp_batch (w := 845) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x27ca1284a725c5d1543b24cb930476 12
  decide +kernel

/-- Replay 36 packed cells from the specified valid prefix at 151539.
Join the checked segments at their common edges to obtain the exit at 156539. -/
public theorem sharpBatch151539 :
    Segment Valid (sharpEstimate 0)
      ⟨151539, 151638276828159825, 151639551791847855, 450090008633458, 450095613867576⟩
      ⟨156539, 156595255550532633, 156596572739483630, 450090008633458, 450095613867576⟩ := by
  exact segment_comp sharpPart151539 (segment_comp sharpPart153246 sharpPart154848)

/-- Weaken the sharp segment on [151539, 156539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch151539 :
    Segment Valid highEstimate
      ⟨151539, 151638276828159825, 151639551791847855, 450090008633458, 450095613867576⟩
      ⟨156539, 156595255550532633, 156596572739483630, 450090008633458, 450095613867576⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch151539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
