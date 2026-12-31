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

/-! # Packed joint certificate on [176539, 181539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 10 cells on [176539, 178303). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart176539 :
    Segment Valid (sharpEstimate 0)
      ⟨176539, 176458855475595456, 176460348802168409, 476517386870567, 476523105582838⟩
      ⟨178303, 178133894938211186, 178135392621262816, 483658631419302, 483664422362539⟩ := by
  apply
    sharp_batch (w := 882) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x36ce43c8da3189d1e0841e078 10
  decide +kernel

/-- Check 9 cells on [178303, 179949). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart178303 :
    Segment Valid (sharpEstimate 0)
      ⟨178303, 178133894938211186, 178135392621262816, 483658631419302, 483664422362539⟩
      ⟨179949, 179960374874094945, 179961895126155519, 483658631419302, 483664422362539⟩ := by
  apply
    sharp_batch (w := 823) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x841e08429ca9308d839516 9
  decide +kernel

/-- Check 7 cells on [179949, 181539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart179949 :
    Segment Valid (sharpEstimate 0)
      ⟨179949, 179960374874094945, 179961895126155519, 483658631419302, 483664422362539⟩
      ⟨181539, 181400821236517595, 181402347797528581, 483658631419302, 483664422362539⟩ := by
  apply
    sharp_batch (w := 795) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h
        exact (h rfl).elim)
      0x122415254bcd936402 7
  decide +kernel

/-- Replay 26 packed cells from the specified valid prefix at 176539.
Join the checked segments at their common edges to obtain the exit at 181539. -/
public theorem sharpBatch176539 :
    Segment Valid (sharpEstimate 0)
      ⟨176539, 176458855475595456, 176460348802168409, 476517386870567, 476523105582838⟩
      ⟨181539, 181400821236517595, 181402347797528581, 483658631419302, 483664422362539⟩ := by
  exact segment_comp sharpPart176539 (segment_comp sharpPart178303 sharpPart179949)

/-- Weaken the sharp segment on [176539, 181539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch176539 :
    Segment Valid highEstimate
      ⟨176539, 176458855475595456, 176460348802168409, 476517386870567, 476523105582838⟩
      ⟨181539, 181400821236517595, 181402347797528581, 483658631419302, 483664422362539⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch176539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
