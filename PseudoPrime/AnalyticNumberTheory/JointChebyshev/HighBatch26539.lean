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

/-! # Packed joint certificate on [26539, 31539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Check 17 cells on [26539, 28210). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart26539 :
    Segment Valid (sharpEstimate 1938)
      ⟨26539, 26527428612908453, 26527688716979515, 189645814688954, 189647453908190⟩
      ⟨28210, 28192773096754191, 28193043079285761, 199857554522550, 199859536834177⟩ := by
  apply
    sharp_batch (w := 836) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x721446515c5a1506c1f4761705b0f04716c701d071 17
  decide +kernel

/-- Check 18 cells on [28210, 29977). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart28210 :
    Segment Valid (sharpEstimate 1938)
      ⟨28210, 28192773096754191, 28193043079285761, 199857554522550, 199859536834177⟩
      ⟨29977, 29940731259470320, 29941010322726891, 211009782613755, 211011781826428⟩ := by
  apply
    sharp_batch (w := 883) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x198651484714c5f1545918c6d174651646b1947d1bc6a 18
  decide +kernel

/-- Check 19 cells on [29977, 31539). The two masks are local to this interval.
The packed widths give the same cell boundaries and the checked exit supplies the next edge. -/
private theorem sharpPart29977 :
    Segment Valid (sharpEstimate 1938)
      ⟨29977, 29940731259470320, 29941010322726891, 211009782613755, 211011781826428⟩
      ⟨31539, 31490795457507930, 31491082208347120, 211009782613755, 211011781826428⟩ := by
  apply
    sharp_batch (w := 781) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _
        norm_num only)
      0x5611c5d198661485211c3e11834148520f4471485c21842 19
  decide +kernel

/-- Replay 54 packed cells from the specified valid prefix at 26539.
Join the checked segments at their common edges to obtain the exit at 31539. -/
public theorem sharpBatch26539 :
    Segment Valid (sharpEstimate 1938)
      ⟨26539, 26527428612908453, 26527688716979515, 189645814688954, 189647453908190⟩
      ⟨31539, 31490795457507930, 31491082208347120, 211009782613755, 211011781826428⟩ := by
  exact segment_comp sharpPart26539 (segment_comp sharpPart28210 sharpPart29977)

/-- Weaken the sharp segment on [26539, 31539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch26539 :
    Segment Valid highEstimate
      ⟨26539, 26527428612908453, 26527688716979515, 189645814688954, 189647453908190⟩
      ⟨31539, 31490795457507930, 31491082208347120, 211009782613755, 211011781826428⟩ := by
  exact sharp_to_high sharpBatch26539

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
