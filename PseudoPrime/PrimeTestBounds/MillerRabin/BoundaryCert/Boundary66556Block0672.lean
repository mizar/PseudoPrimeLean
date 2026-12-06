/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBoundaryPieces
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples

/-! # A finite convolution block at the spline boundary -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43136 through 43260.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66556 - (43136 + i) + 1)) = 17228524061743781160156958677136 := by
  have hc : boundaryPieceBlock 66556 43136 125 336 181 = 17228524061743781160156958677136 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43261 through 43263.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (43261 + i + 1) *
      refinedSplineSample (66556 - (43261 + i) + 1)) = 398127732536739132996856526060 := by
  have hc : boundaryPieceBlock 66556 43261 3 336 180 = 398127732536739132996856526060 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43263. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66556 - (43136 + i) + 1)) = 17626651794280520293153815203196 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43264 through 43388.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (43264 + i + 1) *
      refinedSplineSample (66556 - (43264 + i) + 1)) = 15960434438492543907627537178759 := by
  have hc : boundaryPieceBlock 66556 43264 125 337 180 = 15960434438492543907627537178759 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43388. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66556 - (43136 + i) + 1)) = 33587086232773064200781352381955 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43389 through 43391.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (43389 + i + 1) *
      refinedSplineSample (66556 - (43389 + i) + 1)) = 368122721480014409650167686790 := by
  have hc : boundaryPieceBlock 66556 43389 3 337 179 = 368122721480014409650167686790 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43391. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66556 - (43136 + i) + 1)) = 33955208954253078610431520068745 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43392 through 43516.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (43392 + i + 1) *
      refinedSplineSample (66556 - (43392 + i) + 1)) = 14728887029683336635632862500801 := by
  have hc : boundaryPieceBlock 66556 43392 125 338 179 = 14728887029683336635632862500801 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43516. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66556 - (43136 + i) + 1)) = 48684095983936415246064382569546 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43517 through 43519.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (43517 + i + 1) *
      refinedSplineSample (66556 - (43517 + i) + 1)) = 339022771952800421502710436016 := by
  have hc : boundaryPieceBlock 66556 43517 3 338 178 = 339022771952800421502710436016 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43519. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66556 - (43136 + i) + 1)) = 49023118755889215667567093005562 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43520 through 43644.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (43520 + i + 1) *
      refinedSplineSample (66556 - (43520 + i) + 1)) = 13536159321900837776615335156816 := by
  have hc : boundaryPieceBlock 66556 43520 125 339 178 = 13536159321900837776615335156816 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43644. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66556 - (43136 + i) + 1)) = 62559278077790053444182428162378 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43645 through 43647.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (43645 + i + 1) *
      refinedSplineSample (66556 - (43645 + i) + 1)) = 310880324331266896519351123978 := by
  have hc : boundaryPieceBlock 66556 43645 3 339 177 = 310880324331266896519351123978 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43647. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66556 - (43136 + i) + 1)) = 62870158402121320340701779286356 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43648 through 43772.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (43648 + i + 1) *
      refinedSplineSample (66556 - (43648 + i) + 1)) = 12384336624562213186520087344062 := by
  have hc : boundaryPieceBlock 66556 43648 125 340 177 = 12384336624562213186520087344062 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43772. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66556 - (43136 + i) + 1)) = 75254495026683533527221866630418 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43773 through 43775.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (43773 + i + 1) *
      refinedSplineSample (66556 - (43773 + i) + 1)) = 283742993166896493834654502214 := by
  have hc : boundaryPieceBlock 66556 43773 3 340 176 = 283742993166896493834654502214 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43775. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66556 - (43136 + i) + 1)) = 75538238019850430021056521132632 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43776 through 43900.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (43776 + i + 1) *
      refinedSplineSample (66556 - (43776 + i) + 1)) = 11275303071024032383926817673758 := by
  have hc : boundaryPieceBlock 66556 43776 125 341 176 = 11275303071024032383926817673758 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43900. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66556 - (43136 + i) + 1)) = 86813541090874462404983338806390 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43901 through 43903.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (43901 + i + 1) *
      refinedSplineSample (66556 - (43901 + i) + 1)) = 257653569926124049947173925036 := by
  have hc : boundaryPieceBlock 66556 43901 3 341 175 = 257653569926124049947173925036 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43903. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66556 - (43136 + i) + 1)) = 87071194660800586454930512731426 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43904 through 44028.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (43904 + i + 1) *
      refinedSplineSample (66556 - (43904 + i) + 1)) = 10210733848190918192176886299045 := by
  have hc : boundaryPieceBlock 66556 43904 125 342 175 = 10210733848190918192176886299045 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 44028. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66556 - (43136 + i) + 1)) = 97281928508991504647107399030471 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44029 through 44031.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (44029 + i + 1) *
      refinedSplineSample (66556 - (44029 + i) + 1)) = 232649683702653742051198681367 := by
  have hc : boundaryPieceBlock 66556 44029 3 342 174 = 232649683702653742051198681367 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 44031. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66556 - (43136 + i) + 1)) = 97514578192694158389158597711838 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44032 through 44156.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (44032 + i + 1) *
      refinedSplineSample (66556 - (44032 + i) + 1)) = 9192099543906185563026262969623 := by
  have hc : boundaryPieceBlock 66556 44032 125 343 174 = 9192099543906185563026262969623 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 44156. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66556 - (43136 + i) + 1)) = 106706677736600343952184860681461 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44157 through 44159.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (44157 + i + 1) *
      refinedSplineSample (66556 - (44157 + i) + 1)) = 208764177539026474880668073711 := by
  have hc : boundaryPieceBlock 66556 44157 3 343 173 = 208764177539026474880668073711 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 44159. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66556 - (43136 + i) + 1)) = 106915441914139370427065528755172 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 43136 through 44159.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_672 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66556 - (43136 + i) + 1)) = 106915441914139370427065528755172 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
