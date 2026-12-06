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
/-- Verify the signed convolution on indices 42112 through 42236.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66556 - (42112 + i) + 1)) = 28370885736451262223267686381989 := by
  have hc : boundaryPieceBlock 66556 42112 125 328 189 = 28370885736451262223267686381989 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42237 through 42239.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (42237 + i + 1) *
      refinedSplineSample (66556 - (42237 + i) + 1)) = 663293644001452988606189559322 := by
  have hc : boundaryPieceBlock 66556 42237 3 328 188 = 663293644001452988606189559322 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42239. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66556 - (42112 + i) + 1)) = 29034179380452715211873875941311 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42240 through 42364.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (42240 + i + 1) *
      refinedSplineSample (66556 - (42240 + i) + 1)) = 26907767896335999688721401608166 := by
  have hc : boundaryPieceBlock 66556 42240 125 329 188 = 26907767896335999688721401608166 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42364. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66556 - (42112 + i) + 1)) = 55941947276788714900595277549477 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42365 through 42367.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (42365 + i + 1) *
      refinedSplineSample (66556 - (42365 + i) + 1)) = 628337368181197028992548751255 := by
  have hc : boundaryPieceBlock 66556 42365 3 329 187 = 628337368181197028992548751255 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42367. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66556 - (42112 + i) + 1)) = 56570284644969911929587826300732 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42368 through 42492.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (42368 + i + 1) *
      refinedSplineSample (66556 - (42368 + i) + 1)) = 25458845279137908503334815828529 := by
  have hc : boundaryPieceBlock 66556 42368 125 330 187 = 25458845279137908503334815828529 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42492. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66556 - (42112 + i) + 1)) = 82029129924107820432922642129261 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42493 through 42495.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (42493 + i + 1) *
      refinedSplineSample (66556 - (42493 + i) + 1)) = 593757532737890005750467920876 := by
  have hc : boundaryPieceBlock 66556 42493 3 330 186 = 593757532737890005750467920876 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42495. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66556 - (42112 + i) + 1)) = 82622887456845710438673110050137 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42496 through 42620.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (42496 + i + 1) *
      refinedSplineSample (66556 - (42496 + i) + 1)) = 24027093070765207679653809238176 := by
  have hc : boundaryPieceBlock 66556 42496 125 331 186 = 24027093070765207679653809238176 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42620. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66556 - (42112 + i) + 1)) = 106649980527610918118326919288313 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42621 through 42623.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (42621 + i + 1) *
      refinedSplineSample (66556 - (42621 + i) + 1)) = 559625415073478103861287182373 := by
  have hc : boundaryPieceBlock 66556 42621 3 331 185 = 559625415073478103861287182373 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42623. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66556 - (42112 + i) + 1)) = 107209605942684396222188206470686 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42624 through 42748.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (42624 + i + 1) *
      refinedSplineSample (66556 - (42624 + i) + 1)) = 22615479735294568075781604139218 := by
  have hc : boundaryPieceBlock 66556 42624 125 332 185 = 22615479735294568075781604139218 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42748. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66556 - (42112 + i) + 1)) = 129825085677978964297969810609904 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42749 through 42751.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (42749 + i + 1) *
      refinedSplineSample (66556 - (42749 + i) + 1)) = 526012175662122380764698759937 := by
  have hc : boundaryPieceBlock 66556 42749 3 332 184 = 526012175662122380764698759937 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42751. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66556 - (42112 + i) + 1)) = 130351097853641086678734509369841 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42752 through 42876.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (42752 + i + 1) *
      refinedSplineSample (66556 - (42752 + i) + 1)) = 21226958417831087617988703753363 := by
  have hc : boundaryPieceBlock 66556 42752 125 333 184 = 21226958417831087617988703753363 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42876. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66556 - (42112 + i) + 1)) = 151578056271472174296723213123204 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42877 through 42879.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (42877 + i + 1) *
      refinedSplineSample (66556 - (42877 + i) + 1)) = 492988264466989470256548704094 := by
  have hc : boundaryPieceBlock 66556 42877 3 333 183 = 492988264466989470256548704094 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42879. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66556 - (42112 + i) + 1)) = 152071044535939163766979761827298 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42880 through 43004.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (42880 + i + 1) *
      refinedSplineSample (66556 - (42880 + i) + 1)) = 19864431108507649680983181419631 := by
  have hc : boundaryPieceBlock 66556 42880 125 334 183 = 19864431108507649680983181419631 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 43004. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66556 - (42112 + i) + 1)) = 171935475644446813447962943246929 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43005 through 43007.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (43005 + i + 1) *
      refinedSplineSample (66556 - (43005 + i) + 1)) = 460622397821326246449130799453 := by
  have hc : boundaryPieceBlock 66556 43005 3 334 182 = 460622397821326246449130799453 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 43007. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66556 - (42112 + i) + 1)) = 172396098042268139694412074046382 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43008 through 43132.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (43008 + i + 1) *
      refinedSplineSample (66556 - (43008 + i) + 1)) = 18530716236056321420569483622992 := by
  have hc : boundaryPieceBlock 66556 43008 125 335 182 = 18530716236056321420569483622992 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 43132. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66556 - (42112 + i) + 1)) = 190926814278324461114981557669374 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43133 through 43135.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (43133 + i + 1) *
      refinedSplineSample (66556 - (43133 + i) + 1)) = 428981040758727786531647220552 := by
  have hc : boundaryPieceBlock 66556 43133 3 335 181 = 428981040758727786531647220552 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 43135. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66556 - (42112 + i) + 1)) = 191355795319083188901513204889926 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 42112 through 43135.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_656 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66556 - (42112 + i) + 1)) = 191355795319083188901513204889926 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
