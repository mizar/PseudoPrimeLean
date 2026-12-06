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

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64640 through 64765.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66557 - (64640 + i) + 1)) = -34216223908938987786383439 := by
  have hc : boundaryPieceBlock 66557 64640 126 504 13 = -34216223908938987786383439 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64766 through 64767.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (64766 + i + 1) *
      refinedSplineSample (66557 - (64766 + i) + 1)) = -730273759536137412562368 := by
  have hc : boundaryPieceBlock 66557 64766 2 504 12 = -730273759536137412562368 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 64767. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66557 - (64640 + i) + 1)) = -34946497668475125198945807 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64768 through 64893.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (64768 + i + 1) *
      refinedSplineSample (66557 - (64768 + i) + 1)) = -55795405547537965958464759 := by
  have hc : boundaryPieceBlock 66557 64768 126 505 12 = -55795405547537965958464759 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 64893. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66557 - (64640 + i) + 1)) = -90741903216013091157410566 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64894 through 64895.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (64894 + i + 1) *
      refinedSplineSample (66557 - (64894 + i) + 1)) = -1026335262374849601818916 := by
  have hc : boundaryPieceBlock 66557 64894 2 505 11 = -1026335262374849601818916 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 64895. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66557 - (64640 + i) + 1)) = -91768238478387940759229482 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64896 through 65021.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (64896 + i + 1) *
      refinedSplineSample (66557 - (64896 + i) + 1)) = -71705489237312224976627387 := by
  have hc : boundaryPieceBlock 66557 64896 126 506 11 = -71705489237312224976627387 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65021. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66557 - (64640 + i) + 1)) = -163473727715700165735856869 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65022 through 65023.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (65022 + i + 1) *
      refinedSplineSample (66557 - (65022 + i) + 1)) = -1231291262094628358142377 := by
  have hc : boundaryPieceBlock 66557 65022 2 506 10 = -1231291262094628358142377 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65023. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66557 - (64640 + i) + 1)) = -164705018977794794093999246 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65024 through 65149.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (65024 + i + 1) *
      refinedSplineSample (66557 - (65024 + i) + 1)) = -80884960681919884017219990 := by
  have hc : boundaryPieceBlock 66557 65024 126 507 10 = -80884960681919884017219990 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65149. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66557 - (64640 + i) + 1)) = -245589979659714678111219236 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65150 through 65151.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (65150 + i + 1) *
      refinedSplineSample (66557 - (65150 + i) + 1)) = -1304936387497945120929814 := by
  have hc : boundaryPieceBlock 66557 65150 2 507 9 = -1304936387497945120929814 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65151. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66557 - (64640 + i) + 1)) = -246894916047212623232149050 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65152 through 65277.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (65152 + i + 1) *
      refinedSplineSample (66557 - (65152 + i) + 1)) = -78324210828784408386062327 := by
  have hc : boundaryPieceBlock 66557 65152 126 508 9 = -78324210828784408386062327 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65277. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66557 - (64640 + i) + 1)) = -325219126875997031618211377 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65278 through 65279.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (65278 + i + 1) *
      refinedSplineSample (66557 - (65278 + i) + 1)) = -1140022847150195729423608 := by
  have hc : boundaryPieceBlock 66557 65278 2 508 8 = -1140022847150195729423608 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65279. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66557 - (64640 + i) + 1)) = -326359149723147227347634985 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65280 through 65405.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (65280 + i + 1) *
      refinedSplineSample (66557 - (65280 + i) + 1)) = -59917178822818910850557504 := by
  have hc : boundaryPieceBlock 66557 65280 126 509 8 = -59917178822818910850557504 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65405. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66557 - (64640 + i) + 1)) = -386276328545966138198192489 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65406 through 65407.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (65406 + i + 1) *
      refinedSplineSample (66557 - (65406 + i) + 1)) = -724194850274859207129557 := by
  have hc : boundaryPieceBlock 66557 65406 2 509 7 = -724194850274859207129557 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65407. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66557 - (64640 + i) + 1)) = -387000523396240997405322046 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65408 through 65533.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (65408 + i + 1) *
      refinedSplineSample (66557 - (65408 + i) + 1)) = -27131867504437859803994253 := by
  have hc : boundaryPieceBlock 66557 65408 126 510 7 = -27131867504437859803994253 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65533. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66557 - (64640 + i) + 1)) = -414132390900678857209316299 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65534 through 65535.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (65534 + i + 1) *
      refinedSplineSample (66557 - (65534 + i) + 1)) = -111299923157532040282754 := by
  have hc : boundaryPieceBlock 66557 65534 2 510 6 = -111299923157532040282754 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65535. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66557 - (64640 + i) + 1)) = -414243690823836389249599053 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65536 through 65661.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (65536 + i + 1) *
      refinedSplineSample (66557 - (65536 + i) + 1)) = 15494551557354610689811088 := by
  have hc : boundaryPieceBlock 66557 65536 126 511 6 = 15494551557354610689811088 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65661. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66557 - (64640 + i) + 1)) = -398749139266481778559787965 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65662 through 65663.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (65662 + i + 1) *
      refinedSplineSample (66557 - (65662 + i) + 1)) = 609644271799171231503212 := by
  have hc : boundaryPieceBlock 66557 65662 2 511 5 = 609644271799171231503212 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65663. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66557 - (64640 + i) + 1)) = -398139494994682607328284753 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 64640 through 65663.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_1008 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66557 - (64640 + i) + 1)) = -398139494994682607328284753 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
