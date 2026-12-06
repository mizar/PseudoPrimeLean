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
/-- Verify the signed convolution on indices 5248 through 5373.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66557 - (5248 + i) + 1)) = 191744026331301151429803368 := by
  have hc : boundaryPieceBlock 66557 5248 126 40 477 = 191744026331301151429803368 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5374 through 5375.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (5374 + i + 1) *
      refinedSplineSample (66557 - (5374 + i) + 1)) = 2986328953468971881792762 := by
  have hc : boundaryPieceBlock 66557 5374 2 40 476 = 2986328953468971881792762 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5375. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66557 - (5248 + i) + 1)) = 194730355284770123311596130 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5376 through 5501.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (5376 + i + 1) *
      refinedSplineSample (66557 - (5376 + i) + 1)) = 176918537304831795302631461 := by
  have hc : boundaryPieceBlock 66557 5376 126 41 476 = 176918537304831795302631461 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5501. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66557 - (5248 + i) + 1)) = 371648892589601918614227591 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5502 through 5503.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (5502 + i + 1) *
      refinedSplineSample (66557 - (5502 + i) + 1)) = 2575777044355323854816301 := by
  have hc : boundaryPieceBlock 66557 5502 2 41 475 = 2575777044355323854816301 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5503. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66557 - (5248 + i) + 1)) = 374224669633957242469043892 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5504 through 5629.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (5504 + i + 1) *
      refinedSplineSample (66557 - (5504 + i) + 1)) = 141504662755559909226417582 := by
  have hc : boundaryPieceBlock 66557 5504 126 42 475 = 141504662755559909226417582 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5629. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66557 - (5248 + i) + 1)) = 515729332389517151695461474 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5630 through 5631.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (5630 + i + 1) *
      refinedSplineSample (66557 - (5630 + i) + 1)) = 1875978730232465078226045 := by
  have hc : boundaryPieceBlock 66557 5630 2 42 474 = 1875978730232465078226045 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5631. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66557 - (5248 + i) + 1)) = 517605311119749616773687519 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5632 through 5757.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (5632 + i + 1) *
      refinedSplineSample (66557 - (5632 + i) + 1)) = 90963970893709615288903372 := by
  have hc : boundaryPieceBlock 66557 5632 126 43 474 = 90963970893709615288903372 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5757. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66557 - (5248 + i) + 1)) = 608569282013459232062590891 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5758 through 5759.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (5758 + i + 1) *
      refinedSplineSample (66557 - (5758 + i) + 1)) = 988959009038879336213243 := by
  have hc : boundaryPieceBlock 66557 5758 2 43 473 = 988959009038879336213243 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5759. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66557 - (5248 + i) + 1)) = 609558241022498111398804134 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5760 through 5885.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (5760 + i + 1) *
      refinedSplineSample (66557 - (5760 + i) + 1)) = 31876435878871528352905104 := by
  have hc : boundaryPieceBlock 66557 5760 126 44 473 = 31876435878871528352905104 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5885. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66557 - (5248 + i) + 1)) = 641434676901369639751709238 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5886 through 5887.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (5886 + i + 1) *
      refinedSplineSample (66557 - (5886 + i) + 1)) = 20566339292343114915210 := by
  have hc : boundaryPieceBlock 66557 5886 2 44 472 = 20566339292343114915210 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5887. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66557 - (5248 + i) + 1)) = 641455243240661982866624448 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5888 through 6013.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (5888 + i + 1) *
      refinedSplineSample (66557 - (5888 + i) + 1)) = -28044840720724849197327952 := by
  have hc : boundaryPieceBlock 66557 5888 126 45 472 = -28044840720724849197327952 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 6013. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66557 - (5248 + i) + 1)) = 613410402519937133669296496 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6014 through 6015.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (6014 + i + 1) *
      refinedSplineSample (66557 - (6014 + i) + 1)) = -893232427137810749034208 := by
  have hc : boundaryPieceBlock 66557 6014 2 45 471 = -893232427137810749034208 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 6015. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66557 - (5248 + i) + 1)) = 612517170092799322920262288 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6016 through 6141.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (6016 + i + 1) *
      refinedSplineSample (66557 - (6016 + i) + 1)) = -81300254009301581274156767 := by
  have hc : boundaryPieceBlock 66557 6016 126 46 471 = -81300254009301581274156767 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 6141. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66557 - (5248 + i) + 1)) = 531216916083497741646105521 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6142 through 6143.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (6142 + i + 1) *
      refinedSplineSample (66557 - (6142 + i) + 1)) = -1653036544172575279158496 := by
  have hc : boundaryPieceBlock 66557 6142 2 46 470 = -1653036544172575279158496 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 6143. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66557 - (5248 + i) + 1)) = 529563879539325166366947025 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6144 through 6269.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (6144 + i + 1) *
      refinedSplineSample (66557 - (6144 + i) + 1)) = -121494184490578393671973018 := by
  have hc : boundaryPieceBlock 66557 6144 126 47 470 = -121494184490578393671973018 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 6269. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66557 - (5248 + i) + 1)) = 408069695048746772694974007 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6270 through 6271.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (6270 + i + 1) *
      refinedSplineSample (66557 - (6270 + i) + 1)) = -2155805360386808222559294 := by
  have hc : boundaryPieceBlock 66557 6270 2 47 469 = -2155805360386808222559294 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 6271. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66557 - (5248 + i) + 1)) = 405913889688359964472414713 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 5248 through 6271.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_80 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66557 - (5248 + i) + 1)) = 405913889688359964472414713 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
