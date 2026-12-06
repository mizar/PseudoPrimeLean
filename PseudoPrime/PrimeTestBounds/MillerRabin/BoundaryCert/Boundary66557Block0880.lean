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
/-- Verify the signed convolution on indices 56448 through 56573.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66557 - (56448 + i) + 1)) = 2309762428389084830883331881 := by
  have hc : boundaryPieceBlock 66557 56448 126 440 77 = 2309762428389084830883331881 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56574 through 56575.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (56574 + i + 1) *
      refinedSplineSample (66557 - (56574 + i) + 1)) = 35786758476882082147773540 := by
  have hc : boundaryPieceBlock 66557 56574 2 440 76 = 35786758476882082147773540 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 56575. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66557 - (56448 + i) + 1)) = 2345549186865966913031105421 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56576 through 56701.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (56576 + i + 1) *
      refinedSplineSample (66557 - (56576 + i) + 1)) = 2153900586165346201919161292 := by
  have hc : boundaryPieceBlock 66557 56576 126 441 76 = 2153900586165346201919161292 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 56701. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66557 - (56448 + i) + 1)) = 4499449773031313114950266713 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56702 through 56703.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (56702 + i + 1) *
      refinedSplineSample (66557 - (56702 + i) + 1)) = 32272289799325836884536518 := by
  have hc : boundaryPieceBlock 66557 56702 2 441 75 = 32272289799325836884536518 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 56703. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66557 - (56448 + i) + 1)) = 4531722062830638951834803231 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56704 through 56829.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (56704 + i + 1) *
      refinedSplineSample (66557 - (56704 + i) + 1)) = 1878486497110516172226768309 := by
  have hc : boundaryPieceBlock 66557 56704 126 442 75 = 1878486497110516172226768309 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 56829. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66557 - (56448 + i) + 1)) = 6410208559941155124061571540 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56830 through 56831.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (56830 + i + 1) *
      refinedSplineSample (66557 - (56830 + i) + 1)) = 27153617064075229521148572 := by
  have hc : boundaryPieceBlock 66557 56830 2 442 74 = 27153617064075229521148572 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 56831. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66557 - (56448 + i) + 1)) = 6437362177005230353582720112 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56832 through 56957.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (56832 + i + 1) *
      refinedSplineSample (66557 - (56832 + i) + 1)) = 1526115485928868832092146215 := by
  have hc : boundaryPieceBlock 66557 56832 126 443 74 = 1526115485928868832092146215 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 56957. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66557 - (56448 + i) + 1)) = 7963477662934099185674866327 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56958 through 56959.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (56958 + i + 1) *
      refinedSplineSample (66557 - (56958 + i) + 1)) = 21155326824865692990627752 := by
  have hc : boundaryPieceBlock 66557 56958 2 443 73 = 21155326824865692990627752 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 56959. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66557 - (56448 + i) + 1)) = 7984632989758964878665494079 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56960 through 57085.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (56960 + i + 1) *
      refinedSplineSample (66557 - (56960 + i) + 1)) = 1122209780447566259637203903 := by
  have hc : boundaryPieceBlock 66557 56960 126 444 73 = 1122209780447566259637203903 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 57085. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66557 - (56448 + i) + 1)) = 9106842770206531138302697982 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57086 through 57087.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (57086 + i + 1) *
      refinedSplineSample (66557 - (57086 + i) + 1)) = 14403863735183076498410693 := by
  have hc : boundaryPieceBlock 66557 57086 2 444 72 = 14403863735183076498410693 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 57087. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66557 - (56448 + i) + 1)) = 9121246633941714214801108675 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57088 through 57213.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (57088 + i + 1) *
      refinedSplineSample (66557 - (57088 + i) + 1)) = 690865930174100899072238378 := by
  have hc : boundaryPieceBlock 66557 57088 126 445 72 = 690865930174100899072238378 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 57213. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66557 - (56448 + i) + 1)) = 9812112564115815113873347053 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57214 through 57215.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (57214 + i + 1) *
      refinedSplineSample (66557 - (57214 + i) + 1)) = 7620230409348056415284322 := by
  have hc : boundaryPieceBlock 66557 57214 2 445 71 = 7620230409348056415284322 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 57215. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66557 - (56448 + i) + 1)) = 9819732794525163170288631375 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57216 through 57341.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (57216 + i + 1) *
      refinedSplineSample (66557 - (57216 + i) + 1)) = 292545932112782573690282585 := by
  have hc : boundaryPieceBlock 66557 57216 126 446 71 = 292545932112782573690282585 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 57341. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66557 - (56448 + i) + 1)) = 10112278726637945743978913960 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57342 through 57343.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (57342 + i + 1) *
      refinedSplineSample (66557 - (57342 + i) + 1)) = 1943022315183059033872895 := by
  have hc : boundaryPieceBlock 66557 57342 2 446 70 = 1943022315183059033872895 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 57343. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66557 - (56448 + i) + 1)) = 10114221748953128803012786855 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57344 through 57469.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (57344 + i + 1) *
      refinedSplineSample (66557 - (57344 + i) + 1)) = 1215991237313720575179399 := by
  have hc : boundaryPieceBlock 66557 57344 126 447 70 = 1215991237313720575179399 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 57469. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66557 - (56448 + i) + 1)) = 10115437740190442523587966254 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57470 through 57471.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (57470 + i + 1) *
      refinedSplineSample (66557 - (57470 + i) + 1)) = -1629427885216145952332328 := by
  have hc : boundaryPieceBlock 66557 57470 2 447 69 = -1629427885216145952332328 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 57471. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66557 - (56448 + i) + 1)) = 10113808312305226377635633926 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 56448 through 57471.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_880 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66557 - (56448 + i) + 1)) = 10113808312305226377635633926 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
