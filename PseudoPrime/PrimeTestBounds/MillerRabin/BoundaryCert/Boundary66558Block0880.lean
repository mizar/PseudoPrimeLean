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

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56448 through 56574.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66558 - (56448 + i) + 1)) = 2328217678644628880272192606 := by
  have hc : boundaryPieceBlock 66558 56448 127 440 77 = 2328217678644628880272192606 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56575 through 56575.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (56575 + i + 1) *
      refinedSplineSample (66558 - (56575 + i) + 1)) = 17897440906301073101459670 := by
  have hc : boundaryPieceBlock 66558 56575 1 440 76 = 17897440906301073101459670 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 56575. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66558 - (56448 + i) + 1)) = 2346115119550929953373652276 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56576 through 56702.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (56576 + i + 1) *
      refinedSplineSample (66558 - (56576 + i) + 1)) = 2171683003544152763033434573 := by
  have hc : boundaryPieceBlock 66558 56576 127 441 76 = 2171683003544152763033434573 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 56702. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66558 - (56448 + i) + 1)) = 4517798123095082716407086849 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56703 through 56703.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (56703 + i + 1) *
      refinedSplineSample (66558 - (56703 + i) + 1)) = 16144028893950806628859431 := by
  have hc : boundaryPieceBlock 66558 56703 1 441 75 = 16144028893950806628859431 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 56703. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66558 - (56448 + i) + 1)) = 4533942151989033523035946280 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56704 through 56830.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (56704 + i + 1) *
      refinedSplineSample (66558 - (56704 + i) + 1)) = 1894521473501627535689733770 := by
  have hc : boundaryPieceBlock 66558 56704 127 442 75 = 1894521473501627535689733770 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 56830. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66558 - (56448 + i) + 1)) = 6428463625490661058725680050 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56831 through 56831.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (56831 + i + 1) *
      refinedSplineSample (66558 - (56831 + i) + 1)) = 13587040354402577245908655 := by
  have hc : boundaryPieceBlock 66558 56831 1 442 74 = 13587040354402577245908655 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 56831. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66558 - (56448 + i) + 1)) = 6442050665845063635971588705 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56832 through 56958.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (56832 + i + 1) *
      refinedSplineSample (66558 - (56832 + i) + 1)) = 1539606229630454226127147465 := by
  have hc : boundaryPieceBlock 66558 56832 127 443 74 = 1539606229630454226127147465 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 56958. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66558 - (56448 + i) + 1)) = 7981656895475517862098736170 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56959 through 56959.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (56959 + i + 1) *
      refinedSplineSample (66558 - (56959 + i) + 1)) = 10589834382000630430934480 := by
  have hc : boundaryPieceBlock 66558 56959 1 443 73 = 10589834382000630430934480 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 56959. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66558 - (56448 + i) + 1)) = 7992246729857518492529670650 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56960 through 57086.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (56960 + i + 1) *
      refinedSplineSample (66558 - (56960 + i) + 1)) = 1132719450672686765749020062 := by
  have hc : boundaryPieceBlock 66558 56960 127 444 73 = 1132719450672686765749020062 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 57086. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66558 - (56448 + i) + 1)) = 9124966180530205258278690712 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57087 through 57087.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (57087 + i + 1) *
      refinedSplineSample (66558 - (57087 + i) + 1)) = 7215172990716192034378065 := by
  have hc : boundaryPieceBlock 66558 57087 1 444 72 = 7215172990716192034378065 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 57087. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66558 - (56448 + i) + 1)) = 9132181353520921450313068777 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57088 through 57214.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (57088 + i + 1) *
      refinedSplineSample (66558 - (57088 + i) + 1)) = 698020186382276250196924912 := by
  have hc : boundaryPieceBlock 66558 57088 127 445 72 = 698020186382276250196924912 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 57214. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66558 - (56448 + i) + 1)) = 9830201539903197700509993689 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57215 through 57215.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (57215 + i + 1) *
      refinedSplineSample (66558 - (57215 + i) + 1)) = 3822434410238853246936684 := by
  have hc : boundaryPieceBlock 66558 57215 1 445 71 = 3822434410238853246936684 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 57215. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66558 - (56448 + i) + 1)) = 9834023974313436553756930373 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57216 through 57342.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (57216 + i + 1) *
      refinedSplineSample (66558 - (57216 + i) + 1)) = 296329072052001425679329357 := by
  have hc : boundaryPieceBlock 66558 57216 127 446 71 = 296329072052001425679329357 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 57342. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66558 - (56448 + i) + 1)) = 10130353046365437979436259730 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57343 through 57343.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (57343 + i + 1) *
      refinedSplineSample (66558 - (57343 + i) + 1)) = 980191412727716409952675 := by
  have hc : boundaryPieceBlock 66558 57343 1 446 70 = 980191412727716409952675 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 57343. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66558 - (56448 + i) + 1)) = 10131333237778165695846212405 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57344 through 57470.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (57344 + i + 1) *
      refinedSplineSample (66558 - (57344 + i) + 1)) = 2178667907108409623710202 := by
  have hc : boundaryPieceBlock 66558 57344 127 447 70 = 2178667907108409623710202 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 57470. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66558 - (56448 + i) + 1)) = 10133511905685274105469922607 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57471 through 57471.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (57471 + i + 1) *
      refinedSplineSample (66558 - (57471 + i) + 1)) = -807997040865011854571580 := by
  have hc : boundaryPieceBlock 66558 57471 1 447 69 = -807997040865011854571580 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 57471. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66558 - (56448 + i) + 1)) = 10132703908644409093615351027 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 56448 through 57471.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_880 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66558 - (56448 + i) + 1)) = 10132703908644409093615351027 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
