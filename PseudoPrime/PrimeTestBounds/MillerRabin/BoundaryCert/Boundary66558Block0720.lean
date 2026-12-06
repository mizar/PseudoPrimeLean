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
/-- Verify the signed convolution on indices 46208 through 46334.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66558 - (46208 + i) + 1)) = -697704708115418136683812018221 := by
  have hc : boundaryPieceBlock 66558 46208 127 360 157 = -697704708115418136683812018221 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46335 through 46335.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (46335 + i + 1) *
      refinedSplineSample (66558 - (46335 + i) + 1)) = -6245650672322940018488916070 := by
  have hc : boundaryPieceBlock 66558 46335 1 360 156 = -6245650672322940018488916070 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46335. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66558 - (46208 + i) + 1)) = -703950358787741076702300934291 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46336 through 46462.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (46336 + i + 1) *
      refinedSplineSample (66558 - (46336 + i) + 1)) = -876265055943565614285104352637 := by
  have hc : boundaryPieceBlock 66558 46336 127 361 156 = -876265055943565614285104352637 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46462. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66558 - (46208 + i) + 1)) = -1580215414731306690987405286928 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46463 through 46463.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (46463 + i + 1) *
      refinedSplineSample (66558 - (46463 + i) + 1)) = -7505821675218855554807292651 := by
  have hc : boundaryPieceBlock 66558 46463 1 361 155 = -7505821675218855554807292651 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46463. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66558 - (46208 + i) + 1)) = -1587721236406525546542212579579 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46464 through 46590.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (46464 + i + 1) *
      refinedSplineSample (66558 - (46464 + i) + 1)) = -1018533647087703144648967353718 := by
  have hc : boundaryPieceBlock 66558 46464 127 362 155 = -1018533647087703144648967353718 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46590. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66558 - (46208 + i) + 1)) = -2606254883494228691191179933297 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46591 through 46591.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (46591 + i + 1) *
      refinedSplineSample (66558 - (46591 + i) + 1)) = -8489140871485115048155705246 := by
  have hc : boundaryPieceBlock 66558 46591 1 362 154 = -8489140871485115048155705246 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46591. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66558 - (46208 + i) + 1)) = -2614744024365713806239335638543 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46592 through 46718.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (46592 + i + 1) *
      refinedSplineSample (66558 - (46592 + i) + 1)) = -1126808819078811013138072866576 := by
  have hc : boundaryPieceBlock 66558 46592 127 363 154 = -1126808819078811013138072866576 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46718. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66558 - (46208 + i) + 1)) = -3741552843444524819377408505119 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46719 through 46719.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (46719 + i + 1) *
      refinedSplineSample (66558 - (46719 + i) + 1)) = -9214121909949876848138836374 := by
  have hc : boundaryPieceBlock 66558 46719 1 363 153 = -9214121909949876848138836374 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46719. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66558 - (46208 + i) + 1)) = -3750766965354474696225547341493 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46720 through 46846.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (46720 + i + 1) *
      refinedSplineSample (66558 - (46720 + i) + 1)) = -1203494048297233204713757797517 := by
  have hc : boundaryPieceBlock 66558 46720 127 364 153 = -1203494048297233204713757797517 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46846. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66558 - (46208 + i) + 1)) = -4954261013651707900939305139010 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46847 through 46847.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (46847 + i + 1) *
      refinedSplineSample (66558 - (46847 + i) + 1)) = -9700093513837800512665380352 := by
  have hc : boundaryPieceBlock 66558 46847 1 364 152 = -9700093513837800512665380352 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46847. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66558 - (46208 + i) + 1)) = -4963961107165545701451970519362 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46848 through 46974.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (46848 + i + 1) *
      refinedSplineSample (66558 - (46848 + i) + 1)) = -1251093832173246769108787511393 := by
  have hc : boundaryPieceBlock 66558 46848 127 365 152 = -1251093832173246769108787511393 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46974. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66558 - (46208 + i) + 1)) = -6215054939338792470560758030755 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46975 through 46975.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (46975 + i + 1) *
      refinedSplineSample (66558 - (46975 + i) + 1)) = -9967137787810853815805976135 := by
  have hc : boundaryPieceBlock 66558 46975 1 365 151 = -9967137787810853815805976135 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46975. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66558 - (46208 + i) + 1)) = -6225022077126603324376564006890 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46976 through 47102.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (46976 + i + 1) *
      refinedSplineSample (66558 - (46976 + i) + 1)) = -1272190822173761296117771636114 := by
  have hc : boundaryPieceBlock 66558 46976 127 366 151 = -1272190822173761296117771636114 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 47102. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66558 - (46208 + i) + 1)) = -7497212899300364620494335643004 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47103 through 47103.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (47103 + i + 1) *
      refinedSplineSample (66558 - (47103 + i) + 1)) = -10035798812149346595683991957 := by
  have hc : boundaryPieceBlock 66558 47103 1 366 150 = -10035798812149346595683991957 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 47103. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66558 - (46208 + i) + 1)) = -7507248698112513967090019634961 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47104 through 47230.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (47104 + i + 1) *
      refinedSplineSample (66558 - (47104 + i) + 1)) = -1269409166118989084860157835427 := by
  have hc : boundaryPieceBlock 66558 47104 127 367 150 = -1269409166118989084860157835427 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 47230. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66558 - (46208 + i) + 1)) = -8776657864231503051950177470388 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47231 through 47231.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (47231 + i + 1) *
      refinedSplineSample (66558 - (47231 + i) + 1)) = -9926833563328095688566748554 := by
  have hc : boundaryPieceBlock 66558 47231 1 367 149 = -9926833563328095688566748554 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 47231. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66558 - (46208 + i) + 1)) = -8786584697794831147638744218942 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 46208 through 47231.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_720 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66558 - (46208 + i) + 1)) = -8786584697794831147638744218942 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
