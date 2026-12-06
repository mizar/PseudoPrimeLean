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
/-- Verify the signed convolution on indices 12416 through 12540.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66556 - (12416 + i) + 1)) = 12770277451535775487813918770 := by
  have hc : boundaryPieceBlock 66556 12416 125 96 421 = 12770277451535775487813918770 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12541 through 12543.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (12541 + i + 1) *
      refinedSplineSample (66556 - (12541 + i) + 1)) = 315847137193593743664197412 := by
  have hc : boundaryPieceBlock 66556 12541 3 96 420 = 315847137193593743664197412 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 12543. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66556 - (12416 + i) + 1)) = 13086124588729369231478116182 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12544 through 12668.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (12544 + i + 1) *
      refinedSplineSample (66556 - (12544 + i) + 1)) = 13385755898621300424350608168 := by
  have hc : boundaryPieceBlock 66556 12544 125 97 420 = 13385755898621300424350608168 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 12668. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66556 - (12416 + i) + 1)) = 26471880487350669655828724350 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12669 through 12671.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (12669 + i + 1) *
      refinedSplineSample (66556 - (12669 + i) + 1)) = 324452360228362045390606797 := by
  have hc : boundaryPieceBlock 66556 12669 3 97 419 = 324452360228362045390606797 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 12671. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66556 - (12416 + i) + 1)) = 26796332847579031701219331147 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12672 through 12796.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (12672 + i + 1) *
      refinedSplineSample (66556 - (12672 + i) + 1)) = 13457229755618112735156933355 := by
  have hc : boundaryPieceBlock 66556 12672 125 98 419 = 13457229755618112735156933355 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 12796. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66556 - (12416 + i) + 1)) = 40253562603197144436376264502 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12797 through 12799.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (12797 + i + 1) *
      refinedSplineSample (66556 - (12797 + i) + 1)) = 318970424281566162476155258 := by
  have hc : boundaryPieceBlock 66556 12797 3 98 418 = 318970424281566162476155258 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 12799. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66556 - (12416 + i) + 1)) = 40572533027478710598852419760 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12800 through 12924.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (12800 + i + 1) *
      refinedSplineSample (66556 - (12800 + i) + 1)) = 12910479558418808137003332110 := by
  have hc : boundaryPieceBlock 66556 12800 125 99 418 = 12910479558418808137003332110 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 12924. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66556 - (12416 + i) + 1)) = 53483012585897518735855751870 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12925 through 12927.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (12925 + i + 1) *
      refinedSplineSample (66556 - (12925 + i) + 1)) = 297987743004943502491425658 := by
  have hc : boundaryPieceBlock 66556 12925 3 99 417 = 297987743004943502491425658 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 12927. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66556 - (12416 + i) + 1)) = 53781000328902462238347177528 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12928 through 13052.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (12928 + i + 1) *
      refinedSplineSample (66556 - (12928 + i) + 1)) = 11690868124745520907250447984 := by
  have hc : boundaryPieceBlock 66556 12928 125 100 417 = 11690868124745520907250447984 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13052. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66556 - (12416 + i) + 1)) = 65471868453647983145597625512 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13053 through 13055.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (13053 + i + 1) *
      refinedSplineSample (66556 - (13053 + i) + 1)) = 260313836125796814309843908 := by
  have hc : boundaryPieceBlock 66556 13053 3 100 416 = 260313836125796814309843908 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13055. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66556 - (12416 + i) + 1)) = 65732182289773779959907469420 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13056 through 13180.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (13056 + i + 1) *
      refinedSplineSample (66556 - (13056 + i) + 1)) = 9767210856352219064386219599 := by
  have hc : boundaryPieceBlock 66556 13056 125 101 416 = 9767210856352219064386219599 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13180. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66556 - (12416 + i) + 1)) = 75499393146125999024293689019 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13181 through 13183.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (13181 + i + 1) *
      refinedSplineSample (66556 - (13181 + i) + 1)) = 205818628839779502505580983 := by
  have hc : boundaryPieceBlock 66556 13181 3 101 415 = 205818628839779502505580983 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13183. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66556 - (12416 + i) + 1)) = 75705211774965778526799270002 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13184 through 13308.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (13184 + i + 1) *
      refinedSplineSample (66556 - (13184 + i) + 1)) = 7180380839275583248566792127 := by
  have hc : boundaryPieceBlock 66556 13184 125 102 415 = 7180380839275583248566792127 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13308. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66556 - (12416 + i) + 1)) = 82885592614241361775366062129 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13309 through 13311.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (13309 + i + 1) *
      refinedSplineSample (66556 - (13309 + i) + 1)) = 136639353903150524441486100 := by
  have hc : boundaryPieceBlock 66556 13309 3 102 414 = 136639353903150524441486100 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13311. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66556 - (12416 + i) + 1)) = 83022231968144512299807548229 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13312 through 13436.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (13312 + i + 1) *
      refinedSplineSample (66556 - (13312 + i) + 1)) = 4052577759812163981436514577 := by
  have hc : boundaryPieceBlock 66556 13312 125 103 414 = 4052577759812163981436514577 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13436. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66556 - (12416 + i) + 1)) = 87074809727956676281244062806 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13437 through 13439.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (13437 + i + 1) *
      refinedSplineSample (66556 - (13437 + i) + 1)) = 56411580439657109925591123 := by
  have hc : boundaryPieceBlock 66556 13437 3 103 413 = 56411580439657109925591123 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13439. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66556 - (12416 + i) + 1)) = 87131221308396333391169653929 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 12416 through 13439.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_192 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66556 - (12416 + i) + 1)) = 87131221308396333391169653929 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
