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
/-- Verify the signed convolution on indices 23680 through 23806.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66558 - (23680 + i) + 1)) = 21576264452975645502899081436873 := by
  have hc : boundaryPieceBlock 66558 23680 127 184 333 = 21576264452975645502899081436873 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23807 through 23807.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (23807 + i + 1) *
      refinedSplineSample (66558 - (23807 + i) + 1)) = 175413958989129577291257718978 := by
  have hc : boundaryPieceBlock 66558 23807 1 184 332 = 175413958989129577291257718978 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 23807. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66558 - (23680 + i) + 1)) = 21751678411964775080190339155851 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23808 through 23934.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (23808 + i + 1) *
      refinedSplineSample (66558 - (23808 + i) + 1)) = 22987159794535629784112944654785 := by
  have hc : boundaryPieceBlock 66558 23808 127 185 332 = 22987159794535629784112944654785 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 23934. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66558 - (23680 + i) + 1)) = 44738838206500404864303283810636 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23935 through 23935.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (23935 + i + 1) *
      refinedSplineSample (66558 - (23935 + i) + 1)) = 186619573563505583044519380710 := by
  have hc : boundaryPieceBlock 66558 23935 1 185 331 = 186619573563505583044519380710 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 23935. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66558 - (23680 + i) + 1)) = 44925457780063910447347803191346 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23936 through 24062.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (23936 + i + 1) *
      refinedSplineSample (66558 - (23936 + i) + 1)) = 24421498603404938537155352666846 := by
  have hc : boundaryPieceBlock 66558 23936 127 186 331 = 24421498603404938537155352666846 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24062. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66558 - (23680 + i) + 1)) = 69346956383468848984503155858192 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24063 through 24063.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (24063 + i + 1) *
      refinedSplineSample (66558 - (24063 + i) + 1)) = 197998006013994995515261447520 := by
  have hc : boundaryPieceBlock 66558 24063 1 186 330 = 197998006013994995515261447520 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24063. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66558 - (23680 + i) + 1)) = 69544954389482843980018417305712 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24064 through 24190.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (24064 + i + 1) *
      refinedSplineSample (66558 - (24064 + i) + 1)) = 25876280589317304976034491316919 := by
  have hc : boundaryPieceBlock 66558 24064 127 187 330 = 25876280589317304976034491316919 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24190. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66558 - (23680 + i) + 1)) = 95421234978800148956052908622631 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24191 through 24191.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (24191 + i + 1) *
      refinedSplineSample (66558 - (24191 + i) + 1)) = 209525537470079517619526519280 := by
  have hc : boundaryPieceBlock 66558 24191 1 187 329 = 209525537470079517619526519280 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24191. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66558 - (23680 + i) + 1)) = 95630760516270228473672435141911 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24192 through 24318.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (24192 + i + 1) *
      refinedSplineSample (66558 - (24192 + i) + 1)) = 27348490025330823181387062202709 := by
  have hc : boundaryPieceBlock 66558 24192 127 188 329 = 27348490025330823181387062202709 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24318. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66558 - (23680 + i) + 1)) = 122979250541601051655059497344620 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24319 through 24319.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (24319 + i + 1) *
      refinedSplineSample (66558 - (24319 + i) + 1)) = 221178410552678026987833496470 := by
  have hc : boundaryPieceBlock 66558 24319 1 188 328 = 221178410552678026987833496470 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24319. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66558 - (23680 + i) + 1)) = 123200428952153729682047330841090 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24320 through 24446.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (24320 + i + 1) *
      refinedSplineSample (66558 - (24320 + i) + 1)) = 28835104310337143387560639710357 := by
  have hc : boundaryPieceBlock 66558 24320 127 189 328 = 28835104310337143387560639710357 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24446. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66558 - (23680 + i) + 1)) = 152035533262490873069607970551447 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24447 through 24447.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (24447 + i + 1) *
      refinedSplineSample (66558 - (24447 + i) + 1)) = 232932815731224794751201546589 := by
  have hc : boundaryPieceBlock 66558 24447 1 189 327 = 232932815731224794751201546589 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24447. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66558 - (23680 + i) + 1)) = 152268466078222097864359172098036 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24448 through 24574.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (24448 + i + 1) *
      refinedSplineSample (66558 - (24448 + i) + 1)) = 30333118432796223325066346360018 := by
  have hc : boundaryPieceBlock 66558 24448 127 190 327 = 30333118432796223325066346360018 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24574. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66558 - (23680 + i) + 1)) = 182601584511018321189425518458054 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24575 through 24575.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (24575 + i + 1) *
      refinedSplineSample (66558 - (24575 + i) + 1)) = 244765307772559678347568236450 := by
  have hc : boundaryPieceBlock 66558 24575 1 190 326 = 244765307772559678347568236450 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24575. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66558 - (23680 + i) + 1)) = 182846349818790880867773086694504 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24576 through 24702.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (24576 + i + 1) *
      refinedSplineSample (66558 - (24576 + i) + 1)) = 31839599822820031531986019468867 := by
  have hc : boundaryPieceBlock 66558 24576 127 191 326 = 31839599822820031531986019468867 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24702. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66558 - (23680 + i) + 1)) = 214685949641610912399759106163371 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24703 through 24703.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (24703 + i + 1) *
      refinedSplineSample (66558 - (24703 + i) + 1)) = 256653196611241561566863597490 := by
  have hc : boundaryPieceBlock 66558 24703 1 191 325 = 256653196611241561566863597490 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24703. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66558 - (23680 + i) + 1)) = 214942602838222153961325969760861 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 23680 through 24703.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_368 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66558 - (23680 + i) + 1)) = 214942602838222153961325969760861 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
