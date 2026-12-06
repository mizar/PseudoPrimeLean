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
/-- Verify the signed convolution on indices 31872 through 31998.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66558 - (31872 + i) + 1)) = 92215377662422307546194599169325 := by
  have hc : boundaryPieceBlock 66558 31872 127 248 269 = 92215377662422307546194599169325 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31999 through 31999.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (31999 + i + 1) *
      refinedSplineSample (66558 - (31999 + i) + 1)) = 727429613524322676275639020716 := by
  have hc : boundaryPieceBlock 66558 31999 1 248 268 = 727429613524322676275639020716 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 31999. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66558 - (31872 + i) + 1)) = 92942807275946630222470238190041 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32000 through 32126.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (32000 + i + 1) *
      refinedSplineSample (66558 - (32000 + i) + 1)) = 92541087987355493671014596589914 := by
  have hc : boundaryPieceBlock 66558 32000 127 249 268 = 92541087987355493671014596589914 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32126. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66558 - (31872 + i) + 1)) = 185483895263302123893484834779955 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32127 through 32127.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (32127 + i + 1) *
      refinedSplineSample (66558 - (32127 + i) + 1)) = 729867834259141471910408017080 := by
  have hc : boundaryPieceBlock 66558 32127 1 249 267 = 729867834259141471910408017080 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32127. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66558 - (31872 + i) + 1)) = 186213763097561265365395242797035 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32128 through 32254.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (32128 + i + 1) *
      refinedSplineSample (66558 - (32128 + i) + 1)) = 92834648701781696915927921703124 := by
  have hc : boundaryPieceBlock 66558 32128 127 250 267 = 92834648701781696915927921703124 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32254. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66558 - (31872 + i) + 1)) = 279048411799342962281323164500159 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32255 through 32255.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (32255 + i + 1) *
      refinedSplineSample (66558 - (32255 + i) + 1)) = 732052488046247989403764497120 := by
  have hc : boundaryPieceBlock 66558 32255 1 250 266 = 732052488046247989403764497120 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32255. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66558 - (31872 + i) + 1)) = 279780464287389210270726928997279 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32256 through 32382.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (32256 + i + 1) *
      refinedSplineSample (66558 - (32256 + i) + 1)) = 93095967083453754638995427330645 := by
  have hc : boundaryPieceBlock 66558 32256 127 251 266 = 93095967083453754638995427330645 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32382. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66558 - (31872 + i) + 1)) = 372876431370842964909722356327924 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32383 through 32383.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (32383 + i + 1) *
      refinedSplineSample (66558 - (32383 + i) + 1)) = 733982918898146693434738588212 := by
  have hc : boundaryPieceBlock 66558 32383 1 251 265 = 733982918898146693434738588212 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32383. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66558 - (31872 + i) + 1)) = 373610414289741111603157094916136 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32384 through 32510.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (32384 + i + 1) *
      refinedSplineSample (66558 - (32384 + i) + 1)) = 93324917006751600061451654995843 := by
  have hc : boundaryPieceBlock 66558 32384 127 252 265 = 93324917006751600061451654995843 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32510. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66558 - (31872 + i) + 1)) = 466935331296492711664608749911979 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32511 through 32511.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (32511 + i + 1) *
      refinedSplineSample (66558 - (32511 + i) + 1)) = 735657812146938521993946095484 := by
  have hc : boundaryPieceBlock 66558 32511 1 252 264 = 735657812146938521993946095484 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32511. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66558 - (31872 + i) + 1)) = 467670989108639650186602696007463 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32512 through 32638.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (32512 + i + 1) *
      refinedSplineSample (66558 - (32512 + i) + 1)) = 93521350979903453243839083277486 := by
  have hc : boundaryPieceBlock 66558 32512 127 253 264 = 93521350979903453243839083277486 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32638. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66558 - (31872 + i) + 1)) = 561192340088543103430441779284949 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32639 through 32639.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (32639 + i + 1) *
      refinedSplineSample (66558 - (32639 + i) + 1)) = 737076268199315584639867964078 := by
  have hc : boundaryPieceBlock 66558 32639 1 253 263 = 737076268199315584639867964078 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32639. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66558 - (31872 + i) + 1)) = 561929416356742419015081647249027 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32640 through 32766.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (32640 + i + 1) *
      refinedSplineSample (66558 - (32640 + i) + 1)) = 93685197020626293387574628810735 := by
  have hc : boundaryPieceBlock 66558 32640 127 254 263 = 93685197020626293387574628810735 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32766. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66558 - (31872 + i) + 1)) = 655614613377368712402656276059762 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32767 through 32767.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (32767 + i + 1) *
      refinedSplineSample (66558 - (32767 + i) + 1)) = 738238006616433555578337732760 := by
  have hc : boundaryPieceBlock 66558 32767 1 254 262 = 738238006616433555578337732760 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32767. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66558 - (31872 + i) + 1)) = 656352851383985145958234613792522 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32768 through 32894.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (32768 + i + 1) *
      refinedSplineSample (66558 - (32768 + i) + 1)) = 93816416091906446375404921386008 := by
  have hc : boundaryPieceBlock 66558 32768 127 255 262 = 93816416091906446375404921386008 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32894. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66558 - (31872 + i) + 1)) = 750169267475891592333639535178530 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32895 through 32895.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (32895 + i + 1) *
      refinedSplineSample (66558 - (32895 + i) + 1)) = 739142610927525586380888407690 := by
  have hc : boundaryPieceBlock 66558 32895 1 255 261 = 739142610927525586380888407690 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32895. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66558 - (31872 + i) + 1)) = 750908410086819117920020423586220 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 31872 through 32895.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_496 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66558 - (31872 + i) + 1)) = 750908410086819117920020423586220 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
