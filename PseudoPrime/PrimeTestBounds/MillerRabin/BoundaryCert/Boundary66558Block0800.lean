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
/-- Verify the signed convolution on indices 51328 through 51454.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66558 - (51328 + i) + 1)) = 66607700080493253257427299026 := by
  have hc : boundaryPieceBlock 66558 51328 127 400 117 = 66607700080493253257427299026 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51455 through 51455.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (51455 + i + 1) *
      refinedSplineSample (66558 - (51455 + i) + 1)) = 447910294158850550461889355 := by
  have hc : boundaryPieceBlock 66558 51455 1 400 116 = 447910294158850550461889355 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51455. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66558 - (51328 + i) + 1)) = 67055610374652103807889188381 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51456 through 51582.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (51456 + i + 1) *
      refinedSplineSample (66558 - (51456 + i) + 1)) = 47872392726364050750604457840 := by
  have hc : boundaryPieceBlock 66558 51456 127 401 116 = 47872392726364050750604457840 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51582. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66558 - (51328 + i) + 1)) = 114928003101016154558493646221 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51583 through 51583.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (51583 + i + 1) *
      refinedSplineSample (66558 - (51583 + i) + 1)) = 309028868028361680345909396 := by
  have hc : boundaryPieceBlock 66558 51583 1 401 115 = 309028868028361680345909396 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51583. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66558 - (51328 + i) + 1)) = 115237031969044516238839555617 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51584 through 51710.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (51584 + i + 1) *
      refinedSplineSample (66558 - (51584 + i) + 1)) = 31447958087979878643995244050 := by
  have hc : boundaryPieceBlock 66558 51584 127 402 115 = 31447958087979878643995244050 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51710. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66558 - (51328 + i) + 1)) = 146684990057024394882834799667 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51711 through 51711.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (51711 + i + 1) *
      refinedSplineSample (66558 - (51711 + i) + 1)) = 189625461383686388772342039 := by
  have hc : boundaryPieceBlock 66558 51711 1 402 114 = 189625461383686388772342039 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51711. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66558 - (51328 + i) + 1)) = 146874615518408081271607141706 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51712 through 51838.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (51712 + i + 1) *
      refinedSplineSample (66558 - (51712 + i) + 1)) = 17612503026950525937692653100 := by
  have hc : boundaryPieceBlock 66558 51712 127 403 114 = 17612503026950525937692653100 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51838. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66558 - (51328 + i) + 1)) = 164487118545358607209299794806 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51839 through 51839.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (51839 + i + 1) *
      refinedSplineSample (66558 - (51839 + i) + 1)) = 91332685120878798392927244 := by
  have hc : boundaryPieceBlock 66558 51839 1 403 113 = 91332685120878798392927244 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51839. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66558 - (51328 + i) + 1)) = 164578451230479486007692722050 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51840 through 51966.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (51840 + i + 1) *
      refinedSplineSample (66558 - (51840 + i) + 1)) = 6505857849671545413829158709 := by
  have hc : boundaryPieceBlock 66558 51840 127 404 113 = 6505857849671545413829158709 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51966. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66558 - (51328 + i) + 1)) = 171084309080151031421521880759 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51967 through 51967.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (51967 + i + 1) *
      refinedSplineSample (66558 - (51967 + i) + 1)) = 14730390194024496630404051 := by
  have hc : boundaryPieceBlock 66558 51967 1 404 112 = 14730390194024496630404051 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51967. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66558 - (51328 + i) + 1)) = 171099039470345055918152284810 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51968 through 52094.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (51968 + i + 1) *
      refinedSplineSample (66558 - (51968 + i) + 1)) = -1862928553282088568011117344 := by
  have hc : boundaryPieceBlock 66558 51968 127 405 112 = -1862928553282088568011117344 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52094. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66558 - (51328 + i) + 1)) = 169236110917062967350141167466 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52095 through 52095.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (52095 + i + 1) *
      refinedSplineSample (66558 - (52095 + i) + 1)) = -40599168984446170980405720 := by
  have hc : boundaryPieceBlock 66558 52095 1 405 111 = -40599168984446170980405720 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52095. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66558 - (51328 + i) + 1)) = 169195511748078521179160761746 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52096 through 52222.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (52096 + i + 1) *
      refinedSplineSample (66558 - (52096 + i) + 1)) = -7600510666390016399228847470 := by
  have hc : boundaryPieceBlock 66558 52096 127 406 111 = -7600510666390016399228847470 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52222. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66558 - (51328 + i) + 1)) = 161595001081688504779931914276 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52223 through 52223.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (52223 + i + 1) *
      refinedSplineSample (66558 - (52223 + i) + 1)) = -75896544732532531690379630 := by
  have hc : boundaryPieceBlock 66558 52223 1 406 110 = -75896544732532531690379630 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52223. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66558 - (51328 + i) + 1)) = 161519104536955972248241534646 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52224 through 52350.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (52224 + i + 1) *
      refinedSplineSample (66558 - (52224 + i) + 1)) = -10912599848400819799611179663 := by
  have hc : boundaryPieceBlock 66558 52224 127 407 110 = -10912599848400819799611179663 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52350. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66558 - (51328 + i) + 1)) = 150606504688555152448630354983 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52351 through 52351.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (52351 + i + 1) *
      refinedSplineSample (66558 - (52351 + i) + 1)) = -93143930325404247033593124 := by
  have hc : boundaryPieceBlock 66558 52351 1 407 109 = -93143930325404247033593124 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52351. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66558 - (51328 + i) + 1)) = 150513360758229748201596761859 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 51328 through 52351.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_800 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66558 - (51328 + i) + 1)) = 150513360758229748201596761859 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
