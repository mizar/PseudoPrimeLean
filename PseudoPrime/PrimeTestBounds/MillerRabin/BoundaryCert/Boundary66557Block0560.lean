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
/-- Verify the signed convolution on indices 35968 through 36093.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66557 - (35968 + i) + 1)) = 85874993595544624346937546281535 := by
  have hc : boundaryPieceBlock 66557 35968 126 280 237 = 85874993595544624346937546281535 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36094 through 36095.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (36094 + i + 1) *
      refinedSplineSample (66557 - (36094 + i) + 1)) = 1357695164758058635859258438908 := by
  have hc : boundaryPieceBlock 66557 36094 2 280 236 = 1357695164758058635859258438908 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36095. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66557 - (35968 + i) + 1)) = 87232688760302682982796804720443 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36096 through 36221.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (36096 + i + 1) *
      refinedSplineSample (66557 - (36096 + i) + 1)) = 85185155124698300901697084464236 := by
  have hc : boundaryPieceBlock 66557 36096 126 281 236 = 85185155124698300901697084464236 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36221. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66557 - (35968 + i) + 1)) = 172417843885000983884493889184679 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36222 through 36223.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (36222 + i + 1) *
      refinedSplineSample (66557 - (36222 + i) + 1)) = 1346519398980580538518497498601 := by
  have hc : boundaryPieceBlock 66557 36222 2 281 235 = 1346519398980580538518497498601 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36223. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66557 - (35968 + i) + 1)) = 173764363283981564423012386683280 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36224 through 36349.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (36224 + i + 1) *
      refinedSplineSample (66557 - (36224 + i) + 1)) = 84467003919933524672494006087642 := by
  have hc : boundaryPieceBlock 66557 36224 126 282 235 = 84467003919933524672494006087642 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36349. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66557 - (35968 + i) + 1)) = 258231367203915089095506392770922 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36350 through 36351.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (36350 + i + 1) *
      refinedSplineSample (66557 - (36350 + i) + 1)) = 1334898032223977214432307315452 := by
  have hc : boundaryPieceBlock 66557 36350 2 282 234 = 1334898032223977214432307315452 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36351. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66557 - (35968 + i) + 1)) = 259566265236139066309938700086374 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36352 through 36477.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (36352 + i + 1) *
      refinedSplineSample (66557 - (36352 + i) + 1)) = 83721028583388688421915523709066 := by
  have hc : boundaryPieceBlock 66557 36352 126 283 234 = 83721028583388688421915523709066 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36477. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66557 - (35968 + i) + 1)) = 343287293819527754731854223795440 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36478 through 36479.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (36478 + i + 1) *
      refinedSplineSample (66557 - (36478 + i) + 1)) = 1322839074763453087821786059598 := by
  have hc : boundaryPieceBlock 66557 36478 2 283 233 = 1322839074763453087821786059598 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36479. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66557 - (35968 + i) + 1)) = 344610132894291207819676009855038 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36480 through 36605.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (36480 + i + 1) *
      refinedSplineSample (66557 - (36480 + i) + 1)) = 82947763124829586783892957945942 := by
  have hc : boundaryPieceBlock 66557 36480 126 284 233 = 82947763124829586783892957945942 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36605. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66557 - (35968 + i) + 1)) = 427557896019120794603568967800980 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36606 through 36607.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (36606 + i + 1) *
      refinedSplineSample (66557 - (36606 + i) + 1)) = 1310351430908077064583090418851 := by
  have hc : boundaryPieceBlock 66557 36606 2 284 232 = 1310351430908077064583090418851 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36607. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66557 - (35968 + i) + 1)) = 428868247450028871668152058219831 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36608 through 36733.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (36608 + i + 1) *
      refinedSplineSample (66557 - (36608 + i) + 1)) = 82147770801322132232946544295225 := by
  have hc : boundaryPieceBlock 66557 36608 126 285 232 = 82147770801322132232946544295225 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36733. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66557 - (35968 + i) + 1)) = 511016018251351003901098602515056 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36734 through 36735.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (36734 + i + 1) *
      refinedSplineSample (66557 - (36734 + i) + 1)) = 1297444007676266147795929862568 := by
  have hc : boundaryPieceBlock 66557 36734 2 285 231 = 1297444007676266147795929862568 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36735. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66557 - (35968 + i) + 1)) = 512313462259027270048894532377624 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36736 through 36861.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (36736 + i + 1) *
      refinedSplineSample (66557 - (36736 + i) + 1)) = 81321615378185109226406908651665 := by
  have hc : boundaryPieceBlock 66557 36736 126 286 231 = 81321615378185109226406908651665 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36861. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66557 - (35968 + i) + 1)) = 593635077637212379275301441029289 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36862 through 36863.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (36862 + i + 1) *
      refinedSplineSample (66557 - (36862 + i) + 1)) = 1284125787297559768936272737160 := by
  have hc : boundaryPieceBlock 66557 36862 2 286 230 = 1284125787297559768936272737160 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36863. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66557 - (35968 + i) + 1)) = 594919203424509939044237713766449 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36864 through 36989.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (36864 + i + 1) *
      refinedSplineSample (66557 - (36864 + i) + 1)) = 80469859826555136814962798260100 := by
  have hc : boundaryPieceBlock 66557 36864 126 287 230 = 80469859826555136814962798260100 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36989. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66557 - (35968 + i) + 1)) = 675389063251065075859200512026549 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36990 through 36991.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (36990 + i + 1) *
      refinedSplineSample (66557 - (36990 + i) + 1)) = 1270405669349046326522768649926 := by
  have hc : boundaryPieceBlock 66557 36990 2 287 229 = 1270405669349046326522768649926 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36991. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66557 - (35968 + i) + 1)) = 676659468920414122185723280676475 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 35968 through 36991.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_560 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66557 - (35968 + i) + 1)) = 676659468920414122185723280676475 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
