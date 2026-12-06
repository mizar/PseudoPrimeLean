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
/-- Verify the signed convolution on indices 50304 through 50429.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66557 - (50304 + i) + 1)) = 220917142581943996124540599134 := by
  have hc : boundaryPieceBlock 66557 50304 126 392 125 = 220917142581943996124540599134 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50430 through 50431.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (50430 + i + 1) *
      refinedSplineSample (66557 - (50430 + i) + 1)) = 3424604764133057055340774338 := by
  have hc : boundaryPieceBlock 66557 50430 2 392 124 = 3424604764133057055340774338 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50431. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66557 - (50304 + i) + 1)) = 224341747346077053179881373472 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50432 through 50557.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (50432 + i + 1) *
      refinedSplineSample (66557 - (50432 + i) + 1)) = 209050690088460330644591571927 := by
  have hc : boundaryPieceBlock 66557 50432 126 393 124 = 209050690088460330644591571927 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50557. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66557 - (50304 + i) + 1)) = 433392437434537383824472945399 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50558 through 50559.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (50558 + i + 1) *
      refinedSplineSample (66557 - (50558 + i) + 1)) = 3200871498292688408520634206 := by
  have hc : boundaryPieceBlock 66557 50558 2 393 123 = 3200871498292688408520634206 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50559. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66557 - (50304 + i) + 1)) = 436593308932830072232993579605 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50560 through 50685.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (50560 + i + 1) *
      refinedSplineSample (66557 - (50560 + i) + 1)) = 193064488554756432716106521245 := by
  have hc : boundaryPieceBlock 66557 50560 126 394 123 = 193064488554756432716106521245 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50685. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66557 - (50304 + i) + 1)) = 629657797487586504949100100850 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50686 through 50687.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (50686 + i + 1) *
      refinedSplineSample (66557 - (50686 + i) + 1)) = 2919874802429556477194571294 := by
  have hc : boundaryPieceBlock 66557 50686 2 394 122 = 2919874802429556477194571294 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50687. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66557 - (50304 + i) + 1)) = 632577672290016061426294672144 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50688 through 50813.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (50688 + i + 1) *
      refinedSplineSample (66557 - (50688 + i) + 1)) = 173990745631823699664587025742 := by
  have hc : boundaryPieceBlock 66557 50688 126 395 122 = 173990745631823699664587025742 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50813. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66557 - (50304 + i) + 1)) = 806568417921839761090881697886 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50814 through 50815.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (50814 + i + 1) *
      refinedSplineSample (66557 - (50814 + i) + 1)) = 2598101207758904851116540398 := by
  have hc : boundaryPieceBlock 66557 50814 2 395 121 = 2598101207758904851116540398 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50815. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66557 - (50304 + i) + 1)) = 809166519129598665941998238284 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50816 through 50941.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (50816 + i + 1) *
      refinedSplineSample (66557 - (50816 + i) + 1)) = 152854302762132727135208941774 := by
  have hc : boundaryPieceBlock 66557 50816 126 396 121 = 152854302762132727135208941774 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50941. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66557 - (50304 + i) + 1)) = 962020821891731393077207180058 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50942 through 50943.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (50942 + i + 1) *
      refinedSplineSample (66557 - (50942 + i) + 1)) = 2251500522491117374291738136 := by
  have hc : boundaryPieceBlock 66557 50942 2 396 120 = 2251500522491117374291738136 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50943. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66557 - (50304 + i) + 1)) = 964272322414222510451498918194 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50944 through 51069.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (50944 + i + 1) *
      refinedSplineSample (66557 - (50944 + i) + 1)) = 130634084876829128058222762608 := by
  have hc : boundaryPieceBlock 66557 50944 126 397 120 = 130634084876829128058222762608 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 51069. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66557 - (50304 + i) + 1)) = 1094906407291051638509721680802 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51070 through 51071.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (51070 + i + 1) *
      refinedSplineSample (66557 - (51070 + i) + 1)) = 1895122331521066214611231897 := by
  have hc : boundaryPieceBlock 66557 51070 2 397 119 = 1895122331521066214611231897 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 51071. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66557 - (50304 + i) + 1)) = 1096801529622572704724332912699 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51072 through 51197.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (51072 + i + 1) *
      refinedSplineSample (66557 - (51072 + i) + 1)) = 108234843320712720981657855899 := by
  have hc : boundaryPieceBlock 66557 51072 126 398 119 = 108234843320712720981657855899 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 51197. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66557 - (50304 + i) + 1)) = 1205036372943285425705990768598 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51198 through 51199.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (51198 + i + 1) *
      refinedSplineSample (66557 - (51198 + i) + 1)) = 1542576562473987604982498339 := by
  have hc : boundaryPieceBlock 66557 51198 2 398 118 = 1542576562473987604982498339 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 51199. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66557 - (50304 + i) + 1)) = 1206578949505759413310973266937 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51200 through 51325.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (51200 + i + 1) *
      refinedSplineSample (66557 - (51200 + i) + 1)) = 86463566941981021147218266387 := by
  have hc : boundaryPieceBlock 66557 51200 126 399 118 = 86463566941981021147218266387 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 51325. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66557 - (50304 + i) + 1)) = 1293042516447740434458191533324 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51326 through 51327.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (51326 + i + 1) *
      refinedSplineSample (66557 - (51326 + i) + 1)) = 1205816061197326358088989809 := by
  have hc : boundaryPieceBlock 66557 51326 2 399 117 = 1205816061197326358088989809 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 51327. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66557 - (50304 + i) + 1)) = 1294248332508937760816280523133 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 50304 through 51327.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_784 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66557 - (50304 + i) + 1)) = 1294248332508937760816280523133 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
