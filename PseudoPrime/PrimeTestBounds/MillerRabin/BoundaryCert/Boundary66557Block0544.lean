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
/-- Verify the signed convolution on indices 34944 through 35069.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66557 - (34944 + i) + 1)) = 90324899464200625260736309164485 := by
  have hc : boundaryPieceBlock 66557 34944 126 272 245 = 90324899464200625260736309164485 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35070 through 35071.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (35070 + i + 1) *
      refinedSplineSample (66557 - (35070 + i) + 1)) = 1430244464285564188172424867998 := by
  have hc : boundaryPieceBlock 66557 35070 2 272 244 = 1430244464285564188172424867998 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35071. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66557 - (34944 + i) + 1)) = 91755143928486189448908734032483 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35072 through 35197.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (35072 + i + 1) *
      refinedSplineSample (66557 - (35072 + i) + 1)) = 89875591184907584274407297563860 := by
  have hc : boundaryPieceBlock 66557 35072 126 273 244 = 89875591184907584274407297563860 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35197. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66557 - (34944 + i) + 1)) = 181630735113393773723316031596343 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35198 through 35199.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (35198 + i + 1) *
      refinedSplineSample (66557 - (35198 + i) + 1)) = 1422865411149341524511089562794 := by
  have hc : boundaryPieceBlock 66557 35198 2 273 243 = 1422865411149341524511089562794 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35199. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66557 - (34944 + i) + 1)) = 183053600524543115247827121159137 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35200 through 35325.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (35200 + i + 1) *
      refinedSplineSample (66557 - (35200 + i) + 1)) = 89395208581510134398034408571562 := by
  have hc : boundaryPieceBlock 66557 35200 126 274 243 = 89395208581510134398034408571562 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35325. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66557 - (34944 + i) + 1)) = 272448809106053249645861529730699 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35326 through 35327.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (35326 + i + 1) *
      refinedSplineSample (66557 - (35326 + i) + 1)) = 1414994819501655436756869096262 := by
  have hc : boundaryPieceBlock 66557 35326 2 274 242 = 1414994819501655436756869096262 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35327. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66557 - (34944 + i) + 1)) = 273863803925554905082618398826961 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35328 through 35453.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (35328 + i + 1) *
      refinedSplineSample (66557 - (35328 + i) + 1)) = 88883972152422577867394294794341 := by
  have hc : boundaryPieceBlock 66557 35328 126 275 242 = 88883972152422577867394294794341 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35453. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66557 - (34944 + i) + 1)) = 362747776077977482950012693621302 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35454 through 35455.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (35454 + i + 1) *
      refinedSplineSample (66557 - (35454 + i) + 1)) = 1406636364345472861204392275080 := by
  have hc : boundaryPieceBlock 66557 35454 2 275 241 = 1406636364345472861204392275080 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35455. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66557 - (34944 + i) + 1)) = 364154412442322955811217085896382 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35456 through 35581.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (35456 + i + 1) *
      refinedSplineSample (66557 - (35456 + i) + 1)) = 88342135398622381342180720747795 := by
  have hc : boundaryPieceBlock 66557 35456 126 276 241 = 88342135398622381342180720747795 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35581. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66557 - (34944 + i) + 1)) = 452496547840945337153397806644177 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35582 through 35583.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (35582 + i + 1) *
      refinedSplineSample (66557 - (35582 + i) + 1)) = 1397794423070796113737574580663 := by
  have hc : boundaryPieceBlock 66557 35582 2 276 240 = 1397794423070796113737574580663 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35583. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66557 - (34944 + i) + 1)) = 453894342264016133267135381224840 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35584 through 35709.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (35584 + i + 1) *
      refinedSplineSample (66557 - (35584 + i) + 1)) = 87769985329902616715157641485578 := by
  have hc : boundaryPieceBlock 66557 35584 126 277 240 = 87769985329902616715157641485578 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35709. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66557 - (34944 + i) + 1)) = 541664327593918749982293022710418 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35710 through 35711.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (35710 + i + 1) *
      refinedSplineSample (66557 - (35710 + i) + 1)) = 1388473715306723837432111663596 := by
  have hc : boundaryPieceBlock 66557 35710 2 277 239 = 1388473715306723837432111663596 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35711. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66557 - (34944 + i) + 1)) = 543052801309225473819725134374014 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35712 through 35837.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (35712 + i + 1) *
      refinedSplineSample (66557 - (35712 + i) + 1)) = 87167835964507939280018469827130 := by
  have hc : boundaryPieceBlock 66557 35712 126 278 239 = 87167835964507939280018469827130 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35837. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66557 - (34944 + i) + 1)) = 630220637273733413099743604201144 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35838 through 35839.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (35838 + i + 1) *
      refinedSplineSample (66557 - (35838 + i) + 1)) = 1378679518486778031730741226456 := by
  have hc : boundaryPieceBlock 66557 35838 2 278 238 = 1378679518486778031730741226456 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35839. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66557 - (34944 + i) + 1)) = 631599316792220191131474345427600 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35840 through 35965.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (35840 + i + 1) *
      refinedSplineSample (66557 - (35840 + i) + 1)) = 86536039172168494599319484416688 := by
  have hc : boundaryPieceBlock 66557 35840 126 279 238 = 86536039172168494599319484416688 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35965. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66557 - (34944 + i) + 1)) = 718135355964388685730793829844288 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35966 through 35967.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (35966 + i + 1) *
      refinedSplineSample (66557 - (35966 + i) + 1)) = 1368417745418653100401396968313 := by
  have hc : boundaryPieceBlock 66557 35966 2 279 237 = 1368417745418653100401396968313 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35967. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66557 - (34944 + i) + 1)) = 719503773709807338831195226812601 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 34944 through 35967.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_544 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66557 - (34944 + i) + 1)) = 719503773709807338831195226812601 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
