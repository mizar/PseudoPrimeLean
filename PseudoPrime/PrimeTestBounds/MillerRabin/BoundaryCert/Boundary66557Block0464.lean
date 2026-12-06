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
/-- Verify the signed convolution on indices 29824 through 29949.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66557 - (29824 + i) + 1)) = 82147770801322132232946544295225 := by
  have hc : boundaryPieceBlock 66557 29824 126 232 285 = 82147770801322132232946544295225 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29950 through 29951.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (29950 + i + 1) *
      refinedSplineSample (66557 - (29950 + i) + 1)) = 1310351430908077064583090418851 := by
  have hc : boundaryPieceBlock 66557 29950 2 232 284 = 1310351430908077064583090418851 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 29951. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66557 - (29824 + i) + 1)) = 83458122232230209297529634714076 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29952 through 30077.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (29952 + i + 1) *
      refinedSplineSample (66557 - (29952 + i) + 1)) = 82947763124829586783892957945942 := by
  have hc : boundaryPieceBlock 66557 29952 126 233 284 = 82947763124829586783892957945942 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30077. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66557 - (29824 + i) + 1)) = 166405885357059796081422592660018 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30078 through 30079.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (30078 + i + 1) *
      refinedSplineSample (66557 - (30078 + i) + 1)) = 1322839074763453087821786059598 := by
  have hc : boundaryPieceBlock 66557 30078 2 233 283 = 1322839074763453087821786059598 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30079. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66557 - (29824 + i) + 1)) = 167728724431823249169244378719616 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30080 through 30205.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (30080 + i + 1) *
      refinedSplineSample (66557 - (30080 + i) + 1)) = 83721028583388688421915523709066 := by
  have hc : boundaryPieceBlock 66557 30080 126 234 283 = 83721028583388688421915523709066 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30205. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66557 - (29824 + i) + 1)) = 251449753015211937591159902428682 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30206 through 30207.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (30206 + i + 1) *
      refinedSplineSample (66557 - (30206 + i) + 1)) = 1334898032223977214432307315452 := by
  have hc : boundaryPieceBlock 66557 30206 2 234 282 = 1334898032223977214432307315452 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30207. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66557 - (29824 + i) + 1)) = 252784651047435914805592209744134 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30208 through 30333.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (30208 + i + 1) *
      refinedSplineSample (66557 - (30208 + i) + 1)) = 84467003919933524672494006087642 := by
  have hc : boundaryPieceBlock 66557 30208 126 235 282 = 84467003919933524672494006087642 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30333. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66557 - (29824 + i) + 1)) = 337251654967369439478086215831776 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30334 through 30335.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (30334 + i + 1) *
      refinedSplineSample (66557 - (30334 + i) + 1)) = 1346519398980580538518497498601 := by
  have hc : boundaryPieceBlock 66557 30334 2 235 281 = 1346519398980580538518497498601 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30335. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66557 - (29824 + i) + 1)) = 338598174366350020016604713330377 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30336 through 30461.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (30336 + i + 1) *
      refinedSplineSample (66557 - (30336 + i) + 1)) = 85185155124698300901697084464236 := by
  have hc : boundaryPieceBlock 66557 30336 126 236 281 = 85185155124698300901697084464236 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30461. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66557 - (29824 + i) + 1)) = 423783329491048320918301797794613 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30462 through 30463.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (30462 + i + 1) *
      refinedSplineSample (66557 - (30462 + i) + 1)) = 1357695164758058635859258438908 := by
  have hc : boundaryPieceBlock 66557 30462 2 236 280 = 1357695164758058635859258438908 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30463. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66557 - (29824 + i) + 1)) = 425141024655806379554161056233521 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30464 through 30589.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (30464 + i + 1) *
      refinedSplineSample (66557 - (30464 + i) + 1)) = 85874993595544624346937546281535 := by
  have hc : boundaryPieceBlock 66557 30464 126 237 280 = 85874993595544624346937546281535 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30589. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66557 - (29824 + i) + 1)) = 511016018251351003901098602515056 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30590 through 30591.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (30590 + i + 1) *
      refinedSplineSample (66557 - (30590 + i) + 1)) = 1368417745418653100401396968313 := by
  have hc : boundaryPieceBlock 66557 30590 2 237 279 = 1368417745418653100401396968313 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30591. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66557 - (29824 + i) + 1)) = 512384435996769657001499999483369 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30592 through 30717.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (30592 + i + 1) *
      refinedSplineSample (66557 - (30592 + i) + 1)) = 86536039172168494599319484416688 := by
  have hc : boundaryPieceBlock 66557 30592 126 238 279 = 86536039172168494599319484416688 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30717. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66557 - (29824 + i) + 1)) = 598920475168938151600819483900057 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30718 through 30719.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (30718 + i + 1) *
      refinedSplineSample (66557 - (30718 + i) + 1)) = 1378679518486778031730741226456 := by
  have hc : boundaryPieceBlock 66557 30718 2 238 278 = 1378679518486778031730741226456 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30719. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66557 - (29824 + i) + 1)) = 600299154687424929632550225126513 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30720 through 30845.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (30720 + i + 1) *
      refinedSplineSample (66557 - (30720 + i) + 1)) = 87167835964507939280018469827130 := by
  have hc : boundaryPieceBlock 66557 30720 126 239 278 = 87167835964507939280018469827130 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30845. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66557 - (29824 + i) + 1)) = 687466990651932868912568694953643 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30846 through 30847.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (30846 + i + 1) *
      refinedSplineSample (66557 - (30846 + i) + 1)) = 1388473715306723837432111663596 := by
  have hc : boundaryPieceBlock 66557 30846 2 239 277 = 1388473715306723837432111663596 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30847. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66557 - (29824 + i) + 1)) = 688855464367239592750000806617239 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 29824 through 30847.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_464 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66557 - (29824 + i) + 1)) = 688855464367239592750000806617239 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
