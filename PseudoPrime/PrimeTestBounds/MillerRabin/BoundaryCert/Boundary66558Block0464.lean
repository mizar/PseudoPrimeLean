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
/-- Verify the signed convolution on indices 29824 through 29950.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66558 - (29824 + i) + 1)) = 82804667828499566218769716022448 := by
  have hc : boundaryPieceBlock 66558 29824 127 232 285 = 82804667828499566218769716022448 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29951 through 29951.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (29951 + i + 1) *
      refinedSplineSample (66558 - (29951 + i) + 1)) = 655214684802829642717718272557 := by
  have hc : boundaryPieceBlock 66558 29951 1 232 284 = 655214684802829642717718272557 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 29951. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66558 - (29824 + i) + 1)) = 83459882513302395861487434295005 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29952 through 30078.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (29952 + i + 1) *
      refinedSplineSample (66558 - (29952 + i) + 1)) = 83611011470067823069693601269567 := by
  have hc : boundaryPieceBlock 66558 29952 127 233 284 = 83611011470067823069693601269567 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30078. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66558 - (29824 + i) + 1)) = 167070893983370218931181035564572 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30079 through 30079.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (30079 + i + 1) *
      refinedSplineSample (66558 - (30079 + i) + 1)) = 661458524956271865341186647976 := by
  have hc : boundaryPieceBlock 66558 30079 1 233 283 = 661458524956271865341186647976 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30079. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66558 - (29824 + i) + 1)) = 167732352508326490796522222212548 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30080 through 30206.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (30080 + i + 1) *
      refinedSplineSample (66558 - (30080 + i) + 1)) = 84390415683120450609036369061596 := by
  have hc : boundaryPieceBlock 66558 30080 127 234 283 = 84390415683120450609036369061596 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30206. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66558 - (29824 + i) + 1)) = 252122768191446941405558591274144 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30207 through 30207.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (30207 + i + 1) *
      refinedSplineSample (66558 - (30207 + i) + 1)) = 667488018666785988180972306960 := by
  have hc : boundaryPieceBlock 66558 30207 1 234 282 = 667488018666785988180972306960 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30207. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66558 - (29824 + i) + 1)) = 252790256210113727393739563581104 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30208 through 30334.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (30208 + i + 1) *
      refinedSplineSample (66558 - (30208 + i) + 1)) = 85142312763262687951097966321693 := by
  have hc : boundaryPieceBlock 66558 30208 127 235 282 = 85142312763262687951097966321693 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30334. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66558 - (29824 + i) + 1)) = 337932568973376415344837529902797 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30335 through 30335.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (30335 + i + 1) *
      refinedSplineSample (66558 - (30335 + i) + 1)) = 673298712943362868886047085394 := by
  have hc : boundaryPieceBlock 66558 30335 1 235 281 = 673298712943362868886047085394 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30335. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66558 - (29824 + i) + 1)) = 338605867686319778213723576988191 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30336 through 30462.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (30336 + i + 1) *
      refinedSplineSample (66558 - (30336 + i) + 1)) = 85866164353053086315092139110156 := by
  have hc : boundaryPieceBlock 66558 30336 127 236 281 = 85866164353053086315092139110156 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30462. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66558 - (29824 + i) + 1)) = 424472032039372864528815716098347 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30463 through 30463.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (30463 + i + 1) *
      refinedSplineSample (66558 - (30463 + i) + 1)) = 678886601614041556623595117416 := by
  have hc : boundaryPieceBlock 66558 30463 1 236 280 = 678886601614041556623595117416 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30463. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66558 - (29824 + i) + 1)) = 425150918640986906085439311215763 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30464 through 30590.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (30464 + i + 1) *
      refinedSplineSample (66558 - (30464 + i) + 1)) = 86561477833059807062980245246543 := by
  have hc : boundaryPieceBlock 66558 30464 127 237 280 = 86561477833059807062980245246543 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30590. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66558 - (29824 + i) + 1)) = 511712396474046713148419556462306 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30591 through 30591.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (30591 + i + 1) *
      refinedSplineSample (66558 - (30591 + i) + 1)) = 684247893314485106947633844120 := by
  have hc : boundaryPieceBlock 66558 30591 1 237 279 = 684247893314485106947633844120 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30591. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66558 - (29824 + i) + 1)) = 512396644367361198255367190306426 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30592 through 30718.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (30592 + i + 1) *
      refinedSplineSample (66558 - (30592 + i) + 1)) = 87227769491724267085129314360785 := by
  have hc : boundaryPieceBlock 66558 30592 127 238 279 = 87227769491724267085129314360785 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30718. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66558 - (29824 + i) + 1)) = 599624413859085465340496504667211 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30719 through 30719.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (30719 + i + 1) *
      refinedSplineSample (66558 - (30719 + i) + 1)) = 689378779165984113799151022057 := by
  have hc : boundaryPieceBlock 66558 30719 1 238 278 = 689378779165984113799151022057 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30719. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66558 - (29824 + i) + 1)) = 600313792638251449454295655689268 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30720 through 30846.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (30720 + i + 1) *
      refinedSplineSample (66558 - (30720 + i) + 1)) = 87864580134947844180299260293386 := by
  have hc : boundaryPieceBlock 66558 30720 127 239 278 = 87864580134947844180299260293386 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30846. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66558 - (29824 + i) + 1)) = 688178372773199293634594915982654 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30847 through 30847.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (30847 + i + 1) *
      refinedSplineSample (66558 - (30847 + i) + 1)) = 694275875054067403837207784177 := by
  have hc : boundaryPieceBlock 66558 30847 1 239 277 = 694275875054067403837207784177 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30847. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66558 - (29824 + i) + 1)) = 688872648648253361038432123766831 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 29824 through 30847.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_464 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66558 - (29824 + i) + 1)) = 688872648648253361038432123766831 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
