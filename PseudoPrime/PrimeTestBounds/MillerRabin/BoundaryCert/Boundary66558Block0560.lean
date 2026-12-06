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
/-- Verify the signed convolution on indices 35968 through 36094.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66558 - (35968 + i) + 1)) = 86561477833059807062980245246543 := by
  have hc : boundaryPieceBlock 66558 35968 127 280 237 = 86561477833059807062980245246543 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36095 through 36095.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (36095 + i + 1) *
      refinedSplineSample (66558 - (36095 + i) + 1)) = 678886601614041556623595117416 := by
  have hc : boundaryPieceBlock 66558 36095 1 280 236 = 678886601614041556623595117416 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36095. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66558 - (35968 + i) + 1)) = 87240364434673848619603840363959 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36096 through 36222.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (36096 + i + 1) *
      refinedSplineSample (66558 - (36096 + i) + 1)) = 85866164353053086315092139110156 := by
  have hc : boundaryPieceBlock 66558 36096 127 281 236 = 85866164353053086315092139110156 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36222. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66558 - (35968 + i) + 1)) = 173106528787726934934695979474115 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36223 through 36223.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (36223 + i + 1) *
      refinedSplineSample (66558 - (36223 + i) + 1)) = 673298712943362868886047085394 := by
  have hc : boundaryPieceBlock 66558 36223 1 281 235 = 673298712943362868886047085394 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36223. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66558 - (35968 + i) + 1)) = 173779827500670297803582026559509 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36224 through 36350.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (36224 + i + 1) *
      refinedSplineSample (66558 - (36224 + i) + 1)) = 85142312763262687951097966321693 := by
  have hc : boundaryPieceBlock 66558 36224 127 282 235 = 85142312763262687951097966321693 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36350. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66558 - (35968 + i) + 1)) = 258922140263932985754679992881202 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36351 through 36351.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (36351 + i + 1) *
      refinedSplineSample (66558 - (36351 + i) + 1)) = 667488018666785988180972306960 := by
  have hc : boundaryPieceBlock 66558 36351 1 282 234 = 667488018666785988180972306960 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36351. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66558 - (35968 + i) + 1)) = 259589628282599771742860965188162 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36352 through 36478.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (36352 + i + 1) *
      refinedSplineSample (66558 - (36352 + i) + 1)) = 84390415683120450609036369061596 := by
  have hc : boundaryPieceBlock 66558 36352 127 283 234 = 84390415683120450609036369061596 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36478. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66558 - (35968 + i) + 1)) = 343980043965720222351897334249758 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36479 through 36479.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (36479 + i + 1) *
      refinedSplineSample (66558 - (36479 + i) + 1)) = 661458524956271865341186647976 := by
  have hc : boundaryPieceBlock 66558 36479 1 283 233 = 661458524956271865341186647976 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36479. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66558 - (35968 + i) + 1)) = 344641502490676494217238520897734 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36480 through 36606.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (36480 + i + 1) *
      refinedSplineSample (66558 - (36480 + i) + 1)) = 83611011470067823069693601269567 := by
  have hc : boundaryPieceBlock 66558 36480 127 284 233 = 83611011470067823069693601269567 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36606. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66558 - (35968 + i) + 1)) = 428252513960744317286932122167301 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36607 through 36607.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (36607 + i + 1) *
      refinedSplineSample (66558 - (36607 + i) + 1)) = 655214684802829642717718272557 := by
  have hc : boundaryPieceBlock 66558 36607 1 284 232 = 655214684802829642717718272557 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36607. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66558 - (35968 + i) + 1)) = 428907728645547146929649840439858 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36608 through 36734.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (36608 + i + 1) *
      refinedSplineSample (66558 - (36608 + i) + 1)) = 82804667828499566218769716022448 := by
  have hc : boundaryPieceBlock 66558 36608 127 285 232 = 82804667828499566218769716022448 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36734. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66558 - (35968 + i) + 1)) = 511712396474046713148419556462306 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36735 through 36735.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (36735 + i + 1) *
      refinedSplineSample (66558 - (36735 + i) + 1)) = 648760951245013723981473846428 := by
  have hc : boundaryPieceBlock 66558 36735 1 285 231 = 648760951245013723981473846428 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36735. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66558 - (35968 + i) + 1)) = 512361157425291726872401030308734 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36736 through 36862.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (36736 + i + 1) *
      refinedSplineSample (66558 - (36736 + i) + 1)) = 81971952973915011442280243148362 := by
  have hc : boundaryPieceBlock 66558 36736 127 286 231 = 81971952973915011442280243148362 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36862. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66558 - (35968 + i) + 1)) = 594333110399206738314681273457096 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36863 through 36863.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (36863 + i + 1) *
      refinedSplineSample (66558 - (36863 + i) + 1)) = 642101815878104637045572093010 := by
  have hc : boundaryPieceBlock 66558 36863 1 286 230 = 642101815878104637045572093010 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36863. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66558 - (35968 + i) + 1)) = 594975212215084842951726845550106 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36864 through 36990.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (36864 + i + 1) *
      refinedSplineSample (66558 - (36864 + i) + 1)) = 81113434442416301913294274261651 := by
  have hc : boundaryPieceBlock 66558 36864 127 287 230 = 81113434442416301913294274261651 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36990. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66558 - (35968 + i) + 1)) = 676088646657501144865021119811757 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36991 through 36991.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (36991 + i + 1) *
      refinedSplineSample (66558 - (36991 + i) + 1)) = 635241728410658979687150013457 := by
  have hc : boundaryPieceBlock 66558 36991 1 287 229 = 635241728410658979687150013457 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36991. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66558 - (35968 + i) + 1)) = 676723888385911803844708269825214 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 35968 through 36991.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_560 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66558 - (35968 + i) + 1)) = 676723888385911803844708269825214 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
