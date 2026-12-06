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
/-- Verify the signed convolution on indices 44160 through 44284.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66556 - (44160 + i) + 1)) = 8220635885030819161928681275993 := by
  have hc : boundaryPieceBlock 66556 44160 125 344 173 = 8220635885030819161928681275993 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44285 through 44287.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (44285 + i + 1) *
      refinedSplineSample (66556 - (44285 + i) + 1)) = 186023558363301992821090607396 := by
  have hc : boundaryPieceBlock 66556 44285 3 344 172 = 186023558363301992821090607396 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44287. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66556 - (44160 + i) + 1)) = 8406659443394121154749771883389 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44288 through 44412.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (44288 + i + 1) *
      refinedSplineSample (66556 - (44288 + i) + 1)) = 7297347483827723315938326225572 := by
  have hc : boundaryPieceBlock 66556 44288 125 345 172 = 7297347483827723315938326225572 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44412. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66556 - (44160 + i) + 1)) = 15704006927221844470688098108961 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44413 through 44415.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (44413 + i + 1) *
      refinedSplineSample (66556 - (44413 + i) + 1)) = 164449808214844700060075230837 := by
  have hc : boundaryPieceBlock 66556 44413 3 345 171 = 164449808214844700060075230837 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44415. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66556 - (44160 + i) + 1)) = 15868456735436689170748173339798 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44416 through 44540.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (44416 + i + 1) *
      refinedSplineSample (66556 - (44416 + i) + 1)) = 6423084803912803120855429148921 := by
  have hc : boundaryPieceBlock 66556 44416 125 346 171 = 6423084803912803120855429148921 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44540. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66556 - (44160 + i) + 1)) = 22291541539349492291603602488719 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44541 through 44543.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (44541 + i + 1) *
      refinedSplineSample (66556 - (44541 + i) + 1)) = 144061613338696164762803385542 := by
  have hc : boundaryPieceBlock 66556 44541 3 346 170 = 144061613338696164762803385542 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44543. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66556 - (44160 + i) + 1)) = 22435603152688188456366405874261 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44544 through 44668.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (44544 + i + 1) *
      refinedSplineSample (66556 - (44544 + i) + 1)) = 5598506251564499564656862464253 := by
  have hc : boundaryPieceBlock 66556 44544 125 347 170 = 5598506251564499564656862464253 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44668. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66556 - (44160 + i) + 1)) = 28034109404252688021023268338514 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44669 through 44671.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (44669 + i + 1) *
      refinedSplineSample (66556 - (44669 + i) + 1)) = 124871526046123282763836302305 := by
  have hc : boundaryPieceBlock 66556 44669 3 347 169 = 124871526046123282763836302305 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44671. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66556 - (44160 + i) + 1)) = 28158980930298811303787104640819 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44672 through 44796.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (44672 + i + 1) *
      refinedSplineSample (66556 - (44672 + i) + 1)) = 4823974037621808131807573530674 := by
  have hc : boundaryPieceBlock 66556 44672 125 348 169 = 4823974037621808131807573530674 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44796. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66556 - (44160 + i) + 1)) = 32982954967920619435594678171493 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44797 through 44799.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (44797 + i + 1) *
      refinedSplineSample (66556 - (44797 + i) + 1)) = 106884618411601953309436058515 := by
  have hc : boundaryPieceBlock 66556 44797 3 348 168 = 106884618411601953309436058515 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44799. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66556 - (44160 + i) + 1)) = 33089839586332221388904114230008 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44800 through 44924.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (44800 + i + 1) *
      refinedSplineSample (66556 - (44800 + i) + 1)) = 4099615397685801216169867306231 := by
  have hc : boundaryPieceBlock 66556 44800 125 349 168 = 4099615397685801216169867306231 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44924. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66556 - (44160 + i) + 1)) = 37189454984018022605073981536239 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44925 through 44927.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (44925 + i + 1) *
      refinedSplineSample (66556 - (44925 + i) + 1)) = 90102339144819550780830672799 := by
  have hc : boundaryPieceBlock 66556 44925 3 349 167 = 90102339144819550780830672799 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44927. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66556 - (44160 + i) + 1)) = 37279557323162842155854812209038 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44928 through 45052.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (44928 + i + 1) *
      refinedSplineSample (66556 - (44928 + i) + 1)) = 3425439595893193645457069664882 := by
  have hc : boundaryPieceBlock 66556 44928 125 350 167 = 3425439595893193645457069664882 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 45052. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66556 - (44160 + i) + 1)) = 40704996919056035801311881873920 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45053 through 45055.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (45053 + i + 1) *
      refinedSplineSample (66556 - (45053 + i) + 1)) = 74523506503176235789737958917 := by
  have hc : boundaryPieceBlock 66556 45053 3 350 166 = 74523506503176235789737958917 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 45055. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66556 - (44160 + i) + 1)) = 40779520425559212037101619832837 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45056 through 45180.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (45056 + i + 1) *
      refinedSplineSample (66556 - (45056 + i) + 1)) = 2801285583192544128177411798765 := by
  have hc : boundaryPieceBlock 66556 45056 125 351 166 = 2801285583192544128177411798765 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 45180. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66556 - (44160 + i) + 1)) = 43580806008751756165279031631602 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45181 through 45183.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (45181 + i + 1) *
      refinedSplineSample (66556 - (45181 + i) + 1)) = 60141532928882032975144650999 := by
  have hc : boundaryPieceBlock 66556 45181 3 351 165 = 60141532928882032975144650999 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 45183. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66556 - (44160 + i) + 1)) = 43640947541680638198254176282601 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 44160 through 45183.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_688 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66556 - (44160 + i) + 1)) = 43640947541680638198254176282601 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
