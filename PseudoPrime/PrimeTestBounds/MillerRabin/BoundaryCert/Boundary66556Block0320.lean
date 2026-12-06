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
/-- Verify the signed convolution on indices 20608 through 20732.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66556 - (20608 + i) + 1)) = 73138230290272611098152659021 := by
  have hc : boundaryPieceBlock 66556 20608 125 160 357 = 73138230290272611098152659021 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20733 through 20735.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (20733 + i + 1) *
      refinedSplineSample (66556 - (20733 + i) + 1)) = 5641225468660303270654693551 := by
  have hc : boundaryPieceBlock 66556 20733 3 160 356 = 5641225468660303270654693551 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 20735. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66556 - (20608 + i) + 1)) = 78779455758932914368807352572 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20736 through 20860.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (20736 + i + 1) *
      refinedSplineSample (66556 - (20736 + i) + 1)) = 411555108377398870973925742929 := by
  have hc : boundaryPieceBlock 66556 20736 125 161 356 = 411555108377398870973925742929 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 20860. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66556 - (20608 + i) + 1)) = 490334564136331785342733095501 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20861 through 20863.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (20861 + i + 1) *
      refinedSplineSample (66556 - (20861 + i) + 1)) = 14297402039539846071157796657 := by
  have hc : boundaryPieceBlock 66556 20861 3 161 355 = 14297402039539846071157796657 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 20863. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66556 - (20608 + i) + 1)) = 504631966175871631413890892158 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20864 through 20988.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (20864 + i + 1) *
      refinedSplineSample (66556 - (20864 + i) + 1)) = 794930504103297473096348868530 := by
  have hc : boundaryPieceBlock 66556 20864 125 162 355 = 794930504103297473096348868530 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 20988. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66556 - (20608 + i) + 1)) = 1299562470279169104510239760688 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20989 through 20991.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (20989 + i + 1) *
      refinedSplineSample (66556 - (20989 + i) + 1)) = 24048453234691125761737213121 := by
  have hc : boundaryPieceBlock 66556 20989 3 162 354 = 24048453234691125761737213121 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 20991. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66556 - (20608 + i) + 1)) = 1323610923513860230271976973809 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20992 through 21116.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (20992 + i + 1) *
      refinedSplineSample (66556 - (20992 + i) + 1)) = 1224529682497710905311733131533 := by
  have hc : boundaryPieceBlock 66556 20992 125 163 354 = 1224529682497710905311733131533 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21116. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66556 - (20608 + i) + 1)) = 2548140606011571135583710105342 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21117 through 21119.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (21117 + i + 1) *
      refinedSplineSample (66556 - (21117 + i) + 1)) = 34922800525841621944370587731 := by
  have hc : boundaryPieceBlock 66556 21117 3 163 353 = 34922800525841621944370587731 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21119. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66556 - (20608 + i) + 1)) = 2583063406537412757528080693073 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21120 through 21244.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (21120 + i + 1) *
      refinedSplineSample (66556 - (21120 + i) + 1)) = 1701484693745297304491808713956 := by
  have hc : boundaryPieceBlock 66556 21120 125 164 353 = 1701484693745297304491808713956 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21244. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66556 - (20608 + i) + 1)) = 4284548100282710062019889407029 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21245 through 21247.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (21245 + i + 1) *
      refinedSplineSample (66556 - (21245 + i) + 1)) = 46946412586603202630403246088 := by
  have hc : boundaryPieceBlock 66556 21245 3 164 352 = 46946412586603202630403246088 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21247. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66556 - (20608 + i) + 1)) = 4331494512869313264650292653117 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21248 through 21372.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (21248 + i + 1) *
      refinedSplineSample (66556 - (21248 + i) + 1)) = 2226807860122614219981061575486 := by
  have hc : boundaryPieceBlock 66556 21248 125 165 352 = 2226807860122614219981061575486 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21372. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66556 - (20608 + i) + 1)) = 6558302372991927484631354228603 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21373 through 21375.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (21373 + i + 1) *
      refinedSplineSample (66556 - (21373 + i) + 1)) = 60141532928882032975144650999 := by
  have hc : boundaryPieceBlock 66556 21373 3 165 351 = 60141532928882032975144650999 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21375. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66556 - (20608 + i) + 1)) = 6618443905920809517606498879602 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21376 through 21500.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (21376 + i + 1) *
      refinedSplineSample (66556 - (21376 + i) + 1)) = 2801285583192544128177411798765 := by
  have hc : boundaryPieceBlock 66556 21376 125 166 351 = 2801285583192544128177411798765 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21500. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66556 - (20608 + i) + 1)) = 9419729489113353645783910678367 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21501 through 21503.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (21501 + i + 1) *
      refinedSplineSample (66556 - (21501 + i) + 1)) = 74523506503176235789737958917 := by
  have hc : boundaryPieceBlock 66556 21501 3 166 350 = 74523506503176235789737958917 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21503. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66556 - (20608 + i) + 1)) = 9494252995616529881573648637284 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21504 through 21628.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (21504 + i + 1) *
      refinedSplineSample (66556 - (21504 + i) + 1)) = 3425439595893193645457069664882 := by
  have hc : boundaryPieceBlock 66556 21504 125 167 350 = 3425439595893193645457069664882 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21628. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66556 - (20608 + i) + 1)) = 12919692591509723527030718302166 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21629 through 21631.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (21629 + i + 1) *
      refinedSplineSample (66556 - (21629 + i) + 1)) = 90102339144819550780830672799 := by
  have hc : boundaryPieceBlock 66556 21629 3 167 349 = 90102339144819550780830672799 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21631. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66556 - (20608 + i) + 1)) = 13009794930654543077811548974965 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 20608 through 21631.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_320 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66556 - (20608 + i) + 1)) = 13009794930654543077811548974965 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
