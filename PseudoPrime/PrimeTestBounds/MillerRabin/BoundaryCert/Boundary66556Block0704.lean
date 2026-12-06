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
/-- Verify the signed convolution on indices 45184 through 45308.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66556 - (45184 + i) + 1)) = 2226807860122614219981061575486 := by
  have hc : boundaryPieceBlock 66556 45184 125 352 165 = 2226807860122614219981061575486 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45309 through 45311.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (45309 + i + 1) *
      refinedSplineSample (66556 - (45309 + i) + 1)) = 46946412586603202630403246088 := by
  have hc : boundaryPieceBlock 66556 45309 3 352 164 = 46946412586603202630403246088 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45311. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66556 - (45184 + i) + 1)) = 2273754272709217422611464821574 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45312 through 45436.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (45312 + i + 1) *
      refinedSplineSample (66556 - (45312 + i) + 1)) = 1701484693745297304491808713956 := by
  have hc : boundaryPieceBlock 66556 45312 125 353 164 = 1701484693745297304491808713956 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45436. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66556 - (45184 + i) + 1)) = 3975238966454514727103273535530 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45437 through 45439.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (45437 + i + 1) *
      refinedSplineSample (66556 - (45437 + i) + 1)) = 34922800525841621944370587731 := by
  have hc : boundaryPieceBlock 66556 45437 3 353 163 = 34922800525841621944370587731 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45439. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66556 - (45184 + i) + 1)) = 4010161766980356349047644123261 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45440 through 45564.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (45440 + i + 1) *
      refinedSplineSample (66556 - (45440 + i) + 1)) = 1224529682497710905311733131533 := by
  have hc : boundaryPieceBlock 66556 45440 125 354 163 = 1224529682497710905311733131533 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45564. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66556 - (45184 + i) + 1)) = 5234691449478067254359377254794 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45565 through 45567.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (45565 + i + 1) *
      refinedSplineSample (66556 - (45565 + i) + 1)) = 24048453234691125761737213121 := by
  have hc : boundaryPieceBlock 66556 45565 3 354 162 = 24048453234691125761737213121 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45567. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66556 - (45184 + i) + 1)) = 5258739902712758380121114467915 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45568 through 45692.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (45568 + i + 1) *
      refinedSplineSample (66556 - (45568 + i) + 1)) = 794930504103297473096348868530 := by
  have hc : boundaryPieceBlock 66556 45568 125 355 162 = 794930504103297473096348868530 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45692. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66556 - (45184 + i) + 1)) = 6053670406816055853217463336445 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45693 through 45695.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (45693 + i + 1) *
      refinedSplineSample (66556 - (45693 + i) + 1)) = 14297402039539846071157796657 := by
  have hc : boundaryPieceBlock 66556 45693 3 355 161 = 14297402039539846071157796657 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45695. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66556 - (45184 + i) + 1)) = 6067967808855595699288621133102 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45696 through 45820.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (45696 + i + 1) *
      refinedSplineSample (66556 - (45696 + i) + 1)) = 411555108377398870973925742929 := by
  have hc : boundaryPieceBlock 66556 45696 125 356 161 = 411555108377398870973925742929 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45820. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66556 - (45184 + i) + 1)) = 6479522917232994570262546876031 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45821 through 45823.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (45821 + i + 1) *
      refinedSplineSample (66556 - (45821 + i) + 1)) = 5641225468660303270654693551 := by
  have hc : boundaryPieceBlock 66556 45821 3 356 160 = 5641225468660303270654693551 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45823. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66556 - (45184 + i) + 1)) = 6485164142701654873533201569582 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45824 through 45948.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (45824 + i + 1) *
      refinedSplineSample (66556 - (45824 + i) + 1)) = 73138230290272611098152659021 := by
  have hc : boundaryPieceBlock 66556 45824 125 357 160 = 73138230290272611098152659021 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45948. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66556 - (45184 + i) + 1)) = 6558302372991927484631354228603 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45949 through 45951.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (45949 + i + 1) *
      refinedSplineSample (66556 - (45949 + i) + 1)) = -1952730718465865960672406506 := by
  have hc : boundaryPieceBlock 66556 45949 3 357 159 = -1952730718465865960672406506 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45951. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66556 - (45184 + i) + 1)) = 6556349642273461618670681822097 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45952 through 46076.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (45952 + i + 1) *
      refinedSplineSample (66556 - (45952 + i) + 1)) = -221812991719632214857947722189 := by
  have hc : boundaryPieceBlock 66556 45952 125 358 159 = -221812991719632214857947722189 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 46076. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66556 - (45184 + i) + 1)) = 6334536650553829403812734099908 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46077 through 46079.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (46077 + i + 1) *
      refinedSplineSample (66556 - (46077 + i) + 1)) = -8523458215123930015111008863 := by
  have hc : boundaryPieceBlock 66556 46077 3 358 158 = -8523458215123930015111008863 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 46079. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66556 - (45184 + i) + 1)) = 6326013192338705473797623091045 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46080 through 46204.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (46080 + i + 1) *
      refinedSplineSample (66556 - (46080 + i) + 1)) = -475018227574537234585634339475 := by
  have hc : boundaryPieceBlock 66556 46080 125 359 158 = -475018227574537234585634339475 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 46204. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66556 - (45184 + i) + 1)) = 5850994964764168239211988751570 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46205 through 46207.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (46205 + i + 1) *
      refinedSplineSample (66556 - (46205 + i) + 1)) = -14114250852275680624746891510 := by
  have hc : boundaryPieceBlock 66556 46205 3 359 157 = -14114250852275680624746891510 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 46207. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66556 - (45184 + i) + 1)) = 5836880713911892558587241860060 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 45184 through 46207.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_704 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66556 - (45184 + i) + 1)) = 5836880713911892558587241860060 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
