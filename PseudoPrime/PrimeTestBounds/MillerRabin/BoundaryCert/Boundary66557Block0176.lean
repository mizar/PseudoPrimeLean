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
/-- Verify the signed convolution on indices 11392 through 11517.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66557 - (11392 + i) + 1)) = 1878499135332392077640341220 := by
  have hc : boundaryPieceBlock 66557 11392 126 88 429 = 1878499135332392077640341220 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11518 through 11519.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (11518 + i + 1) *
      refinedSplineSample (66557 - (11518 + i) + 1)) = 36796338543523177115763570 := by
  have hc : boundaryPieceBlock 66557 11518 2 88 428 = 36796338543523177115763570 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 11519. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66557 - (11392 + i) + 1)) = 1915295473875915254756104790 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11520 through 11645.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (11520 + i + 1) *
      refinedSplineSample (66557 - (11520 + i) + 1)) = 2859011967408355120788873354 := by
  have hc : boundaryPieceBlock 66557 11520 126 89 428 = 2859011967408355120788873354 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 11645. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66557 - (11392 + i) + 1)) = 4774307441284270375544978144 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11646 through 11647.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (11646 + i + 1) *
      refinedSplineSample (66557 - (11646 + i) + 1)) = 54700115033715774955519959 := by
  have hc : boundaryPieceBlock 66557 11646 2 89 427 = 54700115033715774955519959 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 11647. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66557 - (11392 + i) + 1)) = 4829007556317986150500498103 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11648 through 11773.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (11648 + i + 1) *
      refinedSplineSample (66557 - (11648 + i) + 1)) = 4115124462276538233208420482 := by
  have hc : boundaryPieceBlock 66557 11648 126 90 427 = 4115124462276538233208420482 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 11773. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66557 - (11392 + i) + 1)) = 8944132018594524383708918585 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11774 through 11775.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (11774 + i + 1) *
      refinedSplineSample (66557 - (11774 + i) + 1)) = 76515750004409601580498702 := by
  have hc : boundaryPieceBlock 66557 11774 2 90 426 = 76515750004409601580498702 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 11775. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66557 - (11392 + i) + 1)) = 9020647768598933985289417287 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11776 through 11901.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (11776 + i + 1) *
      refinedSplineSample (66557 - (11776 + i) + 1)) = 5587174182110810116704303093 := by
  have hc : boundaryPieceBlock 66557 11776 126 91 426 = 5587174182110810116704303093 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 11901. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66557 - (11392 + i) + 1)) = 14607821950709744101993720380 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11902 through 11903.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (11902 + i + 1) *
      refinedSplineSample (66557 - (11902 + i) + 1)) = 101226373334753621023759250 := by
  have hc : boundaryPieceBlock 66557 11902 2 91 425 = 101226373334753621023759250 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 11903. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66557 - (11392 + i) + 1)) = 14709048324044497723017479630 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11904 through 12029.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (11904 + i + 1) *
      refinedSplineSample (66557 - (11904 + i) + 1)) = 7198760451097615269915744394 := by
  have hc : boundaryPieceBlock 66557 11904 126 92 425 = 7198760451097615269915744394 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 12029. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66557 - (11392 + i) + 1)) = 21907808775142112992933224024 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12030 through 12031.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (12030 + i + 1) *
      refinedSplineSample (66557 - (12030 + i) + 1)) = 127412011969771136887996899 := by
  have hc : boundaryPieceBlock 66557 12030 2 92 424 = 127412011969771136887996899 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 12031. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66557 - (11392 + i) + 1)) = 22035220787111884129821220923 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12032 through 12157.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (12032 + i + 1) *
      refinedSplineSample (66557 - (12032 + i) + 1)) = 8850469693855676810062499134 := by
  have hc : boundaryPieceBlock 66557 12032 126 93 424 = 8850469693855676810062499134 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 12157. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66557 - (11392 + i) + 1)) = 30885690480967560939883720057 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12158 through 12159.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (12158 + i + 1) *
      refinedSplineSample (66557 - (12158 + i) + 1)) = 153358805265896812689512720 := by
  have hc : boundaryPieceBlock 66557 12158 2 93 423 = 153358805265896812689512720 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 12159. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66557 - (11392 + i) + 1)) = 31039049286233457752573232777 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12160 through 12285.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (12160 + i + 1) *
      refinedSplineSample (66557 - (12160 + i) + 1)) = 10429239431884033233461841826 := by
  have hc : boundaryPieceBlock 66557 12160 126 94 423 = 10429239431884033233461841826 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 12285. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66557 - (11392 + i) + 1)) = 41468288718117490986035074603 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12286 through 12287.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (12286 + i + 1) *
      refinedSplineSample (66557 - (12286 + i) + 1)) = 177204651698138340304556968 := by
  have hc : boundaryPieceBlock 66557 12286 2 94 422 = 177204651698138340304556968 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 12287. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66557 - (11392 + i) + 1)) = 41645493369815629326339631571 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12288 through 12413.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (12288 + i + 1) *
      refinedSplineSample (66557 - (12288 + i) + 1)) = 11812891462105952088227287763 := by
  have hc : boundaryPieceBlock 66557 12288 126 95 422 = 11812891462105952088227287763 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 12413. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66557 - (11392 + i) + 1)) = 53458384831921581414566919334 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12414 through 12415.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (12414 + i + 1) *
      refinedSplineSample (66557 - (12414 + i) + 1)) = 196946070578860758417500900 := by
  have hc : boundaryPieceBlock 66557 12414 2 95 421 = 196946070578860758417500900 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 12415. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66557 - (11392 + i) + 1)) = 53655330902500442172984420234 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 11392 through 12415.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_176 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66557 - (11392 + i) + 1)) = 53655330902500442172984420234 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
