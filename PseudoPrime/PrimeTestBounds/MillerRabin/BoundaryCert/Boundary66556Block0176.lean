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
/-- Verify the signed convolution on indices 11392 through 11516.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66556 - (11392 + i) + 1)) = 1860282541549328309874056021 := by
  have hc : boundaryPieceBlock 66556 11392 125 88 429 = 1860282541549328309874056021 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11517 through 11519.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (11517 + i + 1) *
      refinedSplineSample (66556 - (11517 + i) + 1)) = 55106444632144378574756339 := by
  have hc : boundaryPieceBlock 66556 11517 3 88 428 = 55106444632144378574756339 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 11519. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66556 - (11392 + i) + 1)) = 1915388986181472688448812360 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11520 through 11644.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (11520 + i + 1) *
      refinedSplineSample (66556 - (11520 + i) + 1)) = 2831917232271544015332695465 := by
  have hc : boundaryPieceBlock 66556 11520 125 89 428 = 2831917232271544015332695465 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 11644. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66556 - (11392 + i) + 1)) = 4747306218453016703781507825 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11645 through 11647.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (11645 + i + 1) *
      refinedSplineSample (66556 - (11645 + i) + 1)) = 81937101433098033674433129 := by
  have hc : boundaryPieceBlock 66556 11645 3 89 427 = 81937101433098033674433129 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 11647. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66556 - (11392 + i) + 1)) = 4829243319886114737455940954 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11648 through 11772.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (11648 + i + 1) *
      refinedSplineSample (66556 - (11648 + i) + 1)) = 4077202841599181748096109907 := by
  have hc : boundaryPieceBlock 66556 11648 125 90 427 = 4077202841599181748096109907 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 11772. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66556 - (11392 + i) + 1)) = 8906446161485296485552050861 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11773 through 11775.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (11773 + i + 1) *
      refinedSplineSample (66556 - (11773 + i) + 1)) = 114641997761469313225289482 := by
  have hc : boundaryPieceBlock 66556 11773 3 90 426 = 114641997761469313225289482 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 11775. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66556 - (11392 + i) + 1)) = 9021088159246765798777340343 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11776 through 11900.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (11776 + i + 1) *
      refinedSplineSample (66556 - (11776 + i) + 1)) = 5536981736173607421802654323 := by
  have hc : boundaryPieceBlock 66556 11776 125 91 426 = 5536981736173607421802654323 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 11900. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66556 - (11392 + i) + 1)) = 14558069895420373220579994666 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11901 through 11903.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (11901 + i + 1) *
      refinedSplineSample (66556 - (11901 + i) + 1)) = 151696492653246851985864104 := by
  have hc : boundaryPieceBlock 66556 11901 3 91 425 = 151696492653246851985864104 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 11903. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66556 - (11392 + i) + 1)) = 14709766388073620072565858770 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11904 through 12028.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (11904 + i + 1) *
      refinedSplineSample (66556 - (11904 + i) + 1)) = 7135557148458082983976588571 := by
  have hc : boundaryPieceBlock 66556 11904 125 92 425 = 7135557148458082983976588571 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 12028. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66556 - (11392 + i) + 1)) = 21845323536531703056542447341 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12029 through 12031.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (12029 + i + 1) *
      refinedSplineSample (66556 - (12029 + i) + 1)) = 190972903390352043817658654 := by
  have hc : boundaryPieceBlock 66556 12029 3 92 424 = 190972903390352043817658654 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 12031. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66556 - (11392 + i) + 1)) = 22036296439922055100360105995 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12032 through 12156.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (12032 + i + 1) *
      refinedSplineSample (66556 - (12032 + i) + 1)) = 8774366291308721690302446089 := by
  have hc : boundaryPieceBlock 66556 12032 125 93 424 = 8774366291308721690302446089 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 12156. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66556 - (11392 + i) + 1)) = 30810662731230776790662552084 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12157 through 12159.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (12157 + i + 1) *
      refinedSplineSample (66556 - (12157 + i) + 1)) = 229901645377041459651804630 := by
  have hc : boundaryPieceBlock 66556 12157 3 93 423 = 229901645377041459651804630 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 12159. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66556 - (11392 + i) + 1)) = 31040564376607818250314356714 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12160 through 12284.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (12160 + i + 1) *
      refinedSplineSample (66556 - (12160 + i) + 1)) = 10341271559133711952034446374 := by
  have hc : boundaryPieceBlock 66556 12160 125 94 423 = 10341271559133711952034446374 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 12284. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66556 - (11392 + i) + 1)) = 41381835935741530202348803088 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12285 through 12287.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (12285 + i + 1) *
      refinedSplineSample (66556 - (12285 + i) + 1)) = 265690138872275988710626859 := by
  have hc : boundaryPieceBlock 66556 12285 3 94 422 = 265690138872275988710626859 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 12287. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66556 - (11392 + i) + 1)) = 41647526074613806191059429947 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12288 through 12412.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (12288 + i + 1) *
      refinedSplineSample (66556 - (12288 + i) + 1)) = 11715090053277293906518776443 := by
  have hc : boundaryPieceBlock 66556 12288 125 95 422 = 11715090053277293906518776443 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 12412. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66556 - (11392 + i) + 1)) = 53362616127891100097578206390 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12413 through 12415.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (12413 + i + 1) *
      refinedSplineSample (66556 - (12413 + i) + 1)) = 295333545096028171736465349 := by
  have hc : boundaryPieceBlock 66556 12413 3 95 421 = 295333545096028171736465349 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 12415. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66556 - (11392 + i) + 1)) = 53657949672987128269314671739 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 11392 through 12415.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_176 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66556 - (11392 + i) + 1)) = 53657949672987128269314671739 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
