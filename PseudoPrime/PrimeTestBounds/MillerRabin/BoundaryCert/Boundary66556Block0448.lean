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
/-- Verify the signed convolution on indices 28800 through 28924.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66556 - (28800 + i) + 1)) = 74253486536097575473420272411725 := by
  have hc : boundaryPieceBlock 66556 28800 125 224 293 = 74253486536097575473420272411725 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28925 through 28927.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (28925 + i + 1) *
      refinedSplineSample (66556 - (28925 + i) + 1)) = 1794004307830534033230999174178 := by
  have hc : boundaryPieceBlock 66556 28925 3 224 292 = 1794004307830534033230999174178 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 28927. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66556 - (28800 + i) + 1)) = 76047490843928109506651271585903 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28928 through 29052.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (28928 + i + 1) *
      refinedSplineSample (66556 - (28928 + i) + 1)) = 75239610602332631132933179415094 := by
  have hc : boundaryPieceBlock 66556 28928 125 225 292 = 75239610602332631132933179415094 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29052. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66556 - (28800 + i) + 1)) = 151287101446260740639584451000997 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29053 through 29055.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (29053 + i + 1) *
      refinedSplineSample (66556 - (29053 + i) + 1)) = 1817405804764975105058700342141 := by
  have hc : boundaryPieceBlock 66556 29053 3 225 291 = 1817405804764975105058700342141 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29055. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66556 - (28800 + i) + 1)) = 153104507251025715744643151343138 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29056 through 29180.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (29056 + i + 1) *
      refinedSplineSample (66556 - (29056 + i) + 1)) = 76203461510057519223820015556874 := by
  have hc : boundaryPieceBlock 66556 29056 125 226 291 = 76203461510057519223820015556874 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29180. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66556 - (28800 + i) + 1)) = 229307968761083234968463166900012 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29181 through 29183.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (29181 + i + 1) *
      refinedSplineSample (66556 - (29181 + i) + 1)) = 1840267224495393104794739184567 := by
  have hc : boundaryPieceBlock 66556 29181 3 226 290 = 1840267224495393104794739184567 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29183. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66556 - (28800 + i) + 1)) = 231148235985578628073257906084579 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29184 through 29308.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (29184 + i + 1) *
      refinedSplineSample (66556 - (29184 + i) + 1)) = 77144568394309524978877161158536 := by
  have hc : boundaryPieceBlock 66556 29184 125 227 290 = 77144568394309524978877161158536 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29308. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66556 - (28800 + i) + 1)) = 308292804379888153052135067243115 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29309 through 29311.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (29309 + i + 1) *
      refinedSplineSample (66556 - (29309 + i) + 1)) = 1862576886772049975964852763927 := by
  have hc : boundaryPieceBlock 66556 29309 3 227 289 = 1862576886772049975964852763927 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29311. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66556 - (28800 + i) + 1)) = 310155381266660203028099920007042 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29312 through 29436.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (29312 + i + 1) *
      refinedSplineSample (66556 - (29312 + i) + 1)) = 78062429248718548192061161562532 := by
  have hc : boundaryPieceBlock 66556 29312 125 228 289 = 78062429248718548192061161562532 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29436. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66556 - (28800 + i) + 1)) = 388217810515378751220161081569574 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29437 through 29439.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (29437 + i + 1) *
      refinedSplineSample (66556 - (29437 + i) + 1)) = 1884322457444355867464507599089 := by
  have hc : boundaryPieceBlock 66556 29437 3 228 288 = 1884322457444355867464507599089 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29439. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66556 - (28800 + i) + 1)) = 390102132972823107087625589168663 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29440 through 29564.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (29440 + i + 1) *
      refinedSplineSample (66556 - (29440 + i) + 1)) = 78956534933871968062436807124322 := by
  have hc : boundaryPieceBlock 66556 29440 125 229 288 = 78956534933871968062436807124322 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29564. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66556 - (28800 + i) + 1)) = 469058667906695075150062396292985 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29565 through 29567.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (29565 + i + 1) *
      refinedSplineSample (66556 - (29565 + i) + 1)) = 1905491814480248212502439512799 := by
  have hc : boundaryPieceBlock 66556 29565 3 229 287 = 1905491814480248212502439512799 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29567. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66556 - (28800 + i) + 1)) = 470964159721175323362564835805784 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29568 through 29692.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (29568 + i + 1) *
      refinedSplineSample (66556 - (29568 + i) + 1)) = 79826362418590110304306111731952 := by
  have hc : boundaryPieceBlock 66556 29568 125 230 287 = 79826362418590110304306111731952 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29692. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66556 - (28800 + i) + 1)) = 550790522139765433666870947537736 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29693 through 29695.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (29693 + i + 1) *
      refinedSplineSample (66556 - (29693 + i) + 1)) = 1926071905813025525934621193142 := by
  have hc : boundaryPieceBlock 66556 29693 3 230 286 = 1926071905813025525934621193142 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29695. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66556 - (28800 + i) + 1)) = 552716594045578459192805568730878 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29696 through 29820.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (29696 + i + 1) *
      refinedSplineSample (66556 - (29696 + i) + 1)) = 80671355033286277038319709506720 := by
  have hc : boundaryPieceBlock 66556 29696 125 231 286 = 80671355033286277038319709506720 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29820. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66556 - (28800 + i) + 1)) = 633387949078864736231125278237598 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29821 through 29823.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (29821 + i + 1) *
      refinedSplineSample (66556 - (29821 + i) + 1)) = 1946049160737603298485301191201 := by
  have hc : boundaryPieceBlock 66556 29821 3 231 285 = 1946049160737603298485301191201 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29823. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66556 - (28800 + i) + 1)) = 635333998239602339529610579428799 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 28800 through 29823.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_448 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66556 - (28800 + i) + 1)) = 635333998239602339529610579428799 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
