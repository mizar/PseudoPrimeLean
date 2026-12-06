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
/-- Verify the signed convolution on indices 34944 through 35068.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66556 - (34944 + i) + 1)) = 89603182594016665187246174186701 := by
  have hc : boundaryPieceBlock 66556 34944 125 272 245 = 89603182594016665187246174186701 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35069 through 35071.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (35069 + i + 1) *
      refinedSplineSample (66556 - (35069 + i) + 1)) = 2145249739760136851255609266972 := by
  have hc : boundaryPieceBlock 66556 35069 3 272 244 = 2145249739760136851255609266972 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35071. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66556 - (34944 + i) + 1)) = 91748432333776802038501783453673 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35072 through 35196.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (35072 + i + 1) *
      refinedSplineSample (66556 - (35072 + i) + 1)) = 89157439281863449074519639588683 := by
  have hc : boundaryPieceBlock 66556 35072 125 273 244 = 89157439281863449074519639588683 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35196. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66556 - (34944 + i) + 1)) = 180905871615640251113021423042356 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35197 through 35199.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (35197 + i + 1) *
      refinedSplineSample (66556 - (35197 + i) + 1)) = 2134181138528121186245743489640 := by
  have hc : boundaryPieceBlock 66556 35197 3 273 243 = 2134181138528121186245743489640 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35199. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66556 - (34944 + i) + 1)) = 183040052754168372299267166531996 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35200 through 35324.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (35200 + i + 1) *
      refinedSplineSample (66556 - (35200 + i) + 1)) = 88680868154291460167974750818151 := by
  have hc : boundaryPieceBlock 66556 35200 125 274 243 = 88680868154291460167974750818151 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35324. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66556 - (34944 + i) + 1)) = 271720920908459832467241917350147 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35325 through 35327.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (35325 + i + 1) *
      refinedSplineSample (66556 - (35325 + i) + 1)) = 2122375227486556946613177794981 := by
  have hc : boundaryPieceBlock 66556 35325 3 274 242 = 2122375227486556946613177794981 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35327. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66556 - (34944 + i) + 1)) = 273843296135946389413855095145128 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35328 through 35452.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (35328 + i + 1) *
      refinedSplineSample (66556 - (35328 + i) + 1)) = 88173688009634959263658181665200 := by
  have hc : boundaryPieceBlock 66556 35328 125 275 242 = 88173688009634959263658181665200 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35452. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66556 - (34944 + i) + 1)) = 362016984145581348677513276810328 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35453 through 35455.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (35453 + i + 1) *
      refinedSplineSample (66556 - (35453 + i) + 1)) = 2109837521222442987362130111242 := by
  have hc : boundaryPieceBlock 66556 35453 3 275 241 = 2109837521222442987362130111242 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35455. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66556 - (34944 + i) + 1)) = 364126821666803791664875406921570 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35456 through 35580.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (35456 + i + 1) *
      refinedSplineSample (66556 - (35456 + i) + 1)) = 87636150410085270209367342573954 := by
  have hc : boundaryPieceBlock 66556 35456 125 276 241 = 87636150410085270209367342573954 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35580. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66556 - (34944 + i) + 1)) = 451762972076889061874242749495524 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35581 through 35583.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (35581 + i + 1) *
      refinedSplineSample (66556 - (35581 + i) + 1)) = 2096574588316198335411965809716 := by
  have hc : boundaryPieceBlock 66556 35581 3 276 240 = 2096574588316198335411965809716 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35583. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66556 - (34944 + i) + 1)) = 453859546665205260209654715305240 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35584 through 35708.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (35584 + i + 1) *
      refinedSplineSample (66556 - (35584 + i) + 1)) = 87068540260343086890901917732521 := by
  have hc : boundaryPieceBlock 66556 35584 125 277 240 = 87068540260343086890901917732521 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35708. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66556 - (34944 + i) + 1)) = 540928086925548347100556633037761 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35709 through 35711.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (35709 + i + 1) *
      refinedSplineSample (66556 - (35709 + i) + 1)) = 2082593511380040820759344910797 := by
  have hc : boundaryPieceBlock 66556 35709 3 277 239 = 2082593511380040820759344910797 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35711. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66556 - (34944 + i) + 1)) = 543010680436928387921315977948558 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35712 through 35836.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (35712 + i + 1) *
      refinedSplineSample (66556 - (35712 + i) + 1)) = 86471169135679144220627939745870 := by
  have hc : boundaryPieceBlock 66556 35712 125 278 239 = 86471169135679144220627939745870 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35836. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66556 - (34944 + i) + 1)) = 629481849572607532141943917694428 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35837 through 35839.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (35837 + i + 1) *
      refinedSplineSample (66556 - (35837 + i) + 1)) = 2067902208648833047807089984958 := by
  have hc : boundaryPieceBlock 66556 35837 3 278 238 = 2067902208648833047807089984958 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35839. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66556 - (34944 + i) + 1)) = 631549751781256365189751007679386 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35840 through 35964.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (35840 + i + 1) *
      refinedSplineSample (66556 - (35840 + i) + 1)) = 85844386204047822236343104198299 := by
  have hc : boundaryPieceBlock 66556 35840 125 279 238 = 85844386204047822236343104198299 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35964. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66556 - (34944 + i) + 1)) = 717394137985304187426094111877685 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35965 through 35967.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (35965 + i + 1) *
      refinedSplineSample (66556 - (35965 + i) + 1)) = 2052509547083570862549689466642 := by
  have hc : boundaryPieceBlock 66556 35965 3 279 237 = 2052509547083570862549689466642 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35967. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66556 - (34944 + i) + 1)) = 719446647532387758288643801344327 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 34944 through 35967.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_544 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66556 - (34944 + i) + 1)) = 719446647532387758288643801344327 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
