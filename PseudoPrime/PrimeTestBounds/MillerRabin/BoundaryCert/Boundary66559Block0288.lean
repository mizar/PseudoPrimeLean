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

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36992 through 37119.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66559 - (36992 + i) + 1)) = 80866372493388169473770147028089 := by
  have hc : boundaryPieceBlock 66559 36992 128 288 229 = 80866372493388169473770147028089 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37120 through 37247.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (37120 + i + 1) *
      refinedSplineSample (66559 - (37120 + i) + 1)) = 79950796978035538214000429317578 := by
  have hc : boundaryPieceBlock 66559 37120 128 289 228 = 79950796978035538214000429317578 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37247. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66559 - (36992 + i) + 1)) = 160817169471423707687770576345667 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37248 through 37375.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (37248 + i + 1) *
      refinedSplineSample (66559 - (37248 + i) + 1)) = 79010895846041171032476462615571 := by
  have hc : boundaryPieceBlock 66559 37248 128 290 227 = 79010895846041171032476462615571 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37375. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66559 - (36992 + i) + 1)) = 239828065317464878720247038961238 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37376 through 37503.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (37376 + i + 1) *
      refinedSplineSample (66559 - (37376 + i) + 1)) = 78047190562781987439890962645606 := by
  have hc : boundaryPieceBlock 66559 37376 128 291 226 = 78047190562781987439890962645606 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37503. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66559 - (36992 + i) + 1)) = 317875255880246866160138001606844 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37504 through 37631.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (37504 + i + 1) *
      refinedSplineSample (66559 - (37504 + i) + 1)) = 77060195644162462921830222398115 := by
  have hc : boundaryPieceBlock 66559 37504 128 292 225 = 77060195644162462921830222398115 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37631. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66559 - (36992 + i) + 1)) = 394935451524409329081968224004959 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37632 through 37759.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (37632 + i + 1) *
      refinedSplineSample (66559 - (37632 + i) + 1)) = 76050393723743378664408799208465 := by
  have hc : boundaryPieceBlock 66559 37632 128 293 224 = 76050393723743378664408799208465 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37759. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66559 - (36992 + i) + 1)) = 470985845248152707746377023213424 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37760 through 37887.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (37760 + i + 1) *
      refinedSplineSample (66559 - (37760 + i) + 1)) = 75018233011870675061194861834923 := by
  have hc : boundaryPieceBlock 66559 37760 128 294 223 = 75018233011870675061194861834923 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37887. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66559 - (36992 + i) + 1)) = 546004078260023382807571885048347 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37888 through 38015.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (37888 + i + 1) *
      refinedSplineSample (66559 - (37888 + i) + 1)) = 73964122799496108866931780000565 := by
  have hc : boundaryPieceBlock 66559 37888 128 295 222 = 73964122799496108866931780000565 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 38015. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66559 - (36992 + i) + 1)) = 619968201059519491674503665048912 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38016 through 38143.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66559 - (38016 + i) + 1)) = 72888431405555546111419719663328 := by
  have hc : boundaryPieceBlock 66559 38016 128 296 221 = 72888431405555546111419719663328 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 38143. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66559 - (36992 + i) + 1)) = 692856632465075037785923384712240 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38144 through 38271.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (38144 + i + 1) *
      refinedSplineSample (66559 - (38144 + i) + 1)) = 71791485827834399656269783564831 := by
  have hc : boundaryPieceBlock 66559 38144 128 297 220 = 71791485827834399656269783564831 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 38271. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66559 - (36992 + i) + 1)) = 764648118292909437442193168277071 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38272 through 38399.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (38272 + i + 1) *
      refinedSplineSample (66559 - (38272 + i) + 1)) = 70673568385718140603797925508885 := by
  have hc : boundaryPieceBlock 66559 38272 128 298 219 = 70673568385718140603797925508885 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 38399. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66559 - (36992 + i) + 1)) = 835321686678627578045991093785956 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38400 through 38527.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (38400 + i + 1) *
      refinedSplineSample (66559 - (38400 + i) + 1)) = 69534920282682739308255812493014 := by
  have hc : boundaryPieceBlock 66559 38400 128 299 218 = 69534920282682739308255812493014 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 38527. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66559 - (36992 + i) + 1)) = 904856606961310317354246906278970 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38528 through 38655.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (38528 + i + 1) *
      refinedSplineSample (66559 - (38528 + i) + 1)) = 68375753643597937918775707859345 := by
  have hc : boundaryPieceBlock 66559 38528 128 300 217 = 68375753643597937918775707859345 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 38655. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66559 - (36992 + i) + 1)) = 973232360604908255273022614138315 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38656 through 38783.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (38656 + i + 1) *
      refinedSplineSample (66559 - (38656 + i) + 1)) = 67196262121717373475260337363056 := by
  have hc : boundaryPieceBlock 66559 38656 128 301 216 = 67196262121717373475260337363056 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 38783. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66559 - (36992 + i) + 1)) = 1040428622726625628748282951501371 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38784 through 38911.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (38784 + i + 1) *
      refinedSplineSample (66559 - (38784 + i) + 1)) = 65996622788066403408681939994466 := by
  have hc : boundaryPieceBlock 66559 38784 128 302 215 = 65996622788066403408681939994466 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 38911. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66559 - (36992 + i) + 1)) = 1106425245514692032156964891495837 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38912 through 39039.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (38912 + i + 1) *
      refinedSplineSample (66559 - (38912 + i) + 1)) = 64777000353379919423554417512413 := by
  have hc : boundaryPieceBlock 66559 38912 128 303 214 = 64777000353379919423554417512413 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 39039. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66559 - (36992 + i) + 1)) = 1171202245868071951580519309008250 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 36992 through 39039.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_288 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66559 - (36992 + i) + 1)) = 1171202245868071951580519309008250 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
