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
/-- Verify the signed convolution on indices 31872 through 31996.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66556 - (31872 + i) + 1)) = 90753466190464417261494168403731 := by
  have hc : boundaryPieceBlock 66556 31872 125 248 269 = 90753466190464417261494168403731 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31997 through 31999.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (31997 + i + 1) *
      refinedSplineSample (66556 - (31997 + i) + 1)) = 2182055039747614256330719880446 := by
  have hc : boundaryPieceBlock 66556 31997 3 248 268 = 2182055039747614256330719880446 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 31999. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66556 - (31872 + i) + 1)) = 92935521230212031517824888284177 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32000 through 32124.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (32000 + i + 1) *
      refinedSplineSample (66556 - (32000 + i) + 1)) = 91074047511451820617045498651654 := by
  have hc : boundaryPieceBlock 66556 32000 125 249 268 = 91074047511451820617045498651654 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32124. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66556 - (31872 + i) + 1)) = 184009568741663852134870386935831 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32125 through 32127.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (32125 + i + 1) *
      refinedSplineSample (66556 - (32125 + i) + 1)) = 2189369698907107953492115736678 := by
  have hc : boundaryPieceBlock 66556 32125 3 249 267 = 2189369698907107953492115736678 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32127. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66556 - (31872 + i) + 1)) = 186198938440570960088362502672509 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32128 through 32252.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (32128 + i + 1) *
      refinedSplineSample (66556 - (32128 + i) + 1)) = 91362984990955496243400449715440 := by
  have hc : boundaryPieceBlock 66556 32128 125 250 267 = 91362984990955496243400449715440 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32252. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66556 - (31872 + i) + 1)) = 277561923431526456331762952387949 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32253 through 32255.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (32253 + i + 1) *
      refinedSplineSample (66556 - (32253 + i) + 1)) = 2195923648019011815500491364578 := by
  have hc : boundaryPieceBlock 66556 32253 3 250 266 = 2195923648019011815500491364578 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32255. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66556 - (31872 + i) + 1)) = 279757847079545468147263443752527 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32256 through 32380.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (32256 + i + 1) *
      refinedSplineSample (66556 - (32256 + i) + 1)) = 91620187554341330228638075356713 := by
  have hc : boundaryPieceBlock 66556 32256 125 251 266 = 91620187554341330228638075356713 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32380. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66556 - (31872 + i) + 1)) = 371378034633886798375901519109240 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32381 through 32383.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (32381 + i + 1) *
      refinedSplineSample (66556 - (32381 + i) + 1)) = 2201714920450731940193361549936 := by
  have hc : boundaryPieceBlock 66556 32381 3 251 265 = 2201714920450731940193361549936 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32383. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66556 - (31872 + i) + 1)) = 373579749554337530316094880659176 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32384 through 32508.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (32384 + i + 1) *
      refinedSplineSample (66556 - (32384 + i) + 1)) = 91845531440506305052113590921655 := by
  have hc : boundaryPieceBlock 66556 32384 125 252 265 = 91845531440506305052113590921655 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32508. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66556 - (31872 + i) + 1)) = 465425280994843835368208471580831 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32509 through 32511.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (32509 + i + 1) *
      refinedSplineSample (66556 - (32509 + i) + 1)) = 2206739583819773300880286308004 := by
  have hc : boundaryPieceBlock 66556 32509 3 252 264 = 2206739583819773300880286308004 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32511. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66556 - (31872 + i) + 1)) = 467632020578663608669088757888835 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32512 through 32636.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (32512 + i + 1) *
      refinedSplineSample (66556 - (32512 + i) + 1)) = 92038871366802617505496693098450 := by
  have hc : boundaryPieceBlock 66556 32512 125 253 264 = 92038871366802617505496693098450 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32636. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66556 - (31872 + i) + 1)) = 559670891945466226174585450987285 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32637 through 32639.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (32637 + i + 1) *
      refinedSplineSample (66556 - (32637 + i) + 1)) = 2210994932238915769119994737472 := by
  have hc : boundaryPieceBlock 66556 32637 3 253 263 = 2210994932238915769119994737472 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32639. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66556 - (31872 + i) + 1)) = 561881886877705141943705445724757 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32640 through 32764.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (32640 + i + 1) *
      refinedSplineSample (66556 - (32640 + i) + 1)) = 92200136112493465906062252217319 := by
  have hc : boundaryPieceBlock 66556 32640 125 254 263 = 92200136112493465906062252217319 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32764. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66556 - (31872 + i) + 1)) = 654082022990198607849767697942076 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32765 through 32767.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (32765 + i + 1) *
      refinedSplineSample (66556 - (32765 + i) + 1)) = 2214480118471358886155686867870 := by
  have hc : boundaryPieceBlock 66556 32765 3 254 262 = 2214480118471358886155686867870 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32767. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66556 - (31872 + i) + 1)) = 656296503108669966735923384809946 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32768 through 32892.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (32768 + i + 1) *
      refinedSplineSample (66556 - (32768 + i) + 1)) = 92329287607211598172421381973267 := by
  have hc : boundaryPieceBlock 66556 32768 125 255 262 = 92329287607211598172421381973267 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32892. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66556 - (31872 + i) + 1)) = 748625790715881564908344766783213 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32893 through 32895.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (32893 + i + 1) *
      refinedSplineSample (66556 - (32893 + i) + 1)) = 2217193904164328134122153194728 := by
  have hc : boundaryPieceBlock 66556 32893 3 255 261 = 2217193904164328134122153194728 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32895. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66556 - (31872 + i) + 1)) = 750842984620045893042466919977941 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 31872 through 32895.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_496 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66556 - (31872 + i) + 1)) = 750842984620045893042466919977941 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
