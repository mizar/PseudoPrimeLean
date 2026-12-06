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
/-- Verify the signed convolution on indices 33920 through 34044.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66556 - (33920 + i) + 1)) = 92038871366802617505496693098450 := by
  have hc : boundaryPieceBlock 66556 33920 125 264 253 = 92038871366802617505496693098450 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34045 through 34047.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (34045 + i + 1) *
      refinedSplineSample (66556 - (34045 + i) + 1)) = 2206739583819773300880286308004 := by
  have hc : boundaryPieceBlock 66556 34045 3 264 252 = 2206739583819773300880286308004 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34047. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66556 - (33920 + i) + 1)) = 94245610950622390806376979406454 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34048 through 34172.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (34048 + i + 1) *
      refinedSplineSample (66556 - (34048 + i) + 1)) = 91845531440506305052113590921655 := by
  have hc : boundaryPieceBlock 66556 34048 125 265 252 = 91845531440506305052113590921655 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34172. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66556 - (33920 + i) + 1)) = 186091142391128695858490570328109 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34173 through 34175.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (34173 + i + 1) *
      refinedSplineSample (66556 - (34173 + i) + 1)) = 2201714920450731940193361549936 := by
  have hc : boundaryPieceBlock 66556 34173 3 265 251 = 2201714920450731940193361549936 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34175. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66556 - (33920 + i) + 1)) = 188292857311579427798683931878045 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34176 through 34300.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (34176 + i + 1) *
      refinedSplineSample (66556 - (34176 + i) + 1)) = 91620187554341330228638075356713 := by
  have hc : boundaryPieceBlock 66556 34176 125 266 251 = 91620187554341330228638075356713 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34300. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66556 - (33920 + i) + 1)) = 279913044865920758027322007234758 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34301 through 34303.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (34301 + i + 1) *
      refinedSplineSample (66556 - (34301 + i) + 1)) = 2195923648019011815500491364578 := by
  have hc : boundaryPieceBlock 66556 34301 3 266 250 = 2195923648019011815500491364578 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34303. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66556 - (33920 + i) + 1)) = 282108968513939769842822498599336 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34304 through 34428.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (34304 + i + 1) *
      refinedSplineSample (66556 - (34304 + i) + 1)) = 91362984990955496243400449715440 := by
  have hc : boundaryPieceBlock 66556 34304 125 267 250 = 91362984990955496243400449715440 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34428. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66556 - (33920 + i) + 1)) = 373471953504895266086222948314776 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34429 through 34431.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (34429 + i + 1) *
      refinedSplineSample (66556 - (34429 + i) + 1)) = 2189369698907107953492115736678 := by
  have hc : boundaryPieceBlock 66556 34429 3 267 249 = 2189369698907107953492115736678 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34431. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66556 - (33920 + i) + 1)) = 375661323203802374039715064051454 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34432 through 34556.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (34432 + i + 1) *
      refinedSplineSample (66556 - (34432 + i) + 1)) = 91074047511451820617045498651654 := by
  have hc : boundaryPieceBlock 66556 34432 125 268 249 = 91074047511451820617045498651654 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34556. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66556 - (33920 + i) + 1)) = 466735370715254194656760562703108 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34557 through 34559.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (34557 + i + 1) *
      refinedSplineSample (66556 - (34557 + i) + 1)) = 2182055039747614256330719880446 := by
  have hc : boundaryPieceBlock 66556 34557 3 268 248 = 2182055039747614256330719880446 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34559. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66556 - (33920 + i) + 1)) = 468917425755001808913091282583554 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34560 through 34684.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (34560 + i + 1) *
      refinedSplineSample (66556 - (34560 + i) + 1)) = 90753466190464417261494168403731 := by
  have hc : boundaryPieceBlock 66556 34560 125 269 248 = 90753466190464417261494168403731 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34684. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66556 - (33920 + i) + 1)) = 559670891945466226174585450987285 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34685 through 34687.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (34685 + i + 1) *
      refinedSplineSample (66556 - (34685 + i) + 1)) = 2173982306716616949391422621056 := by
  have hc : boundaryPieceBlock 66556 34685 3 269 247 = 2173982306716616949391422621056 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34687. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66556 - (33920 + i) + 1)) = 561844874252182843123976873608341 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34688 through 34812.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (34688 + i + 1) *
      refinedSplineSample (66556 - (34688 + i) + 1)) = 90401366990369845166728141064108 := by
  have hc : boundaryPieceBlock 66556 34688 125 270 247 = 90401366990369845166728141064108 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34812. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66556 - (33920 + i) + 1)) = 652246241242552688290705014672449 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34813 through 34815.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (34813 + i + 1) *
      refinedSplineSample (66556 - (34813 + i) + 1)) = 2165154845027401591174006551070 := by
  have hc : boundaryPieceBlock 66556 34813 3 270 246 = 2165154845027401591174006551070 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34815. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66556 - (33920 + i) + 1)) = 654411396087580089881879021223519 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34816 through 34940.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (34816 + i + 1) *
      refinedSplineSample (66556 - (34816 + i) + 1)) = 90017888373694158611328857102657 := by
  have hc : boundaryPieceBlock 66556 34816 125 271 246 = 90017888373694158611328857102657 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34940. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66556 - (33920 + i) + 1)) = 744429284461274248493207878326176 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34941 through 34943.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (34941 + i + 1) *
      refinedSplineSample (66556 - (34941 + i) + 1)) = 2155575962687348223913911014480 := by
  have hc : boundaryPieceBlock 66556 34941 3 271 245 = 2155575962687348223913911014480 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34943. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66556 - (33920 + i) + 1)) = 746584860423961596717121789340656 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 33920 through 34943.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_528 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66556 - (33920 + i) + 1)) = 746584860423961596717121789340656 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
