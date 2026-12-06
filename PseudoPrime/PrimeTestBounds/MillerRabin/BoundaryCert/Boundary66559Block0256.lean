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
/-- Verify the signed convolution on indices 32896 through 33023.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66559 - (32896 + i) + 1)) = 94659387658404830588235358665902 := by
  have hc : boundaryPieceBlock 66559 32896 128 256 261 = 94659387658404830588235358665902 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33024 through 33151.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (33024 + i + 1) *
      refinedSplineSample (66559 - (33024 + i) + 1)) = 94725628496233554116891538366270 := by
  have hc : boundaryPieceBlock 66559 33024 128 257 260 = 94725628496233554116891538366270 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33151. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66559 - (32896 + i) + 1)) = 189385016154638384705126897032172 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33152 through 33279.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (33152 + i + 1) *
      refinedSplineSample (66559 - (33152 + i) + 1)) = 94758764663311592436762941713351 := by
  have hc : boundaryPieceBlock 66559 33152 128 258 259 = 94758764663311592436762941713351 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33279. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66559 - (32896 + i) + 1)) = 284143780817949977141889838745523 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33280 through 33407.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (33280 + i + 1) *
      refinedSplineSample (66559 - (33280 + i) + 1)) = 94758764663311592436762941713351 := by
  have hc : boundaryPieceBlock 66559 33280 128 259 258 = 94758764663311592436762941713351 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33407. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66559 - (32896 + i) + 1)) = 378902545481261569578652780458874 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33408 through 33535.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (33408 + i + 1) *
      refinedSplineSample (66559 - (33408 + i) + 1)) = 94725628496233554116891538366270 := by
  have hc : boundaryPieceBlock 66559 33408 128 260 257 = 94725628496233554116891538366270 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33535. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66559 - (32896 + i) + 1)) = 473628173977495123695544318825144 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33536 through 33663.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (33536 + i + 1) *
      refinedSplineSample (66559 - (33536 + i) + 1)) = 94659387658404830588235358665902 := by
  have hc : boundaryPieceBlock 66559 33536 128 261 256 = 94659387658404830588235358665902 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33663. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66559 - (32896 + i) + 1)) = 568287561635899954283779677491046 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33664 through 33791.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (33664 + i + 1) *
      refinedSplineSample (66559 - (33664 + i) + 1)) = 94560096174930724360003023242860 := by
  have hc : boundaryPieceBlock 66559 33664 128 262 255 = 94560096174930724360003023242860 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33791. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66559 - (32896 + i) + 1)) = 662847657810830678643782700733906 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33792 through 33919.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (33792 + i + 1) *
      refinedSplineSample (66559 - (33792 + i) + 1)) = 94427843302877635241125946683453 := by
  have hc : boundaryPieceBlock 66559 33792 128 263 254 = 94427843302877635241125946683453 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33919. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66559 - (32896 + i) + 1)) = 757275501113708313884908647417359 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33920 through 34047.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66559 - (33920 + i) + 1)) = 94262706601724421072432657747424 := by
  have hc : boundaryPieceBlock 66559 33920 128 264 253 = 94262706601724421072432657747424 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 34047. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66559 - (32896 + i) + 1)) = 851538207715432734957341305164783 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34048 through 34175.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (34048 + i + 1) *
      refinedSplineSample (66559 - (34048 + i) + 1)) = 94064725597456070862406982139937 := by
  have hc : boundaryPieceBlock 66559 34048 128 265 252 = 94064725597456070862406982139937 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 34175. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66559 - (32896 + i) + 1)) = 945602933312888805819748287304720 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34176 through 34303.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (34176 + i + 1) *
      refinedSplineSample (66559 - (34176 + i) + 1)) = 93833972650793418559065144384699 := by
  have hc : boundaryPieceBlock 66559 34176 128 266 251 = 93833972650793418559065144384699 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 34303. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66559 - (32896 + i) + 1)) = 1039436905963682224378813431689419 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34304 through 34431.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (34304 + i + 1) *
      refinedSplineSample (66559 - (34304 + i) + 1)) = 93570596354222043925518267472970 := by
  have hc : boundaryPieceBlock 66559 34304 128 267 250 = 93570596354222043925518267472970 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 34431. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66559 - (32896 + i) + 1)) = 1133007502317904268304331699162389 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34432 through 34559.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (34432 + i + 1) *
      refinedSplineSample (66559 - (34432 + i) + 1)) = 93274724019137565294211901994491 := by
  have hc : boundaryPieceBlock 66559 34432 128 268 249 = 93274724019137565294211901994491 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 34559. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66559 - (32896 + i) + 1)) = 1226282226337041833598543601156880 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34560 through 34687.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (34560 + i + 1) *
      refinedSplineSample (66559 - (34560 + i) + 1)) = 92946449195810240470511707032691 := by
  have hc : boundaryPieceBlock 66559 34560 128 269 248 = 92946449195810240470511707032691 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 34687. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66559 - (32896 + i) + 1)) = 1319228675532852074069055308189571 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34688 through 34815.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (34688 + i + 1) *
      refinedSplineSample (66559 - (34688 + i) + 1)) = 92585900933609473218568653104741 := by
  have hc : boundaryPieceBlock 66559 34688 128 270 247 = 92585900933609473218568653104741 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 34815. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66559 - (32896 + i) + 1)) = 1411814576466461547287623961294312 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34816 through 34943.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (34816 + i + 1) *
      refinedSplineSample (66559 - (34816 + i) + 1)) = 92193220959756764817883617048218 := by
  have hc : boundaryPieceBlock 66559 34816 128 271 246 = 92193220959756764817883617048218 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 34943. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66559 - (32896 + i) + 1)) = 1504007797426218312105507578342530 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 32896 through 34943.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_256 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66559 - (32896 + i) + 1)) = 1504007797426218312105507578342530 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
