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
/-- Verify the signed convolution on indices 33920 through 34045.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66557 - (33920 + i) + 1)) = 92780072565054515736053489186622 := by
  have hc : boundaryPieceBlock 66557 33920 126 264 253 = 92780072565054515736053489186622 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34046 through 34047.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (34046 + i + 1) *
      refinedSplineSample (66557 - (34046 + i) + 1)) = 1471237676622448531789421371944 := by
  have hc : boundaryPieceBlock 66557 34046 2 264 252 = 1471237676622448531789421371944 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34047. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66557 - (33920 + i) + 1)) = 94251310241676964267842910558566 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34048 through 34173.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (34048 + i + 1) *
      refinedSplineSample (66557 - (34048 + i) + 1)) = 92585185617888574260819114539951 := by
  have hc : boundaryPieceBlock 66557 34048 126 265 252 = 92585185617888574260819114539951 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34173. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66557 - (33920 + i) + 1)) = 186836495859565538528662025098517 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34174 through 34175.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (34174 + i + 1) *
      refinedSplineSample (66557 - (34174 + i) + 1)) = 1467887895579193785870020259214 := by
  have hc : boundaryPieceBlock 66557 34174 2 265 251 = 1467887895579193785870020259214 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34175. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66557 - (33920 + i) + 1)) = 188304383755144732314532045357731 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34176 through 34301.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (34176 + i + 1) *
      refinedSplineSample (66557 - (34176 + i) + 1)) = 92358038714764464976219485015663 := by
  have hc : boundaryPieceBlock 66557 34176 126 266 251 = 92358038714764464976219485015663 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34301. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66557 - (33920 + i) + 1)) = 280662422469909197290751530373394 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34302 through 34303.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (34302 + i + 1) *
      refinedSplineSample (66557 - (34302 + i) + 1)) = 1464027040572329320003334394316 := by
  have hc : boundaryPieceBlock 66557 34302 2 266 250 = 1464027040572329320003334394316 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34303. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66557 - (33920 + i) + 1)) = 282126449510481526610754864767710 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34304 through 34429.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (34304 + i + 1) *
      refinedSplineSample (66557 - (34304 + i) + 1)) = 92098778244161786986077041149721 := by
  have hc : boundaryPieceBlock 66557 34304 126 267 250 = 92098778244161786986077041149721 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34429. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66557 - (33920 + i) + 1)) = 374225227754643313596831905917431 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34430 through 34431.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (34430 + i + 1) *
      refinedSplineSample (66557 - (34430 + i) + 1)) = 1459657737085335206530217045908 := by
  have hc : boundaryPieceBlock 66557 34430 2 267 249 = 1459657737085335206530217045908 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34431. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66557 - (33920 + i) + 1)) = 375684885491728648803362122963339 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34432 through 34557.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (34432 + i + 1) *
      refinedSplineSample (66557 - (34432 + i) + 1)) = 91807529148260930150573447994841 := by
  have hc : boundaryPieceBlock 66557 34432 126 268 249 = 91807529148260930150573447994841 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34557. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66557 - (33920 + i) + 1)) = 467492414639989578953935570958180 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34558 through 34559.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (34558 + i + 1) *
      refinedSplineSample (66557 - (34558 + i) + 1)) = 1454781296632145139828868582014 := by
  have hc : boundaryPieceBlock 66557 34558 2 268 248 = 1454781296632145139828868582014 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34559. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66557 - (33920 + i) + 1)) = 468947195936621724093764439540194 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34560 through 34685.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (34560 + i + 1) *
      refinedSplineSample (66557 - (34560 + i) + 1)) = 91484383324108369410560459951801 := by
  have hc : boundaryPieceBlock 66557 34560 126 269 248 = 91484383324108369410560459951801 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34685. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66557 - (33920 + i) + 1)) = 560431579260730093504324899491995 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34686 through 34687.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (34686 + i + 1) *
      refinedSplineSample (66557 - (34686 + i) + 1)) = 1449399477661297017722528093010 := by
  have hc : boundaryPieceBlock 66557 34686 2 269 247 = 1449399477661297017722528093010 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34687. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66557 - (33920 + i) + 1)) = 561880978738391390522047427585005 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34688 through 34813.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (34688 + i + 1) *
      refinedSplineSample (66557 - (34688 + i) + 1)) = 91129467763074432315481577293930 := by
  have hc : boundaryPieceBlock 66557 34688 126 270 247 = 91129467763074432315481577293930 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34813. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66557 - (33920 + i) + 1)) = 653010446501465822837529004878935 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34814 through 34815.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (34814 + i + 1) *
      refinedSplineSample (66557 - (34814 + i) + 1)) = 1443514511001666283061315632444 := by
  have hc : boundaryPieceBlock 66557 34814 2 270 246 = 1443514511001666283061315632444 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34815. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66557 - (33920 + i) + 1)) = 654453961012467489120590320511379 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34816 through 34941.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (34816 + i + 1) *
      refinedSplineSample (66557 - (34816 + i) + 1)) = 90742922016236432492601125019820 := by
  have hc : boundaryPieceBlock 66557 34816 126 271 246 = 90742922016236432492601125019820 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34941. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66557 - (33920 + i) + 1)) = 745196883028703921613191445531199 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34942 through 34943.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (34942 + i + 1) *
      refinedSplineSample (66557 - (34942 + i) + 1)) = 1437128600379690373602041040236 := by
  have hc : boundaryPieceBlock 66557 34942 2 271 245 = 1437128600379690373602041040236 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34943. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66557 - (33920 + i) + 1)) = 746634011629083611986793486571435 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 33920 through 34943.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_528 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66557 - (33920 + i) + 1)) = 746634011629083611986793486571435 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
