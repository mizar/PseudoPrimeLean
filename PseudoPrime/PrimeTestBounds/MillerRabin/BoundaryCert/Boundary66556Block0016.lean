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
/-- Verify the signed convolution on indices 1152 through 1276.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66556 - (1152 + i) + 1)) = -59351827639340537077494384 := by
  have hc : boundaryPieceBlock 66556 1152 125 8 509 = -59351827639340537077494384 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1277 through 1279.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (1277 + i + 1) *
      refinedSplineSample (66556 - (1277 + i) + 1)) = -1708355407694572490610737 := by
  have hc : boundaryPieceBlock 66556 1277 3 8 508 = -1708355407694572490610737 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1279. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66556 - (1152 + i) + 1)) = -61060183047035109568105121 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1280 through 1404.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (1280 + i + 1) *
      refinedSplineSample (66556 - (1280 + i) + 1)) = -77675797544949925501747125 := by
  have hc : boundaryPieceBlock 66556 1280 125 9 508 = -77675797544949925501747125 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1404. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66556 - (1152 + i) + 1)) = -138735980591985035069852246 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1405 through 1407.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (1405 + i + 1) *
      refinedSplineSample (66556 - (1405 + i) + 1)) = -1957237906267270653725127 := by
  have hc : boundaryPieceBlock 66556 1405 3 9 507 = -1957237906267270653725127 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1407. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66556 - (1152 + i) + 1)) = -140693218498252305723577373 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1408 through 1532.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (1408 + i + 1) *
      refinedSplineSample (66556 - (1408 + i) + 1)) = -80272315025964778547867388 := by
  have hc : boundaryPieceBlock 66556 1408 125 10 507 = -80272315025964778547867388 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1532. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66556 - (1152 + i) + 1)) = -220965533524217084271444761 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1533 through 1535.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (1533 + i + 1) *
      refinedSplineSample (66556 - (1533 + i) + 1)) = -1847946598064480425644013 := by
  have hc : boundaryPieceBlock 66556 1533 3 10 506 = -1847946598064480425644013 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1535. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66556 - (1152 + i) + 1)) = -222813480122281564697088774 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1536 through 1660.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (1536 + i + 1) *
      refinedSplineSample (66556 - (1536 + i) + 1)) = -71194293683232134877940346 := by
  have hc : boundaryPieceBlock 66556 1536 125 11 506 = -71194293683232134877940346 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1660. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66556 - (1152 + i) + 1)) = -294007773805513699575029120 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1661 through 1663.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (1661 + i + 1) *
      refinedSplineSample (66556 - (1661 + i) + 1)) = -1541082261580294151516374 := by
  have hc : boundaryPieceBlock 66556 1661 3 11 505 = -1541082261580294151516374 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1663. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66556 - (1152 + i) + 1)) = -295548856067093993726545494 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1664 through 1788.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (1664 + i + 1) *
      refinedSplineSample (66556 - (1664 + i) + 1)) = -55430992594278015173525205 := by
  have hc : boundaryPieceBlock 66556 1664 125 12 505 = -55430992594278015173525205 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1788. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66556 - (1152 + i) + 1)) = -350979848661372008900070699 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1789 through 1791.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (1789 + i + 1) *
      refinedSplineSample (66556 - (1789 + i) + 1)) = -1097446823665040743676740 := by
  have hc : boundaryPieceBlock 66556 1789 3 12 504 = -1097446823665040743676740 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1791. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66556 - (1152 + i) + 1)) = -352077295485037049643747439 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1792 through 1916.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (1792 + i + 1) *
      refinedSplineSample (66556 - (1792 + i) + 1)) = -34040023799292975524360089 := by
  have hc : boundaryPieceBlock 66556 1792 125 13 504 = -34040023799292975524360089 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1916. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66556 - (1152 + i) + 1)) = -386117319284330025168107528 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1917 through 1919.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (1917 + i + 1) *
      refinedSplineSample (66556 - (1917 + i) + 1)) = -529119821423227429599805 := by
  have hc : boundaryPieceBlock 66556 1917 3 13 503 = -529119821423227429599805 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1919. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66556 - (1152 + i) + 1)) = -386646439105753252597707333 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1920 through 2044.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (1920 + i + 1) *
      refinedSplineSample (66556 - (1920 + i) + 1)) = -10995739106028461987799542 := by
  have hc : boundaryPieceBlock 66556 1920 125 14 503 = -10995739106028461987799542 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 2044. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66556 - (1152 + i) + 1)) = -397642178211781714585506875 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2045 through 2047.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (2045 + i + 1) *
      refinedSplineSample (66556 - (2045 + i) + 1)) = -6125656226105428489557 := by
  have hc : boundaryPieceBlock 66556 2045 3 14 502 = -6125656226105428489557 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 2047. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66556 - (1152 + i) + 1)) = -397648303868007820013996432 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2048 through 2172.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (2048 + i + 1) *
      refinedSplineSample (66556 - (2048 + i) + 1)) = 10111763303640623467221031 := by
  have hc : boundaryPieceBlock 66556 2048 125 15 502 = 10111763303640623467221031 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 2172. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66556 - (1152 + i) + 1)) = -387536540564367196546775401 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2173 through 2175.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (2173 + i + 1) *
      refinedSplineSample (66556 - (2173 + i) + 1)) = 480824921380285673901995 := by
  have hc : boundaryPieceBlock 66556 2173 3 15 501 = 480824921380285673901995 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 2175. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66556 - (1152 + i) + 1)) = -387055715642986910872873406 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 1152 through 2175.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_16 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66556 - (1152 + i) + 1)) = -387055715642986910872873406 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
