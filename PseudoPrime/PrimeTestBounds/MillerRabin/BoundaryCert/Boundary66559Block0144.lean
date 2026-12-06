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
/-- Verify the signed convolution on indices 18560 through 18687.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66559 - (18560 + i) + 1)) = -906895940566964025289822119043 := by
  have hc : boundaryPieceBlock 66559 18560 128 144 373 = -906895940566964025289822119043 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18688 through 18815.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (18688 + i + 1) *
      refinedSplineSample (66559 - (18688 + i) + 1)) = -998177353099070983643843634901 := by
  have hc : boundaryPieceBlock 66559 18688 128 145 372 = -998177353099070983643843634901 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 18815. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66559 - (18560 + i) + 1)) = -1905073293666035008933665753944 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18816 through 18943.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (18816 + i + 1) *
      refinedSplineSample (66559 - (18816 + i) + 1)) = -1081232903138114328295479312863 := by
  have hc : boundaryPieceBlock 66559 18816 128 146 371 = -1081232903138114328295479312863 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 18943. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66559 - (18560 + i) + 1)) = -2986306196804149337229145066807 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18944 through 19071.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (18944 + i + 1) *
      refinedSplineSample (66559 - (18944 + i) + 1)) = -1153516781680169044834833057169 := by
  have hc : boundaryPieceBlock 66559 18944 128 147 370 = -1153516781680169044834833057169 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19071. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66559 - (18560 + i) + 1)) = -4139822978484318382063978123976 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19072 through 19199.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (19072 + i + 1) *
      refinedSplineSample (66559 - (19072 + i) + 1)) = -1212413134081348229907475707169 := by
  have hc : boundaryPieceBlock 66559 19072 128 148 369 = -1212413134081348229907475707169 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19199. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66559 - (18560 + i) + 1)) = -5352236112565666611971453831145 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19200 through 19327.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (19200 + i + 1) *
      refinedSplineSample (66559 - (19200 + i) + 1)) = -1255260378508783110354031531059 := by
  have hc : boundaryPieceBlock 66559 19200 128 149 368 = -1255260378508783110354031531059 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19327. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66559 - (18560 + i) + 1)) = -6607496491074449722325485362204 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19328 through 19455.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (19328 + i + 1) *
      refinedSplineSample (66559 - (19328 + i) + 1)) = -1279380393591648881545963295423 := by
  have hc : boundaryPieceBlock 66559 19328 128 150 367 = -1279380393591648881545963295423 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19455. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66559 - (18560 + i) + 1)) = -7886876884666098603871448657627 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19456 through 19583.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (19456 + i + 1) *
      refinedSplineSample (66559 - (19456 + i) + 1)) = -1282093274510600923552294035773 := by
  have hc : boundaryPieceBlock 66559 19456 128 151 366 = -1282093274510600923552294035773 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19583. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66559 - (18560 + i) + 1)) = -9168970159176699527423742693400 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19584 through 19711.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66559 - (19584 + i) + 1)) = -1260730378061949203172378499983 := by
  have hc : boundaryPieceBlock 66559 19584 128 152 365 = -1260730378061949203172378499983 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19711. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66559 - (18560 + i) + 1)) = -10429700537238648730596121193383 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19712 through 19839.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (19712 + i + 1) *
      refinedSplineSample (66559 - (19712 + i) + 1)) = -1212647142587807814554519308631 := by
  have hc : boundaryPieceBlock 66559 19712 128 153 364 = -1212647142587807814554519308631 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19839. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66559 - (18560 + i) + 1)) = -11642347679826456545150640502014 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19840 through 19967.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (19840 + i + 1) *
      refinedSplineSample (66559 - (19840 + i) + 1)) = -1135240956328376286895243805145 := by
  have hc : boundaryPieceBlock 66559 19840 128 154 363 = -1135240956328376286895243805145 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19967. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66559 - (18560 + i) + 1)) = -12777588636154832832045884307159 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19968 through 20095.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (19968 + i + 1) *
      refinedSplineSample (66559 - (19968 + i) + 1)) = -1025988103279925028458798268444 := by
  have hc : boundaryPieceBlock 66559 19968 128 155 362 = -1025988103279925028458798268444 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 20095. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66559 - (18560 + i) + 1)) = -13803576739434757860504682575603 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20096 through 20223.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (20096 + i + 1) *
      refinedSplineSample (66559 - (20096 + i) + 1)) = -882466689527939843933033340199 := by
  have hc : boundaryPieceBlock 66559 20096 128 156 361 = -882466689527939843933033340199 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 20223. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66559 - (18560 + i) + 1)) = -14686043428962697704437715915802 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20224 through 20351.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (20224 + i + 1) *
      refinedSplineSample (66559 - (20224 + i) + 1)) = -702360790779655299304159839365 := by
  have hc : boundaryPieceBlock 66559 20224 128 157 360 = -702360790779655299304159839365 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 20351. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66559 - (18560 + i) + 1)) = -15388404219742353003741875755167 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20352 through 20479.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (20352 + i + 1) *
      refinedSplineSample (66559 - (20352 + i) + 1)) = -483470035336172342213369307385 := by
  have hc : boundaryPieceBlock 66559 20352 128 158 359 = -483470035336172342213369307385 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 20479. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66559 - (18560 + i) + 1)) = -15871874255078525345955245062552 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20480 through 20607.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (20480 + i + 1) *
      refinedSplineSample (66559 - (20480 + i) + 1)) = -223732754430175679714060927635 := by
  have hc : boundaryPieceBlock 66559 20480 128 159 358 = -223732754430175679714060927635 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 20607. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66559 - (18560 + i) + 1)) = -16095607009508701025669305990187 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 18560 through 20607.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_144 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66559 - (18560 + i) + 1)) = -16095607009508701025669305990187 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
