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
/-- Verify the signed convolution on indices 46208 through 46332.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66556 - (46208 + i) + 1)) = -688351174117963446084163967131 := by
  have hc : boundaryPieceBlock 66556 46208 125 360 157 = -688351174117963446084163967131 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46333 through 46335.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (46333 + i + 1) *
      refinedSplineSample (66556 - (46333 + i) + 1)) = -18771692555517175577824155211 := by
  have hc : boundaryPieceBlock 66556 46333 3 360 156 = -18771692555517175577824155211 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46335. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66556 - (46208 + i) + 1)) = -707122866673480621661988122342 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46336 through 46460.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (46336 + i + 1) *
      refinedSplineSample (66556 - (46336 + i) + 1)) = -863827050585394382515958855086 := by
  have hc : boundaryPieceBlock 66556 46336 125 361 156 = -863827050585394382515958855086 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46460. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66556 - (46208 + i) + 1)) = -1570949917258875004177946977428 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46461 through 46463.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (46461 + i + 1) *
      refinedSplineSample (66556 - (46461 + i) + 1)) = -22545894028668319953074292751 := by
  have hc : boundaryPieceBlock 66556 46461 3 361 155 = -22545894028668319953074292751 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46463. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66556 - (46208 + i) + 1)) = -1593495811287543324131021270179 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46464 through 46588.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (46464 + i + 1) *
      refinedSplineSample (66556 - (46464 + i) + 1)) = -1003596309389610646829065423397 := by
  have hc : boundaryPieceBlock 66556 46464 125 362 155 = -1003596309389610646829065423397 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46588. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66556 - (46208 + i) + 1)) = -2597092120677153970960086693576 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46589 through 46591.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (46589 + i + 1) *
      refinedSplineSample (66556 - (46589 + i) + 1)) = -25489882194972824821815080225 := by
  have hc : boundaryPieceBlock 66556 46589 3 362 154 = -25489882194972824821815080225 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46591. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66556 - (46208 + i) + 1)) = -2622582002872126795781901773801 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46592 through 46716.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (46592 + i + 1) *
      refinedSplineSample (66556 - (46592 + i) + 1)) = -1109922090095317626582450215426 := by
  have hc : boundaryPieceBlock 66556 46592 125 363 154 = -1109922090095317626582450215426 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46716. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66556 - (46208 + i) + 1)) = -3732504092967444422364351989227 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46717 through 46719.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (46717 + i + 1) *
      refinedSplineSample (66556 - (46717 + i) + 1)) = -27659221742357026509036556641 := by
  have hc : boundaryPieceBlock 66556 46717 3 363 153 = -27659221742357026509036556641 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46719. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66556 - (46208 + i) + 1)) = -3760163314709801448873388545868 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46720 through 46844.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (46720 + i + 1) *
      refinedSplineSample (66556 - (46720 + i) + 1)) = -1185171010174961430793517693913 := by
  have hc : boundaryPieceBlock 66556 46720 125 364 153 = -1185171010174961430793517693913 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46844. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66556 - (46208 + i) + 1)) = -4945334324884762879666906239781 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46845 through 46847.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (46845 + i + 1) *
      refinedSplineSample (66556 - (46845 + i) + 1)) = -29111922978464378437284404320 := by
  have hc : boundaryPieceBlock 66556 46845 3 364 152 = -29111922978464378437284404320 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46847. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66556 - (46208 + i) + 1)) = -4974446247863227258104190644101 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46848 through 46972.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (46848 + i + 1) *
      refinedSplineSample (66556 - (46848 + i) + 1)) = -1231809105690704458949405785464 := by
  have hc : boundaryPieceBlock 66556 46848 125 365 152 = -1231809105690704458949405785464 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46972. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66556 - (46208 + i) + 1)) = -6206255353553931717053596429565 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46973 through 46975.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (46973 + i + 1) *
      refinedSplineSample (66556 - (46973 + i) + 1)) = -29908251717606286138363672821 := by
  have hc : boundaryPieceBlock 66556 46973 3 365 151 = -29908251717606286138363672821 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46975. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66556 - (46208 + i) + 1)) = -6236163605271538003191960102386 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46976 through 47100.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (46976 + i + 1) *
      refinedSplineSample (66556 - (46976 + i) + 1)) = -1252379087957336390886174386711 := by
  have hc : boundaryPieceBlock 66556 46976 125 366 151 = -1252379087957336390886174386711 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 47100. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66556 - (46208 + i) + 1)) = -7488542693228874394078134489097 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47101 through 47103.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (47101 + i + 1) *
      refinedSplineSample (66556 - (47101 + i) + 1)) = -30109853184022940727271813334 := by
  have hc : boundaryPieceBlock 66556 47101 3 366 150 = -30109853184022940727271813334 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 47103. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66556 - (46208 + i) + 1)) = -7518652546412897334805406302431 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47104 through 47228.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (47104 + i + 1) *
      refinedSplineSample (66556 - (47104 + i) + 1)) = -1249464264088866322510375337379 := by
  have hc : boundaryPieceBlock 66556 47104 125 367 150 = -1249464264088866322510375337379 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 47228. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66556 - (46208 + i) + 1)) = -8768116810501763657315781639810 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47229 through 47231.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (47229 + i + 1) *
      refinedSplineSample (66556 - (47229 + i) + 1)) = -29779009528130396046686643911 := by
  have hc : boundaryPieceBlock 66556 47229 3 367 149 = -29779009528130396046686643911 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 47231. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66556 - (46208 + i) + 1)) = -8797895820029894053362468283721 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 46208 through 47231.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_720 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66556 - (46208 + i) + 1)) = -8797895820029894053362468283721 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
