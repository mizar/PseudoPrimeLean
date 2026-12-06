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
/-- Verify the signed convolution on indices 24704 through 24828.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66556 - (24704 + i) + 1)) = 32816218732981002453598259872490 := by
  have hc : boundaryPieceBlock 66556 24704 125 192 325 = 32816218732981002453598259872490 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24829 through 24831.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (24829 + i + 1) *
      refinedSplineSample (66556 - (24829 + i) + 1)) = 805477074469356391573616194752 := by
  have hc : boundaryPieceBlock 66556 24829 3 192 324 = 805477074469356391573616194752 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 24831. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66556 - (24704 + i) + 1)) = 33621695807450358845171876067242 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24832 through 24956.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (24832 + i + 1) *
      refinedSplineSample (66556 - (24832 + i) + 1)) = 34307393351102061155905568691068 := by
  have hc : boundaryPieceBlock 66556 24832 125 193 324 = 34307393351102061155905568691068 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 24956. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66556 - (24704 + i) + 1)) = 67929089158552420001077444758310 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24957 through 24959.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (24957 + i + 1) *
      refinedSplineSample (66556 - (24957 + i) + 1)) = 841279288905443161788766988706 := by
  have hc : boundaryPieceBlock 66556 24957 3 193 323 = 841279288905443161788766988706 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 24959. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66556 - (24704 + i) + 1)) = 68770368447457863162866211747016 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24960 through 25084.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (24960 + i + 1) *
      refinedSplineSample (66556 - (24960 + i) + 1)) = 35798914757345315360687660172489 := by
  have hc : boundaryPieceBlock 66556 24960 125 194 323 = 35798914757345315360687660172489 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25084. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66556 - (24704 + i) + 1)) = 104569283204803178523553871919505 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25085 through 25087.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (25085 + i + 1) *
      refinedSplineSample (66556 - (25085 + i) + 1)) = 877060287395434893756044049633 := by
  have hc : boundaryPieceBlock 66556 25085 3 194 322 = 877060287395434893756044049633 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25087. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66556 - (24704 + i) + 1)) = 105446343492198613417309915969138 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25088 through 25212.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (25088 + i + 1) *
      refinedSplineSample (66556 - (25088 + i) + 1)) = 37288383910310208965413532274104 := by
  have hc : boundaryPieceBlock 66556 25088 125 195 322 = 37288383910310208965413532274104 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25212. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66556 - (24704 + i) + 1)) = 142734727402508822382723448243242 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25213 through 25215.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (25213 + i + 1) *
      refinedSplineSample (66556 - (25213 + i) + 1)) = 912764785946773466347501725181 := by
  have hc : boundaryPieceBlock 66556 25213 3 195 321 = 912764785946773466347501725181 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25215. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66556 - (24704 + i) + 1)) = 143647492188455595849070949968423 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25216 through 25340.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (25216 + i + 1) *
      refinedSplineSample (66556 - (25216 + i) + 1)) = 38773598457027427332401422391531 := by
  have hc : boundaryPieceBlock 66556 25216 125 196 321 = 38773598457027427332401422391531 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25340. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66556 - (24704 + i) + 1)) = 182421090645483023181472372359954 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25341 through 25343.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (25341 + i + 1) *
      refinedSplineSample (66556 - (25341 + i) + 1)) = 948342330956341329870507146261 := by
  have hc : boundaryPieceBlock 66556 25341 3 196 320 = 948342330956341329870507146261 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25343. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66556 - (24704 + i) + 1)) = 183369432976439364511342879506215 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25344 through 25468.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (25344 + i + 1) *
      refinedSplineSample (66556 - (25344 + i) + 1)) = 40252542787191024925837705989111 := by
  have hc : boundaryPieceBlock 66556 25344 125 197 320 = 40252542787191024925837705989111 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25468. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66556 - (24704 + i) + 1)) = 223621975763630389437180585495326 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25469 through 25471.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (25469 + i + 1) *
      refinedSplineSample (66556 - (25469 + i) + 1)) = 983746604138695210302241302395 := by
  have hc : boundaryPieceBlock 66556 25469 3 197 319 = 983746604138695210302241302395 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25471. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66556 - (24704 + i) + 1)) = 224605722367769084647482826797721 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25472 through 25596.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (25472 + i + 1) *
      refinedSplineSample (66556 - (25472 + i) + 1)) = 41723384367457134512421947506260 := by
  have hc : boundaryPieceBlock 66556 25472 125 198 319 = 41723384367457134512421947506260 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25596. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66556 - (24704 + i) + 1)) = 266329106735226219159904774303981 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25597 through 25599.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (25597 + i + 1) *
      refinedSplineSample (66556 - (25597 + i) + 1)) = 1018935921131932459477016213651 := by
  have hc : boundaryPieceBlock 66556 25597 3 198 318 = 1018935921131932459477016213651 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25599. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66556 - (24704 + i) + 1)) = 267348042656358151619381790517632 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25600 through 25724.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (25600 + i + 1) *
      refinedSplineSample (66556 - (25600 + i) + 1)) = 43184465908061063208265668675999 := by
  have hc : boundaryPieceBlock 66556 25600 125 199 318 = 43184465908061063208265668675999 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25724. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66556 - (24704 + i) + 1)) = 310532508564419214827647459193631 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25725 through 25727.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (25725 + i + 1) *
      refinedSplineSample (66556 - (25725 + i) + 1)) = 1053872166434393761042836139050 := by
  have hc : boundaryPieceBlock 66556 25725 3 199 317 = 1053872166434393761042836139050 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25727. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66556 - (24704 + i) + 1)) = 311586380730853608588690295332681 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 24704 through 25727.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_384 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66556 - (24704 + i) + 1)) = 311586380730853608588690295332681 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
