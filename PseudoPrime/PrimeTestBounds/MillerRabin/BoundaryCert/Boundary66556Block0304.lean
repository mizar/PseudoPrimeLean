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
/-- Verify the signed convolution on indices 19584 through 19708.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66556 - (19584 + i) + 1)) = -1231809105690704458949405785464 := by
  have hc : boundaryPieceBlock 66556 19584 125 152 365 = -1231809105690704458949405785464 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19709 through 19711.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (19709 + i + 1) *
      refinedSplineSample (66556 - (19709 + i) + 1)) = -29111922978464378437284404320 := by
  have hc : boundaryPieceBlock 66556 19709 3 152 364 = -29111922978464378437284404320 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 19711. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66556 - (19584 + i) + 1)) = -1260921028669168837386690189784 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19712 through 19836.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (19712 + i + 1) *
      refinedSplineSample (66556 - (19712 + i) + 1)) = -1185171010174961430793517693913 := by
  have hc : boundaryPieceBlock 66556 19712 125 153 364 = -1185171010174961430793517693913 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 19836. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66556 - (19584 + i) + 1)) = -2446092038844130268180207883697 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19837 through 19839.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (19837 + i + 1) *
      refinedSplineSample (66556 - (19837 + i) + 1)) = -27659221742357026509036556641 := by
  have hc : boundaryPieceBlock 66556 19837 3 153 363 = -27659221742357026509036556641 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 19839. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66556 - (19584 + i) + 1)) = -2473751260586487294689244440338 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19840 through 19964.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (19840 + i + 1) *
      refinedSplineSample (66556 - (19840 + i) + 1)) = -1109922090095317626582450215426 := by
  have hc : boundaryPieceBlock 66556 19840 125 154 363 = -1109922090095317626582450215426 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 19964. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66556 - (19584 + i) + 1)) = -3583673350681804921271694655764 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19965 through 19967.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (19965 + i + 1) *
      refinedSplineSample (66556 - (19965 + i) + 1)) = -25489882194972824821815080225 := by
  have hc : boundaryPieceBlock 66556 19965 3 154 362 = -25489882194972824821815080225 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 19967. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66556 - (19584 + i) + 1)) = -3609163232876777746093509735989 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19968 through 20092.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (19968 + i + 1) *
      refinedSplineSample (66556 - (19968 + i) + 1)) = -1003596309389610646829065423397 := by
  have hc : boundaryPieceBlock 66556 19968 125 155 362 = -1003596309389610646829065423397 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20092. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66556 - (19584 + i) + 1)) = -4612759542266388392922575159386 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20093 through 20095.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (20093 + i + 1) *
      refinedSplineSample (66556 - (20093 + i) + 1)) = -22545894028668319953074292751 := by
  have hc : boundaryPieceBlock 66556 20093 3 155 361 = -22545894028668319953074292751 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20095. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66556 - (19584 + i) + 1)) = -4635305436295056712875649452137 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20096 through 20220.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (20096 + i + 1) *
      refinedSplineSample (66556 - (20096 + i) + 1)) = -863827050585394382515958855086 := by
  have hc : boundaryPieceBlock 66556 20096 125 156 361 = -863827050585394382515958855086 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20220. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66556 - (19584 + i) + 1)) = -5499132486880451095391608307223 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20221 through 20223.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (20221 + i + 1) *
      refinedSplineSample (66556 - (20221 + i) + 1)) = -18771692555517175577824155211 := by
  have hc : boundaryPieceBlock 66556 20221 3 156 360 = -18771692555517175577824155211 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20223. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66556 - (19584 + i) + 1)) = -5517904179435968270969432462434 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20224 through 20348.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (20224 + i + 1) *
      refinedSplineSample (66556 - (20224 + i) + 1)) = -688351174117963446084163967131 := by
  have hc : boundaryPieceBlock 66556 20224 125 157 360 = -688351174117963446084163967131 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20348. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66556 - (19584 + i) + 1)) = -6206255353553931717053596429565 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20349 through 20351.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (20349 + i + 1) *
      refinedSplineSample (66556 - (20349 + i) + 1)) = -14114250852275680624746891510 := by
  have hc : boundaryPieceBlock 66556 20349 3 157 359 = -14114250852275680624746891510 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20351. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66556 - (19584 + i) + 1)) = -6220369604406207397678343321075 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20352 through 20476.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (20352 + i + 1) *
      refinedSplineSample (66556 - (20352 + i) + 1)) = -475018227574537234585634339475 := by
  have hc : boundaryPieceBlock 66556 20352 125 158 359 = -475018227574537234585634339475 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20476. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66556 - (19584 + i) + 1)) = -6695387831980744632263977660550 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20477 through 20479.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (20477 + i + 1) *
      refinedSplineSample (66556 - (20477 + i) + 1)) = -8523458215123930015111008863 := by
  have hc : boundaryPieceBlock 66556 20477 3 158 358 = -8523458215123930015111008863 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20479. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66556 - (19584 + i) + 1)) = -6703911290195868562279088669413 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20480 through 20604.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (20480 + i + 1) *
      refinedSplineSample (66556 - (20480 + i) + 1)) = -221812991719632214857947722189 := by
  have hc : boundaryPieceBlock 66556 20480 125 159 358 = -221812991719632214857947722189 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20604. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66556 - (19584 + i) + 1)) = -6925724281915500777137036391602 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20605 through 20607.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (20605 + i + 1) *
      refinedSplineSample (66556 - (20605 + i) + 1)) = -1952730718465865960672406506 := by
  have hc : boundaryPieceBlock 66556 20605 3 159 357 = -1952730718465865960672406506 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20607. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66556 - (19584 + i) + 1)) = -6927677012633966643097708798108 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 19584 through 20607.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_304 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66556 - (19584 + i) + 1)) = -6927677012633966643097708798108 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
