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
/-- Verify the signed convolution on indices 16512 through 16639.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66559 - (16512 + i) + 1)) = 225321889843567431102820242361 := by
  have hc : boundaryPieceBlock 66559 16512 128 128 389 = 225321889843567431102820242361 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16640 through 16767.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (16640 + i + 1) *
      refinedSplineSample (66559 - (16640 + i) + 1)) = 210920498176710192820617713617 := by
  have hc : boundaryPieceBlock 66559 16640 128 129 388 = 210920498176710192820617713617 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 16767. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66559 - (16512 + i) + 1)) = 436242388020277623923437955978 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16768 through 16895.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (16768 + i + 1) *
      refinedSplineSample (66559 - (16768 + i) + 1)) = 188016586296240540758622789490 := by
  have hc : boundaryPieceBlock 66559 16768 128 130 387 = 188016586296240540758622789490 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 16895. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66559 - (16512 + i) + 1)) = 624258974316518164682060745468 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16896 through 17023.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (16896 + i + 1) *
      refinedSplineSample (66559 - (16896 + i) + 1)) = 156186140423683268894967422878 := by
  have hc : boundaryPieceBlock 66559 16896 128 131 386 = 156186140423683268894967422878 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17023. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66559 - (16512 + i) + 1)) = 780445114740201433577028168346 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17024 through 17151.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (17024 + i + 1) *
      refinedSplineSample (66559 - (17024 + i) + 1)) = 115258161864420570750398361525 := by
  have hc : boundaryPieceBlock 66559 17024 128 132 385 = 115258161864420570750398361525 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17151. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66559 - (16512 + i) + 1)) = 895703276604622004327426529871 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17152 through 17279.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (17152 + i + 1) *
      refinedSplineSample (66559 - (17152 + i) + 1)) = 65147985907278859019357429448 := by
  have hc : boundaryPieceBlock 66559 17152 128 133 384 = 65147985907278859019357429448 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17279. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66559 - (16512 + i) + 1)) = 960851262511900863346783959319 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17280 through 17407.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (17280 + i + 1) *
      refinedSplineSample (66559 - (17280 + i) + 1)) = 5955364582123944034521407535 := by
  have hc : boundaryPieceBlock 66559 17280 128 134 383 = 5955364582123944034521407535 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17407. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66559 - (16512 + i) + 1)) = 966806627094024807381305366854 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17408 through 17535.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (17408 + i + 1) *
      refinedSplineSample (66559 - (17408 + i) + 1)) = -61951270950191044693595471035 := by
  have hc : boundaryPieceBlock 66559 17408 128 135 382 = -61951270950191044693595471035 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17535. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66559 - (16512 + i) + 1)) = 904855356143833762687709895819 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17536 through 17663.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66559 - (17536 + i) + 1)) = -138023466038133268551871147397 := by
  have hc : boundaryPieceBlock 66559 17536 128 136 381 = -138023466038133268551871147397 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17663. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66559 - (16512 + i) + 1)) = 766831890105700494135838748422 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17664 through 17791.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (17664 + i + 1) *
      refinedSplineSample (66559 - (17664 + i) + 1)) = -221508719164203851476253936801 := by
  have hc : boundaryPieceBlock 66559 17664 128 137 380 = -221508719164203851476253936801 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17791. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66559 - (16512 + i) + 1)) = 545323170941496642659584811621 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17792 through 17919.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (17792 + i + 1) *
      refinedSplineSample (66559 - (17792 + i) + 1)) = -311432506857833893971587092507 := by
  have hc : boundaryPieceBlock 66559 17792 128 138 379 = -311432506857833893971587092507 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17919. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66559 - (16512 + i) + 1)) = 233890664083662748687997719114 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17920 through 18047.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (17920 + i + 1) *
      refinedSplineSample (66559 - (17920 + i) + 1)) = -406633223573650359265276545567 := by
  have hc : boundaryPieceBlock 66559 17920 128 139 378 = -406633223573650359265276545567 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 18047. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66559 - (16512 + i) + 1)) = -172742559489987610577278826453 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18048 through 18175.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (18048 + i + 1) *
      refinedSplineSample (66559 - (18048 + i) + 1)) = -505753448521922073106655331456 := by
  have hc : boundaryPieceBlock 66559 18048 128 140 377 = -505753448521922073106655331456 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 18175. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66559 - (16512 + i) + 1)) = -678496008011909683683934157909 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18176 through 18303.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (18176 + i + 1) *
      refinedSplineSample (66559 - (18176 + i) + 1)) = -607216750916793486911856467462 := by
  have hc : boundaryPieceBlock 66559 18176 128 141 376 = -607216750916793486911856467462 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 18303. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66559 - (16512 + i) + 1)) = -1285712758928703170595790625371 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18304 through 18431.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (18304 + i + 1) *
      refinedSplineSample (66559 - (18304 + i) + 1)) = -709232071654893402397859637591 := by
  have hc : boundaryPieceBlock 66559 18304 128 142 375 = -709232071654893402397859637591 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 18431. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66559 - (16512 + i) + 1)) = -1994944830583596572993650262962 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18432 through 18559.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (18432 + i + 1) *
      refinedSplineSample (66559 - (18432 + i) + 1)) = -809825839483791662415452003974 := by
  have hc : boundaryPieceBlock 66559 18432 128 143 374 = -809825839483791662415452003974 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 18559. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66559 - (16512 + i) + 1)) = -2804770670067388235409102266936 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 16512 through 18559.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_128 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66559 - (16512 + i) + 1)) = -2804770670067388235409102266936 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
