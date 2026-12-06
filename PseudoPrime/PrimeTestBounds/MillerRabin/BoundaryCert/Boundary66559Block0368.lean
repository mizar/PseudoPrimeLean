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
/-- Verify the signed convolution on indices 47232 through 47359.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66559 - (47232 + i) + 1)) = -1255260378508783110354031531059 := by
  have hc : boundaryPieceBlock 66559 47232 128 368 149 = -1255260378508783110354031531059 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47360 through 47487.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (47360 + i + 1) *
      refinedSplineSample (66559 - (47360 + i) + 1)) = -1212413134081348229907475707169 := by
  have hc : boundaryPieceBlock 66559 47360 128 369 148 = -1212413134081348229907475707169 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47487. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66559 - (47232 + i) + 1)) = -2467673512590131340261507238228 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47488 through 47615.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (47488 + i + 1) *
      refinedSplineSample (66559 - (47488 + i) + 1)) = -1153516781680169044834833057169 := by
  have hc : boundaryPieceBlock 66559 47488 128 370 147 = -1153516781680169044834833057169 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47615. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66559 - (47232 + i) + 1)) = -3621190294270300385096340295397 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47616 through 47743.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (47616 + i + 1) *
      refinedSplineSample (66559 - (47616 + i) + 1)) = -1081232903138114328295479312863 := by
  have hc : boundaryPieceBlock 66559 47616 128 371 146 = -1081232903138114328295479312863 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47743. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66559 - (47232 + i) + 1)) = -4702423197408414713391819608260 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47744 through 47871.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (47744 + i + 1) *
      refinedSplineSample (66559 - (47744 + i) + 1)) = -998177353099070983643843634901 := by
  have hc : boundaryPieceBlock 66559 47744 128 372 145 = -998177353099070983643843634901 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47871. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66559 - (47232 + i) + 1)) = -5700600550507485697035663243161 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47872 through 47999.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (47872 + i + 1) *
      refinedSplineSample (66559 - (47872 + i) + 1)) = -906895940566964025289822119043 := by
  have hc : boundaryPieceBlock 66559 47872 128 373 144 = -906895940566964025289822119043 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47999. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66559 - (47232 + i) + 1)) = -6607496491074449722325485362204 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48000 through 48127.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (48000 + i + 1) *
      refinedSplineSample (66559 - (48000 + i) + 1)) = -809825839483791662415452003974 := by
  have hc : boundaryPieceBlock 66559 48000 128 374 143 = -809825839483791662415452003974 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 48127. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66559 - (47232 + i) + 1)) = -7417322330558241384740937366178 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48128 through 48255.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (48128 + i + 1) *
      refinedSplineSample (66559 - (48128 + i) + 1)) = -709232071654893402397859637591 := by
  have hc : boundaryPieceBlock 66559 48128 128 375 142 = -709232071654893402397859637591 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 48255. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66559 - (47232 + i) + 1)) = -8126554402213134787138797003769 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48256 through 48383.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66559 - (48256 + i) + 1)) = -607216750916793486911856467462 := by
  have hc : boundaryPieceBlock 66559 48256 128 376 141 = -607216750916793486911856467462 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 48383. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66559 - (47232 + i) + 1)) = -8733771153129928274050653471231 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48384 through 48511.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (48384 + i + 1) *
      refinedSplineSample (66559 - (48384 + i) + 1)) = -505753448521922073106655331456 := by
  have hc : boundaryPieceBlock 66559 48384 128 377 140 = -505753448521922073106655331456 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 48511. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66559 - (47232 + i) + 1)) = -9239524601651850347157308802687 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48512 through 48639.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (48512 + i + 1) *
      refinedSplineSample (66559 - (48512 + i) + 1)) = -406633223573650359265276545567 := by
  have hc : boundaryPieceBlock 66559 48512 128 378 139 = -406633223573650359265276545567 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 48639. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66559 - (47232 + i) + 1)) = -9646157825225500706422585348254 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48640 through 48767.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (48640 + i + 1) *
      refinedSplineSample (66559 - (48640 + i) + 1)) = -311432506857833893971587092507 := by
  have hc : boundaryPieceBlock 66559 48640 128 379 138 = -311432506857833893971587092507 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 48767. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66559 - (47232 + i) + 1)) = -9957590332083334600394172440761 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48768 through 48895.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (48768 + i + 1) *
      refinedSplineSample (66559 - (48768 + i) + 1)) = -221508719164203851476253936801 := by
  have hc : boundaryPieceBlock 66559 48768 128 380 137 = -221508719164203851476253936801 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 48895. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66559 - (47232 + i) + 1)) = -10179099051247538451870426377562 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48896 through 49023.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (48896 + i + 1) *
      refinedSplineSample (66559 - (48896 + i) + 1)) = -138023466038133268551871147397 := by
  have hc : boundaryPieceBlock 66559 48896 128 381 136 = -138023466038133268551871147397 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 49023. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66559 - (47232 + i) + 1)) = -10317122517285671720422297524959 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49024 through 49151.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (49024 + i + 1) *
      refinedSplineSample (66559 - (49024 + i) + 1)) = -61951270950191044693595471035 := by
  have hc : boundaryPieceBlock 66559 49024 128 382 135 = -61951270950191044693595471035 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 49151. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66559 - (47232 + i) + 1)) = -10379073788235862765115892995994 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49152 through 49279.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (49152 + i + 1) *
      refinedSplineSample (66559 - (49152 + i) + 1)) = 5955364582123944034521407535 := by
  have hc : boundaryPieceBlock 66559 49152 128 383 134 = 5955364582123944034521407535 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 49279. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66559 - (47232 + i) + 1)) = -10373118423653738821081371588459 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 47232 through 49279.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_368 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66559 - (47232 + i) + 1)) = -10373118423653738821081371588459 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
