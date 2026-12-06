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

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3200 through 3326.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66558 - (3200 + i) + 1)) = 18444551765537476101714993 := by
  have hc : boundaryPieceBlock 66558 3200 127 24 493 = 18444551765537476101714993 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3327 through 3327.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (3327 + i + 1) *
      refinedSplineSample (66558 - (3327 + i) + 1)) = 64715409115634625769328 := by
  have hc : boundaryPieceBlock 66558 3327 1 24 492 = 64715409115634625769328 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3327. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66558 - (3200 + i) + 1)) = 18509267174653110727484321 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3328 through 3454.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (3328 + i + 1) *
      refinedSplineSample (66558 - (3328 + i) + 1)) = -2926557631505500163101516 := by
  have hc : boundaryPieceBlock 66558 3328 127 25 492 = -2926557631505500163101516 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3454. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66558 - (3200 + i) + 1)) = 15582709543147610564382805 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3455 through 3455.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (3455 + i + 1) *
      refinedSplineSample (66558 - (3455 + i) + 1)) = -115110423828251210552050 := by
  have hc : boundaryPieceBlock 66558 3455 1 25 491 = -115110423828251210552050 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3455. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66558 - (3200 + i) + 1)) = 15467599119319359353830755 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3456 through 3582.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (3456 + i + 1) *
      refinedSplineSample (66558 - (3456 + i) + 1)) = -27480756960290570214524099 := by
  have hc : boundaryPieceBlock 66558 3456 127 26 491 = -27480756960290570214524099 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3582. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66558 - (3200 + i) + 1)) = -12013157840971210860693344 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3583 through 3583.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (3583 + i + 1) *
      refinedSplineSample (66558 - (3583 + i) + 1)) = -321617095684935297601940 := by
  have hc : boundaryPieceBlock 66558 3583 1 26 490 = -321617095684935297601940 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3583. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66558 - (3200 + i) + 1)) = -12334774936656146158295284 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3584 through 3710.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (3584 + i + 1) *
      refinedSplineSample (66558 - (3584 + i) + 1)) = -55367731620198292406692343 := by
  have hc : boundaryPieceBlock 66558 3584 127 27 490 = -55367731620198292406692343 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3710. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66558 - (3200 + i) + 1)) = -67702506556854438564987627 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3711 through 3711.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (3711 + i + 1) *
      refinedSplineSample (66558 - (3711 + i) + 1)) = -548507697883976979167940 := by
  have hc : boundaryPieceBlock 66558 3711 1 27 489 = -548507697883976979167940 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3711. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66558 - (3200 + i) + 1)) = -68251014254738415544155567 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3712 through 3838.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (3712 + i + 1) *
      refinedSplineSample (66558 - (3712 + i) + 1)) = -82071614103721525684126715 := by
  have hc : boundaryPieceBlock 66558 3712 127 28 489 = -82071614103721525684126715 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3838. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66558 - (3200 + i) + 1)) = -150322628358459941228282282 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3839 through 3839.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (3839 + i + 1) *
      refinedSplineSample (66558 - (3839 + i) + 1)) = -732347181151663019850724 := by
  have hc : boundaryPieceBlock 66558 3839 1 28 488 = -732347181151663019850724 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3839. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66558 - (3200 + i) + 1)) = -151054975539611604248133006 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3840 through 3966.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (3840 + i + 1) *
      refinedSplineSample (66558 - (3840 + i) + 1)) = -99432907817873480605155188 := by
  have hc : boundaryPieceBlock 66558 3840 127 29 488 = -99432907817873480605155188 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3966. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66558 - (3200 + i) + 1)) = -250487883357485084853288194 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3967 through 3967.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (3967 + i + 1) *
      refinedSplineSample (66558 - (3967 + i) + 1)) = -820546918507416238322357 := by
  have hc : boundaryPieceBlock 66558 3967 1 29 487 = -820546918507416238322357 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3967. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66558 - (3200 + i) + 1)) = -251308430275992501091610551 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3968 through 4094.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (3968 + i + 1) *
      refinedSplineSample (66558 - (3968 + i) + 1)) = -106787847870258585480206689 := by
  have hc : boundaryPieceBlock 66558 3968 127 30 487 = -106787847870258585480206689 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 4094. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66558 - (3200 + i) + 1)) = -358096278146251086571817240 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4095 through 4095.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (4095 + i + 1) *
      refinedSplineSample (66558 - (4095 + i) + 1)) = -851139221885102370547328 := by
  have hc : boundaryPieceBlock 66558 4095 1 30 486 = -851139221885102370547328 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 4095. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66558 - (3200 + i) + 1)) = -358947417368136188942364568 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4096 through 4222.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (4096 + i + 1) *
      refinedSplineSample (66558 - (4096 + i) + 1)) = -107052884816199158686416822 := by
  have hc : boundaryPieceBlock 66558 4096 127 31 486 = -107052884816199158686416822 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 4222. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66558 - (3200 + i) + 1)) = -466000302184335347628781390 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4223 through 4223.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (4223 + i + 1) *
      refinedSplineSample (66558 - (4223 + i) + 1)) = -819670946478551819771327 := by
  have hc : boundaryPieceBlock 66558 4223 1 31 485 = -819670946478551819771327 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 4223. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66558 - (3200 + i) + 1)) = -466819973130813899448552717 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 3200 through 4223.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_48 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66558 - (3200 + i) + 1)) = -466819973130813899448552717 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
