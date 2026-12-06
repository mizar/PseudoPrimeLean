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
/-- Verify the signed convolution on indices 3200 through 3324.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66556 - (3200 + i) + 1)) = 18312900907046068578560989 := by
  have hc : boundaryPieceBlock 66556 3200 125 24 493 = 18312900907046068578560989 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3325 through 3327.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (3325 + i + 1) *
      refinedSplineSample (66556 - (3325 + i) + 1)) = 198173895998543534256048 := by
  have hc : boundaryPieceBlock 66556 3325 3 24 492 = 198173895998543534256048 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3327. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66556 - (3200 + i) + 1)) = 18511074803044612112817037 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3328 through 3452.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (3328 + i + 1) *
      refinedSplineSample (66556 - (3328 + i) + 1)) = -2701116086499244529231633 := by
  have hc : boundaryPieceBlock 66556 3328 125 25 492 = -2701116086499244529231633 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3452. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66556 - (3200 + i) + 1)) = 15809958716545367583585404 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3453 through 3455.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (3453 + i + 1) *
      refinedSplineSample (66556 - (3453 + i) + 1)) = -340849020370038533183915 := by
  have hc : boundaryPieceBlock 66556 3453 3 25 491 = -340849020370038533183915 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3455. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66556 - (3200 + i) + 1)) = 15469109696175329050401489 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3456 through 3580.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (3456 + i + 1) *
      refinedSplineSample (66556 - (3456 + i) + 1)) = -26845244586381362173614431 := by
  have hc : boundaryPieceBlock 66556 3456 125 26 491 = -26845244586381362173614431 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3580. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66556 - (3200 + i) + 1)) = -11376134890206033123212942 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3581 through 3583.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (3581 + i + 1) *
      refinedSplineSample (66556 - (3581 + i) + 1)) = -959844670126885372508085 := by
  have hc : boundaryPieceBlock 66556 3581 3 26 490 = -959844670126885372508085 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3583. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66556 - (3200 + i) + 1)) = -12335979560332918495721027 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3584 through 3708.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (3584 + i + 1) *
      refinedSplineSample (66556 - (3584 + i) + 1)) = -54281088745941379016553054 := by
  have hc : boundaryPieceBlock 66556 3584 125 27 490 = -54281088745941379016553054 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3708. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66556 - (3200 + i) + 1)) = -66617068306274297512274081 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3709 through 3711.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (3709 + i + 1) *
      refinedSplineSample (66556 - (3709 + i) + 1)) = -1640611401699842139144270 := by
  have hc : boundaryPieceBlock 66556 3709 3 27 489 = -1640611401699842139144270 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3711. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66556 - (3200 + i) + 1)) = -68257679707974139651418351 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3712 through 3836.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (3712 + i + 1) *
      refinedSplineSample (66556 - (3712 + i) + 1)) = -80618203196217239823879429 := by
  have hc : boundaryPieceBlock 66556 3712 125 28 489 = -80618203196217239823879429 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3836. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66556 - (3200 + i) + 1)) = -148875882904191379475297780 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3837 through 3839.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (3837 + i + 1) *
      refinedSplineSample (66556 - (3837 + i) + 1)) = -2193844818454488962865772 := by
  have hc : boundaryPieceBlock 66556 3837 3 28 488 = -2193844818454488962865772 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3839. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66556 - (3200 + i) + 1)) = -151069727722645868438163552 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3840 through 3964.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (3840 + i + 1) *
      refinedSplineSample (66556 - (3840 + i) + 1)) = -97802612781027671698832490 := by
  have hc : boundaryPieceBlock 66556 3840 125 29 488 = -97802612781027671698832490 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3964. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66556 - (3200 + i) + 1)) = -248872340503673540136996042 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3965 through 3967.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (3965 + i + 1) *
      refinedSplineSample (66556 - (3965 + i) + 1)) = -2460632844765371889016139 := by
  have hc : boundaryPieceBlock 66556 3965 3 29 487 = -2460632844765371889016139 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3967. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66556 - (3200 + i) + 1)) = -251332973348438912026012181 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3968 through 4092.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (3968 + i + 1) *
      refinedSplineSample (66556 - (3968 + i) + 1)) = -105095849653259348220994469 := by
  have hc : boundaryPieceBlock 66556 3968 125 30 487 = -105095849653259348220994469 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 4092. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66556 - (3200 + i) + 1)) = -356428823001698260247006650 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4093 through 4095.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (4093 + i + 1) *
      refinedSplineSample (66556 - (4093 + i) + 1)) = -2553649625703418266469960 := by
  have hc : boundaryPieceBlock 66556 4093 3 30 486 = -2553649625703418266469960 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 4095. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66556 - (3200 + i) + 1)) = -358982472627401678513476610 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4096 through 4220.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (4096 + i + 1) *
      refinedSplineSample (66556 - (4096 + i) + 1)) = -105421955387819065561856390 := by
  have hc : boundaryPieceBlock 66556 4096 125 31 486 = -105421955387819065561856390 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 4220. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66556 - (3200 + i) + 1)) = -464404428015220744075333000 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4221 through 4223.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (4221 + i + 1) *
      refinedSplineSample (66556 - (4221 + i) + 1)) = -2461135388599696575480120 := by
  have hc : boundaryPieceBlock 66556 4221 3 31 485 = -2461135388599696575480120 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 4223. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66556 - (3200 + i) + 1)) = -466865563403820440650813120 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 3200 through 4223.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_48 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66556 - (3200 + i) + 1)) = -466865563403820440650813120 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
