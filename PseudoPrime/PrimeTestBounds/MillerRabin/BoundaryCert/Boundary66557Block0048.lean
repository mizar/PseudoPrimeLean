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
/-- Verify the signed convolution on indices 3200 through 3325.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66557 - (3200 + i) + 1)) = 18379397146499960905680527 := by
  have hc : boundaryPieceBlock 66557 3200 126 24 493 = 18379397146499960905680527 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3326 through 3327.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (3326 + i + 1) *
      refinedSplineSample (66557 - (3326 + i) + 1)) = 130773820283574072502212 := by
  have hc : boundaryPieceBlock 66557 3326 2 24 492 = 130773820283574072502212 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3327. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66557 - (3200 + i) + 1)) = 18510170966783534978182739 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3328 through 3453.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (3328 + i + 1) *
      refinedSplineSample (66557 - (3328 + i) + 1)) = -2813090282791294526817208 := by
  have hc : boundaryPieceBlock 66557 3328 126 25 492 = -2813090282791294526817208 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3453. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66557 - (3200 + i) + 1)) = 15697080683992240451365531 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3454 through 3455.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (3454 + i + 1) *
      refinedSplineSample (66557 - (3454 + i) + 1)) = -228726294684776164426488 := by
  have hc : boundaryPieceBlock 66557 3454 2 25 491 = -228726294684776164426488 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3455. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66557 - (3200 + i) + 1)) = 15468354389307464286939043 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3456 through 3581.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (3456 + i + 1) *
      refinedSplineSample (66557 - (3456 + i) + 1)) = -27162166636220889285607412 := by
  have hc : boundaryPieceBlock 66557 3456 126 26 491 = -27162166636220889285607412 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3581. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66557 - (3200 + i) + 1)) = -11693812246913424998668369 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3582 through 3583.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (3582 + i + 1) *
      refinedSplineSample (66557 - (3582 + i) + 1)) = -641564986871914710934791 := by
  have hc : boundaryPieceBlock 66557 3582 2 26 490 = -641564986871914710934791 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3583. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66557 - (3200 + i) + 1)) = -12335377233785339709603160 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3584 through 3709.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (3584 + i + 1) *
      refinedSplineSample (66557 - (3584 + i) + 1)) = -54823590556397779839656545 := by
  have hc : boundaryPieceBlock 66557 3584 126 27 490 = -54823590556397779839656545 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3709. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66557 - (3200 + i) + 1)) = -67158967790183119549259705 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3710 through 3711.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (3710 + i + 1) *
      refinedSplineSample (66557 - (3710 + i) + 1)) = -1095379109777325307577949 := by
  have hc : boundaryPieceBlock 66557 3710 2 27 489 = -1095379109777325307577949 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3711. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66557 - (3200 + i) + 1)) = -68254346899960444856837654 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3712 through 3837.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (3712 + i + 1) *
      refinedSplineSample (66557 - (3712 + i) + 1)) = -81344373777176717235553792 := by
  have hc : boundaryPieceBlock 66557 3712 126 28 489 = -81344373777176717235553792 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3837. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66557 - (3200 + i) + 1)) = -149598720677137162092391446 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3838 through 3839.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (3838 + i + 1) *
      refinedSplineSample (66557 - (3838 + i) + 1)) = -1463630773840422194932479 := by
  have hc : boundaryPieceBlock 66557 3838 2 28 488 = -1463630773840422194932479 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3839. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66557 - (3200 + i) + 1)) = -151062351450977584287323925 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3840 through 3965.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (3840 + i + 1) *
      refinedSplineSample (66557 - (3840 + i) + 1)) = -98617590996533613941646285 := by
  have hc : boundaryPieceBlock 66557 3840 126 29 488 = -98617590996533613941646285 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3965. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66557 - (3200 + i) + 1)) = -249679942447511198228970210 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3966 through 3967.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (3966 + i + 1) *
      refinedSplineSample (66557 - (3966 + i) + 1)) = -1640759065001161854268471 := by
  have hc : boundaryPieceBlock 66557 3966 2 29 487 = -1640759065001161854268471 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 3967. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66557 - (3200 + i) + 1)) = -251320701512512360083238681 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3968 through 4093.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (3968 + i + 1) *
      refinedSplineSample (66557 - (3968 + i) + 1)) = -105941886031523245241190107 := by
  have hc : boundaryPieceBlock 66557 3968 126 30 487 = -105941886031523245241190107 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 4093. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66557 - (3200 + i) + 1)) = -357262587544035605324428788 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4094 through 4095.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (4094 + i + 1) *
      refinedSplineSample (66557 - (4094 + i) + 1)) = -1702357025672992287911952 := by
  have hc : boundaryPieceBlock 66557 4094 2 30 486 = -1702357025672992287911952 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 4095. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66557 - (3200 + i) + 1)) = -358964944569708597612340740 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4096 through 4221.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (4096 + i + 1) *
      refinedSplineSample (66557 - (4096 + i) + 1)) = -106237771368734789622168575 := by
  have hc : boundaryPieceBlock 66557 4096 126 31 486 = -106237771368734789622168575 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 4221. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66557 - (3200 + i) + 1)) = -465202715938443387234509315 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4222 through 4223.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (4222 + i + 1) *
      refinedSplineSample (66557 - (4222 + i) + 1)) = -1640051772181372886308748 := by
  have hc : boundaryPieceBlock 66557 4222 2 31 485 = -1640051772181372886308748 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 3200 through 4223. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66557 - (3200 + i) + 1)) = -466842767710624760120818063 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 3200 through 4223.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_48 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66557 - (3200 + i) + 1)) = -466842767710624760120818063 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
