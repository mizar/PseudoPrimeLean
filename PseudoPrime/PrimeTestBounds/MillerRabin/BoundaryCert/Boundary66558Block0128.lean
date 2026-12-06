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
/-- Verify the signed convolution on indices 8320 through 8446.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66558 - (8320 + i) + 1)) = 167162696947592848251011386 := by
  have hc : boundaryPieceBlock 66558 8320 127 64 453 = 167162696947592848251011386 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8447 through 8447.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (8447 + i + 1) *
      refinedSplineSample (66558 - (8447 + i) + 1)) = 159243814488545513234130 := by
  have hc : boundaryPieceBlock 66558 8447 1 64 452 = 159243814488545513234130 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8447. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66558 - (8320 + i) + 1)) = 167321940762081393764245516 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8448 through 8574.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (8448 + i + 1) *
      refinedSplineSample (66558 - (8448 + i) + 1)) = -59049629078727012597101758 := by
  have hc : boundaryPieceBlock 66558 8448 127 65 452 = -59049629078727012597101758 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8574. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66558 - (8320 + i) + 1)) = 108272311683354381167143758 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8575 through 8575.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (8575 + i + 1) *
      refinedSplineSample (66558 - (8575 + i) + 1)) = -872059740006606115547682 := by
  have hc : boundaryPieceBlock 66558 8575 1 65 451 = -872059740006606115547682 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8575. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66558 - (8320 + i) + 1)) = 107400251943347775051596076 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8576 through 8702.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (8576 + i + 1) *
      refinedSplineSample (66558 - (8576 + i) + 1)) = -100338944055760720004825635 := by
  have hc : boundaryPieceBlock 66558 8576 127 66 451 = -100338944055760720004825635 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8702. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66558 - (8320 + i) + 1)) = 7061307887587055046770441 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8703 through 8703.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (8703 + i + 1) *
      refinedSplineSample (66558 - (8703 + i) + 1)) = -663861924367271059617678 := by
  have hc : boundaryPieceBlock 66558 8703 1 66 450 = -663861924367271059617678 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8703. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66558 - (8320 + i) + 1)) = 6397445963219783987152763 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8704 through 8830.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (8704 + i + 1) *
      refinedSplineSample (66558 - (8704 + i) + 1)) = -113392015759350623436921855 := by
  have hc : boundaryPieceBlock 66558 8704 127 67 450 = -113392015759350623436921855 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8830. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66558 - (8320 + i) + 1)) = -106994569796130839449769092 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8831 through 8831.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (8831 + i + 1) *
      refinedSplineSample (66558 - (8831 + i) + 1)) = -1206934283744486379032832 := by
  have hc : boundaryPieceBlock 66558 8831 1 67 449 = -1206934283744486379032832 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8831. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66558 - (8320 + i) + 1)) = -108201504079875325828801924 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8832 through 8958.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (8832 + i + 1) *
      refinedSplineSample (66558 - (8832 + i) + 1)) = -211538549404880746991974968 := by
  have hc : boundaryPieceBlock 66558 8832 127 68 449 = -211538549404880746991974968 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8958. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66558 - (8320 + i) + 1)) = -319740053484756072820776892 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8959 through 8959.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (8959 + i + 1) *
      refinedSplineSample (66558 - (8959 + i) + 1)) = -1983308929741903337125557 := by
  have hc : boundaryPieceBlock 66558 8959 1 68 448 = -1983308929741903337125557 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8959. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66558 - (8320 + i) + 1)) = -321723362414497976157902449 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8960 through 9086.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (8960 + i + 1) *
      refinedSplineSample (66558 - (8960 + i) + 1)) = -191192889250972329651357338 := by
  have hc : boundaryPieceBlock 66558 8960 127 69 448 = -191192889250972329651357338 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9086. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66558 - (8320 + i) + 1)) = -512916251665470305809259787 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9087 through 9087.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (9087 + i + 1) *
      refinedSplineSample (66558 - (9087 + i) + 1)) = -807997040865011854571580 := by
  have hc : boundaryPieceBlock 66558 9087 1 69 447 = -807997040865011854571580 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9087. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66558 - (8320 + i) + 1)) = -513724248706335317663831367 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9088 through 9214.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (9088 + i + 1) *
      refinedSplineSample (66558 - (9088 + i) + 1)) = 2178667907108409623710202 := by
  have hc : boundaryPieceBlock 66558 9088 127 70 447 = 2178667907108409623710202 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9214. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66558 - (8320 + i) + 1)) = -511545580799226908040121165 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9215 through 9215.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (9215 + i + 1) *
      refinedSplineSample (66558 - (9215 + i) + 1)) = 980191412727716409952675 := by
  have hc : boundaryPieceBlock 66558 9215 1 70 446 = 980191412727716409952675 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9215. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66558 - (8320 + i) + 1)) = -510565389386499191630168490 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9216 through 9342.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (9216 + i + 1) *
      refinedSplineSample (66558 - (9216 + i) + 1)) = 296329072052001425679329357 := by
  have hc : boundaryPieceBlock 66558 9216 127 71 446 = 296329072052001425679329357 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9342. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66558 - (8320 + i) + 1)) = -214236317334497765950839133 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9343 through 9343.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (9343 + i + 1) *
      refinedSplineSample (66558 - (9343 + i) + 1)) = 3822434410238853246936684 := by
  have hc : boundaryPieceBlock 66558 9343 1 71 445 = 3822434410238853246936684 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9343. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66558 - (8320 + i) + 1)) = -210413882924258912703902449 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 8320 through 9343.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_128 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66558 - (8320 + i) + 1)) = -210413882924258912703902449 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
