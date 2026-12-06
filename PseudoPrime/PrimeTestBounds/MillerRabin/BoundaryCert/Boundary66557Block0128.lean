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
/-- Verify the signed convolution on indices 8320 through 8445.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66557 - (8320 + i) + 1)) = 166995528228094281466054900 := by
  have hc : boundaryPieceBlock 66557 8320 126 64 453 = 166995528228094281466054900 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8446 through 8447.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (8446 + i + 1) *
      refinedSplineSample (66557 - (8446 + i) + 1)) = 334582549162500359876686 := by
  have hc : boundaryPieceBlock 66557 8446 2 64 452 = 334582549162500359876686 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8447. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66557 - (8320 + i) + 1)) = 167330110777256781825931586 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8448 through 8573.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (8448 + i + 1) *
      refinedSplineSample (66557 - (8448 + i) + 1)) = -58183541075640859204735709 := by
  have hc : boundaryPieceBlock 66557 8448 126 65 452 = -58183541075640859204735709 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8573. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66557 - (8320 + i) + 1)) = 109146569701615922621195877 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8574 through 8575.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (8574 + i + 1) *
      refinedSplineSample (66557 - (8574 + i) + 1)) = -1741073712205367525300550 := by
  have hc : boundaryPieceBlock 66557 8574 2 65 451 = -1741073712205367525300550 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8575. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66557 - (8320 + i) + 1)) = 107405495989410555095895327 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8576 through 8701.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (8576 + i + 1) *
      refinedSplineSample (66557 - (8576 + i) + 1)) = -99678590578374186477719021 := by
  have hc : boundaryPieceBlock 66557 8576 126 66 451 = -99678590578374186477719021 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8701. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66557 - (8320 + i) + 1)) = 7726905411036368618176306 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8702 through 8703.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (8702 + i + 1) *
      refinedSplineSample (66557 - (8702 + i) + 1)) = -1329147281913048343837863 := by
  have hc : boundaryPieceBlock 66557 8702 2 66 450 = -1329147281913048343837863 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8703. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66557 - (8320 + i) + 1)) = 6397758129123320274338443 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8704 through 8829.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (8704 + i + 1) *
      refinedSplineSample (66557 - (8704 + i) + 1)) = -112196403049924725322167450 := by
  have hc : boundaryPieceBlock 66557 8704 126 67 450 = -112196403049924725322167450 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8829. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66557 - (8320 + i) + 1)) = -105798644920801405047829007 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8830 through 8831.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (8830 + i + 1) *
      refinedSplineSample (66557 - (8830 + i) + 1)) = -2408142683280532540413741 := by
  have hc : boundaryPieceBlock 66557 8830 2 67 449 = -2408142683280532540413741 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8831. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66557 - (8320 + i) + 1)) = -108206787604081937588242748 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8832 through 8957.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (8832 + i + 1) *
      refinedSplineSample (66557 - (8832 + i) + 1)) = -209566875244446294473016270 := by
  have hc : boundaryPieceBlock 66557 8832 126 68 449 = -209566875244446294473016270 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8957. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66557 - (8320 + i) + 1)) = -317773662848528232061259018 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8958 through 8959.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (8958 + i + 1) *
      refinedSplineSample (66557 - (8958 + i) + 1)) = -3965409327404291602400035 := by
  have hc : boundaryPieceBlock 66557 8958 2 68 448 = -3965409327404291602400035 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8959. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66557 - (8320 + i) + 1)) = -321739072175932523663659053 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8960 through 9085.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (8960 + i + 1) *
      refinedSplineSample (66557 - (8960 + i) + 1)) = -190380833919399879518939521 := by
  have hc : boundaryPieceBlock 66557 8960 126 69 448 = -190380833919399879518939521 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9085. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66557 - (8320 + i) + 1)) = -512119906095332403182598574 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9086 through 9087.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (9086 + i + 1) *
      refinedSplineSample (66557 - (9086 + i) + 1)) = -1629427885216145952332328 := by
  have hc : boundaryPieceBlock 66557 9086 2 69 447 = -1629427885216145952332328 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9087. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66557 - (8320 + i) + 1)) = -513749333980548549134930902 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9088 through 9213.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (9088 + i + 1) *
      refinedSplineSample (66557 - (9088 + i) + 1)) = 1215991237313720575179399 := by
  have hc : boundaryPieceBlock 66557 9088 126 70 447 = 1215991237313720575179399 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9213. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66557 - (8320 + i) + 1)) = -512533342743234828559751503 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9214 through 9215.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (9214 + i + 1) *
      refinedSplineSample (66557 - (9214 + i) + 1)) = 1943022315183059033872895 := by
  have hc : boundaryPieceBlock 66557 9214 2 70 446 = 1943022315183059033872895 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9215. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66557 - (8320 + i) + 1)) = -510590320428051769525878608 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9216 through 9341.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (9216 + i + 1) *
      refinedSplineSample (66557 - (9216 + i) + 1)) = 292545932112782573690282585 := by
  have hc : boundaryPieceBlock 66557 9216 126 71 446 = 292545932112782573690282585 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9341. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66557 - (8320 + i) + 1)) = -218044388315269195835596023 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9342 through 9343.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (9342 + i + 1) *
      refinedSplineSample (66557 - (9342 + i) + 1)) = 7620230409348056415284322 := by
  have hc : boundaryPieceBlock 66557 9342 2 71 445 = 7620230409348056415284322 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9343. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66557 - (8320 + i) + 1)) = -210424157905921139420311701 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 8320 through 9343.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_128 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66557 - (8320 + i) + 1)) = -210424157905921139420311701 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
