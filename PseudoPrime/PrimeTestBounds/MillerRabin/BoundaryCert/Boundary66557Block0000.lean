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

-- Reduction traverses 254 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 0 through 253.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 254, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66557 - (0 + i) + 1)) = -268894639777291652604130930 := by
  have hc : boundaryPieceBlock 66557 0 254 0 517 = -268894639777291652604130930 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 254 through 255.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (254 + i + 1) *
      refinedSplineSample (66557 - (254 + i) + 1)) = 744107126362940998454751 := by
  have hc : boundaryPieceBlock 66557 254 2 0 516 = 744107126362940998454751 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 255. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66557 - (0 + i) + 1)) = -268150532650928711605676179 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 256 through 381.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (256 + i + 1) *
      refinedSplineSample (66557 - (256 + i) + 1)) = 76289002113616799446064558 := by
  have hc : boundaryPieceBlock 66557 256 126 1 516 = 76289002113616799446064558 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 381. -/
private theorem through2 : (∑ i ∈ Finset.range 382, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66557 - (0 + i) + 1)) = -191861530537311912159611621 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 382 through 383.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (382 + i + 1) *
      refinedSplineSample (66557 - (382 + i) + 1)) = 1339856001190497314615373 := by
  have hc : boundaryPieceBlock 66557 382 2 1 515 = 1339856001190497314615373 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 383. -/
private theorem through3 : (∑ i ∈ Finset.range 384, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66557 - (0 + i) + 1)) = -190521674536121414844996248 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 384 through 509.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (384 + i + 1) *
      refinedSplineSample (66557 - (384 + i) + 1)) = 104296644269009371632770065 := by
  have hc : boundaryPieceBlock 66557 384 126 2 515 = 104296644269009371632770065 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 509. -/
private theorem through4 : (∑ i ∈ Finset.range 510, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66557 - (0 + i) + 1)) = -86225030267112043212226183 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 510 through 511.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (510 + i + 1) *
      refinedSplineSample (66557 - (510 + i) + 1)) = 1922692589499980897942963 := by
  have hc : boundaryPieceBlock 66557 510 2 2 514 = 1922692589499980897942963 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 511. -/
private theorem through5 : (∑ i ∈ Finset.range 512, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66557 - (0 + i) + 1)) = -84302337677612062314283220 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 512 through 637.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (512 + i + 1) *
      refinedSplineSample (66557 - (512 + i) + 1)) = 121261510592254740471471240 := by
  have hc : boundaryPieceBlock 66557 512 126 3 514 = 121261510592254740471471240 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 637. -/
private theorem through6 : (∑ i ∈ Finset.range 638, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66557 - (0 + i) + 1)) = 36959172914642678157188020 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 638 through 639.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (638 + i + 1) *
      refinedSplineSample (66557 - (638 + i) + 1)) = 1830436967196709852734946 := by
  have hc : boundaryPieceBlock 66557 638 2 3 513 = 1830436967196709852734946 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 639. -/
private theorem through7 : (∑ i ∈ Finset.range 640, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66557 - (0 + i) + 1)) = 38789609881839388009922966 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 640 through 765.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (640 + i + 1) *
      refinedSplineSample (66557 - (640 + i) + 1)) = 100225425359352562679736162 := by
  have hc : boundaryPieceBlock 66557 640 126 4 513 = 100225425359352562679736162 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 765. -/
private theorem through8 : (∑ i ∈ Finset.range 766, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66557 - (0 + i) + 1)) = 139015035241191950689659128 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 766 through 767.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (766 + i + 1) *
      refinedSplineSample (66557 - (766 + i) + 1)) = 1300487299030545040241142 := by
  have hc : boundaryPieceBlock 66557 766 2 4 512 = 1300487299030545040241142 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 767. -/
private theorem through9 : (∑ i ∈ Finset.range 768, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66557 - (0 + i) + 1)) = 140315522540222495729900270 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 768 through 893.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (768 + i + 1) *
      refinedSplineSample (66557 - (768 + i) + 1)) = 60673676150941069730763769 := by
  have hc : boundaryPieceBlock 66557 768 126 5 512 = 60673676150941069730763769 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 893. -/
private theorem through10 : (∑ i ∈ Finset.range 894, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66557 - (0 + i) + 1)) = 200989198691163565460664039 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 894 through 895.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (894 + i + 1) *
      refinedSplineSample (66557 - (894 + i) + 1)) = 609644271799171231503212 := by
  have hc : boundaryPieceBlock 66557 894 2 5 511 = 609644271799171231503212 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 895. -/
private theorem through11 : (∑ i ∈ Finset.range 896, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66557 - (0 + i) + 1)) = 201598842962962736692167251 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 896 through 1021.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (896 + i + 1) *
      refinedSplineSample (66557 - (896 + i) + 1)) = 15494551557354610689811088 := by
  have hc : boundaryPieceBlock 66557 896 126 6 511 = 15494551557354610689811088 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 1021. -/
private theorem through12 : (∑ i ∈ Finset.range 1022, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66557 - (0 + i) + 1)) = 217093394520317347381978339 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1022 through 1023.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (1022 + i + 1) *
      refinedSplineSample (66557 - (1022 + i) + 1)) = -111299923157532040282754 := by
  have hc : boundaryPieceBlock 66557 1022 2 6 510 = -111299923157532040282754 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 1023. -/
private theorem through13 : (∑ i ∈ Finset.range 1024, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66557 - (0 + i) + 1)) = 216982094597159815341695585 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1024 through 1149.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (1024 + i + 1) *
      refinedSplineSample (66557 - (1024 + i) + 1)) = -27131867504437859803994253 := by
  have hc : boundaryPieceBlock 66557 1024 126 7 510 = -27131867504437859803994253 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 1149. -/
private theorem through14 : (∑ i ∈ Finset.range 1150, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66557 - (0 + i) + 1)) = 189850227092721955537701332 := by
  rw [show (1150 : ℕ) = 1024 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1150 through 1151.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (1150 + i + 1) *
      refinedSplineSample (66557 - (1150 + i) + 1)) = -724194850274859207129557 := by
  have hc : boundaryPieceBlock 66557 1150 2 7 509 = -724194850274859207129557 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 1151. -/
private theorem through15 : (∑ i ∈ Finset.range 1152, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66557 - (0 + i) + 1)) = 189126032242447096330571775 := by
  rw [show (1152 : ℕ) = 1150 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 0 through 1151.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_0 :
    (∑ i ∈ Finset.range 1152, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66557 - (0 + i) + 1)) = 189126032242447096330571775 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
