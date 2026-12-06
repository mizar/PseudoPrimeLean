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

-- Reduction traverses 255 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 0 through 254.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 255, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66558 - (0 + i) + 1)) = -268518144903630051883439816 := by
  have hc : boundaryPieceBlock 66558 0 255 0 517 = -268518144903630051883439816 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 255 through 255.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (255 + i + 1) *
      refinedSplineSample (66558 - (255 + i) + 1)) = 380705784742294296181911 := by
  have hc : boundaryPieceBlock 66558 255 1 0 516 = 380705784742294296181911 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 255. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66558 - (0 + i) + 1)) = -268137439118887757587257905 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 256 through 382.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (256 + i + 1) *
      refinedSplineSample (66558 - (256 + i) + 1)) = 76955273755593526441969131 := by
  have hc : boundaryPieceBlock 66558 256 127 1 516 = 76955273755593526441969131 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 382. -/
private theorem through2 : (∑ i ∈ Finset.range 383, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66558 - (0 + i) + 1)) = -191182165363294231145288774 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 383 through 383.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (383 + i + 1) *
      refinedSplineSample (66558 - (383 + i) + 1)) = 669792535230936803201954 := by
  have hc : boundaryPieceBlock 66558 383 1 1 515 = 669792535230936803201954 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 383. -/
private theorem through3 : (∑ i ∈ Finset.range 384, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66558 - (0 + i) + 1)) = -190512372828063294342086820 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 384 through 510.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (384 + i + 1) *
      refinedSplineSample (66558 - (384 + i) + 1)) = 105252130198945457611045870 := by
  have hc : boundaryPieceBlock 66558 384 127 2 515 = 105252130198945457611045870 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 510. -/
private theorem through4 : (∑ i ∈ Finset.range 511, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66558 - (0 + i) + 1)) = -85260242629117836731040950 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 511 through 511.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (511 + i + 1) *
      refinedSplineSample (66558 - (511 + i) + 1)) = 962020266226172954834884 := by
  have hc : boundaryPieceBlock 66558 511 1 2 514 = 962020266226172954834884 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 511. -/
private theorem through5 : (∑ i ∈ Finset.range 512, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66558 - (0 + i) + 1)) = -84298222362891663776206066 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 512 through 638.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (512 + i + 1) *
      refinedSplineSample (66558 - (512 + i) + 1)) = 122171455014716965972151594 := by
  have hc : boundaryPieceBlock 66558 512 127 3 514 = 122171455014716965972151594 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 638. -/
private theorem through6 : (∑ i ∈ Finset.range 639, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66558 - (0 + i) + 1)) = 37873232651825302195945528 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 639 through 639.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (639 + i + 1) *
      refinedSplineSample (66558 - (639 + i) + 1)) = 914482756219758601367780 := by
  have hc : boundaryPieceBlock 66558 639 1 3 513 = 914482756219758601367780 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 639. -/
private theorem through7 : (∑ i ∈ Finset.range 640, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66558 - (0 + i) + 1)) = 38787715408045060797313308 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 640 through 766.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (640 + i + 1) *
      refinedSplineSample (66558 - (640 + i) + 1)) = 100872026753293338181845890 := by
  have hc : boundaryPieceBlock 66558 640 127 4 513 = 100872026753293338181845890 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 766. -/
private theorem through8 : (∑ i ∈ Finset.range 767, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66558 - (0 + i) + 1)) = 139659742161338398979159198 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 767 through 767.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (767 + i + 1) *
      refinedSplineSample (66558 - (767 + i) + 1)) = 648928632206023265593160 := by
  have hc : boundaryPieceBlock 66558 767 1 4 512 = 648928632206023265593160 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 767. -/
private theorem through9 : (∑ i ∈ Finset.range 768, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66558 - (0 + i) + 1)) = 140308670793544422244752358 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 768 through 894.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (768 + i + 1) *
      refinedSplineSample (66558 - (768 + i) + 1)) = 60976942126606819028676958 := by
  have hc : boundaryPieceBlock 66558 768 127 5 512 = 60976942126606819028676958 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 894. -/
private theorem through10 : (∑ i ∈ Finset.range 895, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66558 - (0 + i) + 1)) = 201285612920151241273429316 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 895 through 895.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (895 + i + 1) *
      refinedSplineSample (66558 - (895 + i) + 1)) = 303386042425346690236560 := by
  have hc : boundaryPieceBlock 66558 895 1 5 511 = 303386042425346690236560 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 895. -/
private theorem through11 : (∑ i ∈ Finset.range 896, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66558 - (0 + i) + 1)) = 201588998962576587963665876 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 896 through 1022.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (896 + i + 1) *
      refinedSplineSample (66558 - (896 + i) + 1)) = 15439495979047068558777420 := by
  have hc : boundaryPieceBlock 66558 896 127 6 511 = 15439495979047068558777420 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 1022. -/
private theorem through12 : (∑ i ∈ Finset.range 1023, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66558 - (0 + i) + 1)) = 217028494941623656522443296 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1023 through 1023.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (1023 + i + 1) *
      refinedSplineSample (66558 - (1023 + i) + 1)) = -56995459134045700028462 := by
  have hc : boundaryPieceBlock 66558 1023 1 6 510 = -56995459134045700028462 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 1023. -/
private theorem through13 : (∑ i ∈ Finset.range 1024, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66558 - (0 + i) + 1)) = 216971499482489610822414834 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1024 through 1150.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (1024 + i + 1) *
      refinedSplineSample (66558 - (1024 + i) + 1)) = -27491588711179992462136068 := by
  have hc : boundaryPieceBlock 66558 1024 127 7 510 = -27491588711179992462136068 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 1150. -/
private theorem through14 : (∑ i ∈ Finset.range 1151, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66558 - (0 + i) + 1)) = 189479910771309618360278766 := by
  rw [show (1151 : ℕ) = 1024 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1151 through 1151.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (1151 + i + 1) *
      refinedSplineSample (66558 - (1151 + i) + 1)) = -363113521197369832652493 := by
  have hc : boundaryPieceBlock 66558 1151 1 7 509 = -363113521197369832652493 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 1151. -/
private theorem through15 : (∑ i ∈ Finset.range 1152, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66558 - (0 + i) + 1)) = 189116797250112248527626273 := by
  rw [show (1152 : ℕ) = 1151 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 0 through 1151.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_0 :
    (∑ i ∈ Finset.range 1152, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66558 - (0 + i) + 1)) = 189116797250112248527626273 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
