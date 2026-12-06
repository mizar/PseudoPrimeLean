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
/-- Verify the signed convolution on indices 52352 through 52476.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66556 - (52352 + i) + 1)) = -11906993147674294867720878071 := by
  have hc : boundaryPieceBlock 66556 52352 125 408 109 = -11906993147674294867720878071 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52477 through 52479.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (52477 + i + 1) *
      refinedSplineSample (66556 - (52477 + i) + 1)) = -284747307171211383765957606 := by
  have hc : boundaryPieceBlock 66556 52477 3 408 108 = -284747307171211383765957606 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52479. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66556 - (52352 + i) + 1)) = -12191740454845506251486835677 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52480 through 52604.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (52480 + i + 1) *
      refinedSplineSample (66556 - (52480 + i) + 1)) = -11308856794859948829275781499 := by
  have hc : boundaryPieceBlock 66556 52480 125 409 108 = -11308856794859948829275781499 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52604. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66556 - (52352 + i) + 1)) = -23500597249705455080762617176 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52605 through 52607.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (52605 + i + 1) *
      refinedSplineSample (66556 - (52605 + i) + 1)) = -252557206010666123182159171 := by
  have hc : boundaryPieceBlock 66556 52605 3 409 107 = -252557206010666123182159171 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52607. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66556 - (52352 + i) + 1)) = -23753154455716121203944776347 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52608 through 52732.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (52608 + i + 1) *
      refinedSplineSample (66556 - (52608 + i) + 1)) = -9358769938473399902800594131 := by
  have hc : boundaryPieceBlock 66556 52608 125 410 107 = -9358769938473399902800594131 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52732. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66556 - (52352 + i) + 1)) = -33111924394189521106745370478 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52733 through 52735.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (52733 + i + 1) *
      refinedSplineSample (66556 - (52733 + i) + 1)) = -192833834399317450392304016 := by
  have hc : boundaryPieceBlock 66556 52733 3 410 106 = -192833834399317450392304016 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52735. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66556 - (52352 + i) + 1)) = -33304758228588838557137674494 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52736 through 52860.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (52736 + i + 1) *
      refinedSplineSample (66556 - (52736 + i) + 1)) = -6472107693769434644756875206 := by
  have hc : boundaryPieceBlock 66556 52736 125 411 106 = -6472107693769434644756875206 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52860. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66556 - (52352 + i) + 1)) = -39776865922358273201894549700 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52861 through 52863.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (52861 + i + 1) *
      refinedSplineSample (66556 - (52861 + i) + 1)) = -115624849023305698019712900 := by
  have hc : boundaryPieceBlock 66556 52861 3 411 105 = -115624849023305698019712900 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52863. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66556 - (52352 + i) + 1)) = -39892490771381578899914262600 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52864 through 52988.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (52864 + i + 1) *
      refinedSplineSample (66556 - (52864 + i) + 1)) = -3049318512859711828187239131 := by
  have hc : boundaryPieceBlock 66556 52864 125 412 105 = -3049318512859711828187239131 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52988. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66556 - (52352 + i) + 1)) = -42941809284241290728101501731 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52989 through 52991.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (52989 + i + 1) *
      refinedSplineSample (66556 - (52989 + i) + 1)) = -29967338708819656753437660 := by
  have hc : boundaryPieceBlock 66556 52989 3 412 104 = -29967338708819656753437660 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52991. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66556 - (52352 + i) + 1)) = -42971776622950110384854939391 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52992 through 53116.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (52992 + i + 1) *
      refinedSplineSample (66556 - (52992 + i) + 1)) = 560767011004608700901750409 := by
  have hc : boundaryPieceBlock 66556 52992 125 413 104 = 560767011004608700901750409 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 53116. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66556 - (52352 + i) + 1)) = -42411009611945501683953188982 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53117 through 53119.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (53117 + i + 1) *
      refinedSplineSample (66556 - (53117 + i) + 1)) = 56411580439657109925591123 := by
  have hc : boundaryPieceBlock 66556 53117 3 413 103 = 56411580439657109925591123 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 53119. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66556 - (52352 + i) + 1)) = -42354598031505844574027597859 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53120 through 53244.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (53120 + i + 1) *
      refinedSplineSample (66556 - (53120 + i) + 1)) = 4052577759812163981436514577 := by
  have hc : boundaryPieceBlock 66556 53120 125 414 103 = 4052577759812163981436514577 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 53244. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66556 - (52352 + i) + 1)) = -38302020271693680592591083282 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53245 through 53247.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (53245 + i + 1) *
      refinedSplineSample (66556 - (53245 + i) + 1)) = 136639353903150524441486100 := by
  have hc : boundaryPieceBlock 66556 53245 3 414 102 = 136639353903150524441486100 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 53247. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66556 - (52352 + i) + 1)) = -38165380917790530068149597182 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53248 through 53372.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (53248 + i + 1) *
      refinedSplineSample (66556 - (53248 + i) + 1)) = 7180380839275583248566792127 := by
  have hc : boundaryPieceBlock 66556 53248 125 415 102 = 7180380839275583248566792127 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 53372. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66556 - (52352 + i) + 1)) = -30985000078514946819582805055 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53373 through 53375.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (53373 + i + 1) *
      refinedSplineSample (66556 - (53373 + i) + 1)) = 205818628839779502505580983 := by
  have hc : boundaryPieceBlock 66556 53373 3 415 101 = 205818628839779502505580983 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 53375. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66556 - (52352 + i) + 1)) = -30779181449675167317077224072 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 52352 through 53375.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_816 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66556 - (52352 + i) + 1)) = -30779181449675167317077224072 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
