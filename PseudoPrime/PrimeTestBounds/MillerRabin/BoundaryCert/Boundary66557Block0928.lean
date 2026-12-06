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
/-- Verify the signed convolution on indices 59520 through 59645.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66557 - (59520 + i) + 1)) = 29428646026123511283828884 := by
  have hc : boundaryPieceBlock 66557 59520 126 464 53 = 29428646026123511283828884 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59646 through 59647.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (59646 + i + 1) *
      refinedSplineSample (66557 - (59646 + i) + 1)) = -97023256437461957549569 := by
  have hc : boundaryPieceBlock 66557 59646 2 464 52 = -97023256437461957549569 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 59647. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66557 - (59520 + i) + 1)) = 29331622769686049326279315 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59648 through 59773.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (59648 + i + 1) *
      refinedSplineSample (66557 - (59648 + i) + 1)) = -37337418586047831705041698 := by
  have hc : boundaryPieceBlock 66557 59648 126 465 52 = -37337418586047831705041698 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 59773. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66557 - (59520 + i) + 1)) = -8005795816361782378762383 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59774 through 59775.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (59774 + i + 1) *
      refinedSplineSample (66557 - (59774 + i) + 1)) = -1053402747277845978119626 := by
  have hc : boundaryPieceBlock 66557 59774 2 465 51 = -1053402747277845978119626 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 59775. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66557 - (59520 + i) + 1)) = -9059198563639628356882009 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59776 through 59901.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (59776 + i + 1) *
      refinedSplineSample (66557 - (59776 + i) + 1)) = -91164689108757184847021883 := by
  have hc : boundaryPieceBlock 66557 59776 126 466 51 = -91164689108757184847021883 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 59901. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66557 - (59520 + i) + 1)) = -100223887672396813203903892 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59902 through 59903.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (59902 + i + 1) *
      refinedSplineSample (66557 - (59902 + i) + 1)) = -1795842316026643727571875 := by
  have hc : boundaryPieceBlock 66557 59902 2 466 50 = -1795842316026643727571875 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 59903. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66557 - (59520 + i) + 1)) = -102019729988423456931475767 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59904 through 60029.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (59904 + i + 1) *
      refinedSplineSample (66557 - (59904 + i) + 1)) = -128315724341563471823273286 := by
  have hc : boundaryPieceBlock 66557 59904 126 467 50 = -128315724341563471823273286 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60029. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66557 - (59520 + i) + 1)) = -230335454329986928754749053 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60030 through 60031.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (60030 + i + 1) *
      refinedSplineSample (66557 - (60030 + i) + 1)) = -2225230079681215153974957 := by
  have hc : boundaryPieceBlock 66557 60030 2 467 49 = -2225230079681215153974957 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60031. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66557 - (59520 + i) + 1)) = -232560684409668143908724010 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60032 through 60157.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (60032 + i + 1) *
      refinedSplineSample (66557 - (60032 + i) + 1)) = -145697051445522988637276515 := by
  have hc : boundaryPieceBlock 66557 60032 126 468 49 = -145697051445522988637276515 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60157. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66557 - (59520 + i) + 1)) = -378257735855191132546000525 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60158 through 60159.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (60158 + i + 1) *
      refinedSplineSample (66557 - (60158 + i) + 1)) = -2347488884019473081588025 := by
  have hc : boundaryPieceBlock 66557 60158 2 468 48 = -2347488884019473081588025 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60159. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66557 - (59520 + i) + 1)) = -380605224739210605627588550 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60160 through 60285.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (60160 + i + 1) *
      refinedSplineSample (66557 - (60160 + i) + 1)) = -143522529220875499253592013 := by
  have hc : boundaryPieceBlock 66557 60160 126 469 48 = -143522529220875499253592013 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60285. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66557 - (59520 + i) + 1)) = -524127753960086104881180563 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60286 through 60287.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (60286 + i + 1) *
      refinedSplineSample (66557 - (60286 + i) + 1)) = -2155805360386808222559294 := by
  have hc : boundaryPieceBlock 66557 60286 2 469 47 = -2155805360386808222559294 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60287. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66557 - (59520 + i) + 1)) = -526283559320472913103739857 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60288 through 60413.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (60288 + i + 1) *
      refinedSplineSample (66557 - (60288 + i) + 1)) = -121494184490578393671973018 := by
  have hc : boundaryPieceBlock 66557 60288 126 470 47 = -121494184490578393671973018 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60413. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66557 - (59520 + i) + 1)) = -647777743811051306775712875 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60414 through 60415.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (60414 + i + 1) *
      refinedSplineSample (66557 - (60414 + i) + 1)) = -1653036544172575279158496 := by
  have hc : boundaryPieceBlock 66557 60414 2 470 46 = -1653036544172575279158496 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60415. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66557 - (59520 + i) + 1)) = -649430780355223882054871371 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60416 through 60541.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (60416 + i + 1) *
      refinedSplineSample (66557 - (60416 + i) + 1)) = -81300254009301581274156767 := by
  have hc : boundaryPieceBlock 66557 60416 126 471 46 = -81300254009301581274156767 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60541. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66557 - (59520 + i) + 1)) = -730731034364525463329028138 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60542 through 60543.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (60542 + i + 1) *
      refinedSplineSample (66557 - (60542 + i) + 1)) = -893232427137810749034208 := by
  have hc : boundaryPieceBlock 66557 60542 2 471 45 = -893232427137810749034208 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60543. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66557 - (59520 + i) + 1)) = -731624266791663274078062346 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 59520 through 60543.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_928 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66557 - (59520 + i) + 1)) = -731624266791663274078062346 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
