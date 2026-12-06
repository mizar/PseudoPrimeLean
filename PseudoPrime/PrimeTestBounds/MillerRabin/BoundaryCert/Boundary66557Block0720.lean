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
/-- Verify the signed convolution on indices 46208 through 46333.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66557 - (46208 + i) + 1)) = -693034830238092750548053091608 := by
  have hc : boundaryPieceBlock 66557 46208 126 360 157 = -693034830238092750548053091608 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46334 through 46335.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (46334 + i + 1) *
      refinedSplineSample (66557 - (46334 + i) + 1)) = -12502886952209045794617028369 := by
  have hc : boundaryPieceBlock 66557 46334 2 360 156 = -12502886952209045794617028369 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46335. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66557 - (46208 + i) + 1)) = -705537717190301796342670119977 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46336 through 46461.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (46336 + i + 1) *
      refinedSplineSample (66557 - (46336 + i) + 1)) = -870051837535390145262987775030 := by
  have hc : boundaryPieceBlock 66557 46336 126 361 156 = -870051837535390145262987775030 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46461. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66557 - (46208 + i) + 1)) = -1575589554725691941605657895007 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46462 through 46463.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (46462 + i + 1) *
      refinedSplineSample (66557 - (46462 + i) + 1)) = -15021124859191321266555355368 := by
  have hc : boundaryPieceBlock 66557 46462 2 361 155 = -15021124859191321266555355368 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46463. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66557 - (46208 + i) + 1)) = -1590610679584883262872213250375 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46464 through 46589.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (46464 + i + 1) *
      refinedSplineSample (66557 - (46464 + i) + 1)) = -1011069710617311385312489640307 := by
  have hc : boundaryPieceBlock 66557 46464 126 362 155 = -1011069710617311385312489640307 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46589. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66557 - (46208 + i) + 1)) = -2601680390202194648184702890682 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46590 through 46591.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (46590 + i + 1) *
      refinedSplineSample (66557 - (46590 + i) + 1)) = -16985773168130268851483044998 := by
  have hc : boundaryPieceBlock 66557 46590 2 362 154 = -16985773168130268851483044998 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46591. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66557 - (46208 + i) + 1)) = -2618666163370324917036185935680 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46592 through 46717.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (46592 + i + 1) *
      refinedSplineSample (66557 - (46592 + i) + 1)) = -1118369192103635685582026450602 := by
  have hc : boundaryPieceBlock 66557 46592 126 363 154 = -1118369192103635685582026450602 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46717. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66557 - (46208 + i) + 1)) = -3737035355473960602618212386282 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46718 through 46719.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (46718 + i + 1) *
      refinedSplineSample (66557 - (46718 + i) + 1)) = -18433867090475541864791580978 := by
  have hc : boundaryPieceBlock 66557 46718 2 363 153 = -18433867090475541864791580978 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46719. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66557 - (46208 + i) + 1)) = -3755469222564436144483003967260 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46720 through 46845.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (46720 + i + 1) *
      refinedSplineSample (66557 - (46720 + i) + 1)) = -1194335332894042096273881660545 := by
  have hc : boundaryPieceBlock 66557 46720 126 364 153 = -1194335332894042096273881660545 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46845. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66557 - (46208 + i) + 1)) = -4949804555458478240756885627805 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46846 through 46847.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (46846 + i + 1) *
      refinedSplineSample (66557 - (46846 + i) + 1)) = -19404072119341476254041737920 := by
  have hc : boundaryPieceBlock 66557 46846 2 364 152 = -19404072119341476254041737920 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46847. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66557 - (46208 + i) + 1)) = -4969208627577819717010927365725 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46848 through 46973.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (46848 + i + 1) *
      refinedSplineSample (66557 - (46848 + i) + 1)) = -1241453403770948398922255038852 := by
  have hc : boundaryPieceBlock 66557 46848 126 365 152 = -1241453403770948398922255038852 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46973. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66557 - (46208 + i) + 1)) = -6210662031348768115933182404577 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46974 through 46975.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (46974 + i + 1) *
      refinedSplineSample (66557 - (46974 + i) + 1)) = -19936558969561485933838058100 := by
  have hc : boundaryPieceBlock 66557 46974 2 365 151 = -19936558969561485933838058100 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 46975. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66557 - (46208 + i) + 1)) = -6230598590318329601867020462677 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46976 through 47101.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (46976 + i + 1) *
      refinedSplineSample (66557 - (46976 + i) + 1)) = -1262286089380866660581278919233 := by
  have hc : boundaryPieceBlock 66557 46976 126 366 151 = -1262286089380866660581278919233 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 47101. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66557 - (46208 + i) + 1)) = -7492884679699196262448299381910 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47102 through 47103.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (47102 + i + 1) *
      refinedSplineSample (66557 - (47102 + i) + 1)) = -20072420134165068012373200989 := by
  have hc : boundaryPieceBlock 66557 47102 2 366 150 = -20072420134165068012373200989 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 47103. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66557 - (46208 + i) + 1)) = -7512957099833361330460672582899 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47104 through 47229.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (47104 + i + 1) *
      refinedSplineSample (66557 - (47104 + i) + 1)) = -1259437119358054217512301983632 := by
  have hc : boundaryPieceBlock 66557 47104 126 367 150 = -1259437119358054217512301983632 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 47229. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66557 - (46208 + i) + 1)) = -8772394219191415547972974566531 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47230 through 47231.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (47230 + i + 1) *
      refinedSplineSample (66557 - (47230 + i) + 1)) = -19853173307060901847158030520 := by
  have hc : boundaryPieceBlock 66557 47230 2 367 149 = -19853173307060901847158030520 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 46208 through 47231. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66557 - (46208 + i) + 1)) = -8792247392498476449820132597051 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 46208 through 47231.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_720 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66557 - (46208 + i) + 1)) = -8792247392498476449820132597051 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
