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
/-- Verify the signed convolution on indices 59520 through 59644.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66556 - (59520 + i) + 1)) = 28907545482829104192988137 := by
  have hc : boundaryPieceBlock 66556 59520 125 464 53 = 28907545482829104192988137 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59645 through 59647.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (59645 + i + 1) *
      refinedSplineSample (66556 - (59645 + i) + 1)) = -151738636236683895032100 := by
  have hc : boundaryPieceBlock 66556 59645 3 464 52 = -151738636236683895032100 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 59647. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66556 - (59520 + i) + 1)) = 28755806846592420297956037 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59648 through 59772.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (59648 + i + 1) *
      refinedSplineSample (66556 - (59648 + i) + 1)) = -37284531107473894521013595 := by
  have hc : boundaryPieceBlock 66556 59648 125 465 52 = -37284531107473894521013595 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 59772. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66556 - (59520 + i) + 1)) = -8528724260881474223057558 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59773 through 59775.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (59773 + i + 1) *
      refinedSplineSample (66556 - (59773 + i) + 1)) = -1585251542296773760488171 := by
  have hc : boundaryPieceBlock 66556 59773 3 465 51 = -1585251542296773760488171 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 59775. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66556 - (59520 + i) + 1)) = -10113975803178247983545729 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59776 through 59900.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (59776 + i + 1) *
      refinedSplineSample (66556 - (59776 + i) + 1)) = -90637343270776506184072504 := by
  have hc : boundaryPieceBlock 66556 59776 125 466 51 = -90637343270776506184072504 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 59900. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66556 - (59520 + i) + 1)) = -100751319073954754167618233 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59901 through 59903.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (59901 + i + 1) *
      refinedSplineSample (66556 - (59901 + i) + 1)) = -2697312234387991853538544 := by
  have hc : boundaryPieceBlock 66556 59901 3 466 50 = -2697312234387991853538544 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 59903. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66556 - (59520 + i) + 1)) = -103448631308342746021156777 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59904 through 60028.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (59904 + i + 1) *
      refinedSplineSample (66556 - (59904 + i) + 1)) = -127420607699922727482747119 := by
  have hc : boundaryPieceBlock 66556 59904 125 467 50 = -127420607699922727482747119 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60028. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66556 - (59520 + i) + 1)) = -230869239008265473503903896 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60029 through 60031.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (60029 + i + 1) *
      refinedSplineSample (66556 - (60029 + i) + 1)) = -3339621824845936127603425 := by
  have hc : boundaryPieceBlock 66556 60029 3 467 49 = -3339621824845936127603425 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60031. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66556 - (59520 + i) + 1)) = -234208860833111409631507321 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60032 through 60156.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (60032 + i + 1) *
      refinedSplineSample (66556 - (60032 + i) + 1)) = -144589882662958633289901888 := by
  have hc : boundaryPieceBlock 66556 60032 125 468 49 = -144589882662958633289901888 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60156. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66556 - (59520 + i) + 1)) = -378798743496070042921409209 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60157 through 60159.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (60157 + i + 1) *
      refinedSplineSample (66556 - (60157 + i) + 1)) = -3521189913908261556432975 := by
  have hc : boundaryPieceBlock 66556 60157 3 468 48 = -3521189913908261556432975 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60159. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66556 - (59520 + i) + 1)) = -382319933409978304477842184 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60160 through 60284.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (60160 + i + 1) *
      refinedSplineSample (66556 - (60160 + i) + 1)) = -142355950937957254660647910 := by
  have hc : boundaryPieceBlock 66556 60160 125 469 48 = -142355950937957254660647910 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60284. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66556 - (59520 + i) + 1)) = -524675884347935559138490094 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60285 through 60287.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (60285 + i + 1) *
      refinedSplineSample (66556 - (60285 + i) + 1)) = -3231768688998523798573055 := by
  have hc : boundaryPieceBlock 66556 60285 3 469 47 = -3231768688998523798573055 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60287. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66556 - (59520 + i) + 1)) = -527907653036934082937063149 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60288 through 60412.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (60288 + i + 1) *
      refinedSplineSample (66556 - (60288 + i) + 1)) = -120424258911419380248263800 := by
  have hc : boundaryPieceBlock 66556 60288 125 470 47 = -120424258911419380248263800 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60412. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66556 - (59520 + i) + 1)) = -648331911948353463185326949 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60413 through 60415.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (60413 + i + 1) *
      refinedSplineSample (66556 - (60413 + i) + 1)) = -2475866752988462532198250 := by
  have hc : boundaryPieceBlock 66556 60413 3 470 46 = -2475866752988462532198250 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60415. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66556 - (59520 + i) + 1)) = -650807778701341925717525199 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60416 through 60540.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (60416 + i + 1) *
      refinedSplineSample (66556 - (60416 + i) + 1)) = -80481474348254452189212313 := by
  have hc : boundaryPieceBlock 66556 60416 125 471 46 = -80481474348254452189212313 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60540. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66556 - (59520 + i) + 1)) = -731289253049596377906737512 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60541 through 60543.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (60541 + i + 1) *
      refinedSplineSample (66556 - (60541 + i) + 1)) = -1334908181049759503337416 := by
  have hc : boundaryPieceBlock 66556 60541 3 471 45 = -1334908181049759503337416 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60543. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66556 - (59520 + i) + 1)) = -732624161230646137410074928 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 59520 through 60543.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_928 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66556 - (59520 + i) + 1)) = -732624161230646137410074928 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
