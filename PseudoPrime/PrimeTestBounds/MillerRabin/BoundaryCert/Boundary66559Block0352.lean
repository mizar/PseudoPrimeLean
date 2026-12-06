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

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45184 through 45311.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66559 - (45184 + i) + 1)) = 2286631181686212963214803822248 := by
  have hc : boundaryPieceBlock 66559 45184 128 352 165 = 2286631181686212963214803822248 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45312 through 45439.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (45312 + i + 1) *
      refinedSplineSample (66559 - (45312 + i) + 1)) = 1748184950871274140150236809567 := by
  have hc : boundaryPieceBlock 66559 45312 128 353 164 = 1748184950871274140150236809567 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45439. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66559 - (45184 + i) + 1)) = 4034816132557487103365040631815 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45440 through 45567.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (45440 + i + 1) *
      refinedSplineSample (66559 - (45440 + i) + 1)) = 1259273254062845956811766830775 := by
  have hc : boundaryPieceBlock 66559 45440 128 354 163 = 1259273254062845956811766830775 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45567. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66559 - (45184 + i) + 1)) = 5294089386620333060176807462590 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45568 through 45695.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (45568 + i + 1) *
      refinedSplineSample (66559 - (45568 + i) + 1)) = 818861270318779838594826507873 := by
  have hc : boundaryPieceBlock 66559 45568 128 355 162 = 818861270318779838594826507873 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45695. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66559 - (45184 + i) + 1)) = 6112950656939112898771633970463 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45696 through 45823.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (45696 + i + 1) *
      refinedSplineSample (66559 - (45696 + i) + 1)) = 425790783169996832325839107357 := by
  have hc : boundaryPieceBlock 66559 45696 128 356 161 = 425790783169996832325839107357 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45823. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66559 - (45184 + i) + 1)) = 6538741440109109731097473077820 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45824 through 45951.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (45824 + i + 1) *
      refinedSplineSample (66559 - (45824 + i) + 1)) = 78767968173305074402074527111 := by
  have hc : boundaryPieceBlock 66559 45824 128 357 160 = 78767968173305074402074527111 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45951. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66559 - (45184 + i) + 1)) = 6617509408282414805499547604931 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45952 through 46079.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (45952 + i + 1) *
      refinedSplineSample (66559 - (45952 + i) + 1)) = -223732754430175679714060927635 := by
  have hc : boundaryPieceBlock 66559 45952 128 358 159 = -223732754430175679714060927635 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 46079. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66559 - (45184 + i) + 1)) = 6393776653852239125785486677296 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46080 through 46207.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (46080 + i + 1) *
      refinedSplineSample (66559 - (46080 + i) + 1)) = -483470035336172342213369307385 := by
  have hc : boundaryPieceBlock 66559 46080 128 359 158 = -483470035336172342213369307385 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 46207. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66559 - (45184 + i) + 1)) = 5910306618516066783572117369911 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46208 through 46335.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66559 - (46208 + i) + 1)) = -702360790779655299304159839365 := by
  have hc : boundaryPieceBlock 66559 46208 128 360 157 = -702360790779655299304159839365 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 46335. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66559 - (45184 + i) + 1)) = 5207945827736411484267957530546 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46336 through 46463.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (46336 + i + 1) *
      refinedSplineSample (66559 - (46336 + i) + 1)) = -882466689527939843933033340199 := by
  have hc : boundaryPieceBlock 66559 46336 128 361 156 = -882466689527939843933033340199 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 46463. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66559 - (45184 + i) + 1)) = 4325479138208471640334924190347 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46464 through 46591.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (46464 + i + 1) *
      refinedSplineSample (66559 - (46464 + i) + 1)) = -1025988103279925028458798268444 := by
  have hc : boundaryPieceBlock 66559 46464 128 362 155 = -1025988103279925028458798268444 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 46591. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66559 - (45184 + i) + 1)) = 3299491034928546611876125921903 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46592 through 46719.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (46592 + i + 1) *
      refinedSplineSample (66559 - (46592 + i) + 1)) = -1135240956328376286895243805145 := by
  have hc : boundaryPieceBlock 66559 46592 128 363 154 = -1135240956328376286895243805145 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 46719. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66559 - (45184 + i) + 1)) = 2164250078600170324980882116758 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46720 through 46847.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (46720 + i + 1) *
      refinedSplineSample (66559 - (46720 + i) + 1)) = -1212647142587807814554519308631 := by
  have hc : boundaryPieceBlock 66559 46720 128 364 153 = -1212647142587807814554519308631 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 46847. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66559 - (45184 + i) + 1)) = 951602936012362510426362808127 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46848 through 46975.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (46848 + i + 1) *
      refinedSplineSample (66559 - (46848 + i) + 1)) = -1260730378061949203172378499983 := by
  have hc : boundaryPieceBlock 66559 46848 128 365 152 = -1260730378061949203172378499983 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 46975. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66559 - (45184 + i) + 1)) = -309127442049586692746015691856 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46976 through 47103.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (46976 + i + 1) *
      refinedSplineSample (66559 - (46976 + i) + 1)) = -1282093274510600923552294035773 := by
  have hc : boundaryPieceBlock 66559 46976 128 366 151 = -1282093274510600923552294035773 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 47103. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66559 - (45184 + i) + 1)) = -1591220716560187616298309727629 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47104 through 47231.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (47104 + i + 1) *
      refinedSplineSample (66559 - (47104 + i) + 1)) = -1279380393591648881545963295423 := by
  have hc : boundaryPieceBlock 66559 47104 128 367 150 = -1279380393591648881545963295423 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 47231. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66559 - (45184 + i) + 1)) = -2870601110151836497844273023052 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 45184 through 47231.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_352 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66559 - (45184 + i) + 1)) = -2870601110151836497844273023052 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
