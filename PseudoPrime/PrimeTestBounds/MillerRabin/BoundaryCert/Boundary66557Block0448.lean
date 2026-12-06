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
/-- Verify the signed convolution on indices 28800 through 28925.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66557 - (28800 + i) + 1)) = 74852378728228872145683150202061 := by
  have hc : boundaryPieceBlock 66557 28800 126 224 293 = 74852378728228872145683150202061 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28926 through 28927.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (28926 + i + 1) *
      refinedSplineSample (66557 - (28926 + i) + 1)) = 1196080339976022101197891059700 := by
  have hc : boundaryPieceBlock 66557 28926 2 224 292 = 1196080339976022101197891059700 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 28927. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66557 - (28800 + i) + 1)) = 76048459068204894246881041261761 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28928 through 29053.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (28928 + i + 1) *
      refinedSplineSample (66557 - (28928 + i) + 1)) = 75846395357156101846115495336724 := by
  have hc : boundaryPieceBlock 66557 28928 126 225 292 = 75846395357156101846115495336724 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29053. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66557 - (28800 + i) + 1)) = 151894854425360996092996536598485 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29054 through 29055.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (29054 + i + 1) *
      refinedSplineSample (66557 - (29054 + i) + 1)) = 1211681401644118765075853757330 := by
  have hc : boundaryPieceBlock 66557 29054 2 225 291 = 1211681401644118765075853757330 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29055. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66557 - (28800 + i) + 1)) = 153106535827005114858072390355815 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29056 through 29181.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (29056 + i + 1) *
      refinedSplineSample (66557 - (29056 + i) + 1)) = 76817960876914134190014990908165 := by
  have hc : boundaryPieceBlock 66557 29056 126 226 291 = 76817960876914134190014990908165 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29181. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66557 - (28800 + i) + 1)) = 229924496703919249048087381263980 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29182 through 29183.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (29182 + i + 1) *
      refinedSplineSample (66557 - (29182 + i) + 1)) = 1226922414669847649707488211776 := by
  have hc : boundaryPieceBlock 66557 29182 2 226 290 = 1226922414669847649707488211776 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29183. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66557 - (28800 + i) + 1)) = 231151419118589096697794869475756 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29184 through 29309.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (29184 + i + 1) *
      refinedSplineSample (66557 - (29184 + i) + 1)) = 77766600502078799959385795844365 := by
  have hc : boundaryPieceBlock 66557 29184 126 227 290 = 77766600502078799959385795844365 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29309. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66557 - (28800 + i) + 1)) = 308918019620667896657180665320121 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29310 through 29311.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (29310 + i + 1) *
      refinedSplineSample (66557 - (29310 + i) + 1)) = 1241795589682196076874089338296 := by
  have hc : boundaryPieceBlock 66557 29310 2 227 289 = 1241795589682196076874089338296 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29311. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66557 - (28800 + i) + 1)) = 310159815210350092734054754658417 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29312 through 29437.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (29312 + i + 1) *
      refinedSplineSample (66557 - (29312 + i) + 1)) = 78691808058247046992763027219058 := by
  have hc : boundaryPieceBlock 66557 29312 126 228 289 = 78691808058247046992763027219058 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29437. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66557 - (28800 + i) + 1)) = 388851623268597139726817781877475 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29438 through 29439.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (29438 + i + 1) *
      refinedSplineSample (66557 - (29438 + i) + 1)) = 1256292701903282753387466042727 := by
  have hc : boundaryPieceBlock 66557 29438 2 228 288 = 1256292701903282753387466042727 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29439. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66557 - (28800 + i) + 1)) = 390107915970500422480205247920202 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29440 through 29565.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (29440 + i + 1) *
      refinedSplineSample (66557 - (29440 + i) + 1)) = 79593070298379033227238082366795 := by
  have hc : boundaryPieceBlock 66557 29440 126 229 288 = 79593070298379033227238082366795 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29565. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66557 - (28800 + i) + 1)) = 469700986268879455707443330286997 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29566 through 29567.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (29566 + i + 1) *
      refinedSplineSample (66557 - (29566 + i) + 1)) = 1270405669349046326522768649926 := by
  have hc : boundaryPieceBlock 66557 29566 2 229 287 = 1270405669349046326522768649926 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29567. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66557 - (28800 + i) + 1)) = 470971391938228502033966098936923 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29568 through 29693.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (29568 + i + 1) *
      refinedSplineSample (66557 - (29568 + i) + 1)) = 80469859826555136814962798260100 := by
  have hc : boundaryPieceBlock 66557 29568 126 230 287 = 80469859826555136814962798260100 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29693. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66557 - (28800 + i) + 1)) = 551441251764783638848928897197023 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29694 through 29695.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (29694 + i + 1) *
      refinedSplineSample (66557 - (29694 + i) + 1)) = 1284125787297559768936272737160 := by
  have hc : boundaryPieceBlock 66557 29694 2 230 286 = 1284125787297559768936272737160 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29695. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66557 - (28800 + i) + 1)) = 552725377552081198617865169934183 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29696 through 29821.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (29696 + i + 1) *
      refinedSplineSample (66557 - (29696 + i) + 1)) = 81321615378185109226406908651665 := by
  have hc : boundaryPieceBlock 66557 29696 126 231 286 = 81321615378185109226406908651665 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29821. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66557 - (28800 + i) + 1)) = 634046992930266307844272078585848 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29822 through 29823.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (29822 + i + 1) *
      refinedSplineSample (66557 - (29822 + i) + 1)) = 1297444007676266147795929862568 := by
  have hc : boundaryPieceBlock 66557 29822 2 231 285 = 1297444007676266147795929862568 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29823. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66557 - (28800 + i) + 1)) = 635344436937942573992068008448416 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 28800 through 29823.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_448 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66557 - (28800 + i) + 1)) = 635344436937942573992068008448416 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
