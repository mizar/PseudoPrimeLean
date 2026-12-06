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
/-- Verify the signed convolution on indices 36992 through 37117.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66557 - (36992 + i) + 1)) = 79593070298379033227238082366795 := by
  have hc : boundaryPieceBlock 66557 36992 126 288 229 = 79593070298379033227238082366795 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37118 through 37119.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (37118 + i + 1) *
      refinedSplineSample (66557 - (37118 + i) + 1)) = 1256292701903282753387466042727 := by
  have hc : boundaryPieceBlock 66557 37118 2 288 228 = 1256292701903282753387466042727 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37119. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66557 - (36992 + i) + 1)) = 80849363000282315980625548409522 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37120 through 37245.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (37120 + i + 1) *
      refinedSplineSample (66557 - (37120 + i) + 1)) = 78691808058247046992763027219058 := by
  have hc : boundaryPieceBlock 66557 37120 126 289 228 = 78691808058247046992763027219058 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37245. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66557 - (36992 + i) + 1)) = 159541171058529362973388575628580 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37246 through 37247.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (37246 + i + 1) *
      refinedSplineSample (66557 - (37246 + i) + 1)) = 1241795589682196076874089338296 := by
  have hc : boundaryPieceBlock 66557 37246 2 289 227 = 1241795589682196076874089338296 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37247. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66557 - (36992 + i) + 1)) = 160782966648211559050262664966876 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37248 through 37373.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (37248 + i + 1) *
      refinedSplineSample (66557 - (37248 + i) + 1)) = 77766600502078799959385795844365 := by
  have hc : boundaryPieceBlock 66557 37248 126 290 227 = 77766600502078799959385795844365 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37373. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66557 - (36992 + i) + 1)) = 238549567150290359009648460811241 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37374 through 37375.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (37374 + i + 1) *
      refinedSplineSample (66557 - (37374 + i) + 1)) = 1226922414669847649707488211776 := by
  have hc : boundaryPieceBlock 66557 37374 2 290 226 = 1226922414669847649707488211776 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37375. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66557 - (36992 + i) + 1)) = 239776489564960206659355949023017 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37376 through 37501.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (37376 + i + 1) *
      refinedSplineSample (66557 - (37376 + i) + 1)) = 76817960876914134190014990908165 := by
  have hc : boundaryPieceBlock 66557 37376 126 291 226 = 76817960876914134190014990908165 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37501. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66557 - (36992 + i) + 1)) = 316594450441874340849370939931182 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37502 through 37503.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (37502 + i + 1) *
      refinedSplineSample (66557 - (37502 + i) + 1)) = 1211681401644118765075853757330 := by
  have hc : boundaryPieceBlock 66557 37502 2 291 225 = 1211681401644118765075853757330 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37503. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66557 - (36992 + i) + 1)) = 317806131843518459614446793688512 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37504 through 37629.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (37504 + i + 1) *
      refinedSplineSample (66557 - (37504 + i) + 1)) = 75846395357156101846115495336724 := by
  have hc : boundaryPieceBlock 66557 37504 126 292 225 = 75846395357156101846115495336724 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37629. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66557 - (36992 + i) + 1)) = 393652527200674561460562289025236 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37630 through 37631.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (37630 + i + 1) *
      refinedSplineSample (66557 - (37630 + i) + 1)) = 1196080339976022101197891059700 := by
  have hc : boundaryPieceBlock 66557 37630 2 292 224 = 1196080339976022101197891059700 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37631. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66557 - (36992 + i) + 1)) = 394848607540650583561760180084936 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37632 through 37757.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (37632 + i + 1) *
      refinedSplineSample (66557 - (37632 + i) + 1)) = 74852378728228872145683150202061 := by
  have hc : boundaryPieceBlock 66557 37632 126 293 224 = 74852378728228872145683150202061 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37757. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66557 - (36992 + i) + 1)) = 469700986268879455707443330286997 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37758 through 37759.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (37758 + i + 1) *
      refinedSplineSample (66557 - (37758 + i) + 1)) = 1180126501988679836652406010766 := by
  have hc : boundaryPieceBlock 66557 37758 2 293 223 = 1180126501988679836652406010766 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37759. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66557 - (36992 + i) + 1)) = 470881112770868135544095736297763 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37760 through 37885.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (37760 + i + 1) *
      refinedSplineSample (66557 - (37760 + i) + 1)) = 73836351841463895167825233987310 := by
  have hc : boundaryPieceBlock 66557 37760 126 294 223 = 73836351841463895167825233987310 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37885. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66557 - (36992 + i) + 1)) = 544717464612332030711920970285073 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37886 through 37887.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (37886 + i + 1) *
      refinedSplineSample (66557 - (37886 + i) + 1)) = 1163826599329230820462772428470 := by
  have hc : boundaryPieceBlock 66557 37886 2 294 222 = 1163826599329230820462772428470 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37887. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66557 - (36992 + i) + 1)) = 545881291211661261532383742713543 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37888 through 38013.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (37888 + i + 1) *
      refinedSplineSample (66557 - (37888 + i) + 1)) = 72798717211052743544041173189156 := by
  have hc : boundaryPieceBlock 66557 37888 126 295 222 = 72798717211052743544041173189156 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 38013. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66557 - (36992 + i) + 1)) = 618680008422714005076424915902699 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38014 through 38015.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (38014 + i + 1) *
      refinedSplineSample (66557 - (38014 + i) + 1)) = 1147186693271164899092714448837 := by
  have hc : boundaryPieceBlock 66557 38014 2 295 221 = 1147186693271164899092714448837 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 38015. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66557 - (36992 + i) + 1)) = 619827195115985169975517630351536 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 36992 through 38015.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_576 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66557 - (36992 + i) + 1)) = 619827195115985169975517630351536 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
