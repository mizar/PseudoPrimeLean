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
/-- Verify the signed convolution on indices 24704 through 24829.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66557 - (24704 + i) + 1)) = 33083930654240380954164694038835 := by
  have hc : boundaryPieceBlock 66557 24704 126 192 325 = 33083930654240380954164694038835 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24830 through 24831.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (24830 + i + 1) *
      refinedSplineSample (66557 - (24830 + i) + 1)) = 537067071722370666935938252140 := by
  have hc : boundaryPieceBlock 66557 24830 2 192 324 = 537067071722370666935938252140 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 24831. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66557 - (24704 + i) + 1)) = 33620997725962751621100632290975 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24832 through 24957.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (24832 + i + 1) *
      refinedSplineSample (66557 - (24832 + i) + 1)) = 34587046911366439391234584892052 := by
  have hc : boundaryPieceBlock 66557 24832 126 193 324 = 34587046911366439391234584892052 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 24957. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66557 - (24704 + i) + 1)) = 68208044637329191012335217183027 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24958 through 24959.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (24958 + i + 1) *
      refinedSplineSample (66557 - (24958 + i) + 1)) = 560935382266662086531771520676 := by
  have hc : boundaryPieceBlock 66557 24958 2 193 323 = 560935382266662086531771520676 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 24959. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66557 - (24704 + i) + 1)) = 68768980019595853098866988703703 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24960 through 25085.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (24960 + i + 1) *
      refinedSplineSample (66557 - (24960 + i) + 1)) = 36090506280591401968204999533158 := by
  have hc : boundaryPieceBlock 66557 24960 126 194 323 = 36090506280591401968204999533158 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25085. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66557 - (24704 + i) + 1)) = 104859486300187255067071988236861 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25086 through 25087.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (25086 + i + 1) *
      refinedSplineSample (66557 - (25086 + i) + 1)) = 584789449964268690230309037975 := by
  have hc : boundaryPieceBlock 66557 25086 2 194 322 = 584789449964268690230309037975 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25087. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66557 - (24704 + i) + 1)) = 105444275750151523757302297274836 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25088 through 25213.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (25088 + i + 1) *
      refinedSplineSample (66557 - (25088 + i) + 1)) = 37591891270827145313022304306150 := by
  have hc : boundaryPieceBlock 66557 25088 126 195 322 = 37591891270827145313022304306150 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25213. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66557 - (24704 + i) + 1)) = 143036167020978669070324601580986 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25214 through 25215.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (25214 + i + 1) *
      refinedSplineSample (66557 - (25214 + i) + 1)) = 608592431021417054103081800123 := by
  have hc : boundaryPieceBlock 66557 25214 2 195 321 = 608592431021417054103081800123 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25215. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66557 - (24704 + i) + 1)) = 143644759452000086124427683381109 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25216 through 25341.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (25216 + i + 1) *
      refinedSplineSample (66557 - (25216 + i) + 1)) = 39088982673876137102609974100087 := by
  have hc : boundaryPieceBlock 66557 25216 126 196 321 = 39088982673876137102609974100087 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25341. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66557 - (24704 + i) + 1)) = 182733742125876223227037657481196 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25342 through 25343.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (25342 + i + 1) *
      refinedSplineSample (66557 - (25342 + i) + 1)) = 632310701565974456089523217737 := by
  have hc : boundaryPieceBlock 66557 25342 2 196 320 = 632310701565974456089523217737 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25343. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66557 - (24704 + i) + 1)) = 183366052827442197683127180698933 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25344 through 25469.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (25344 + i + 1) *
      refinedSplineSample (66557 - (25344 + i) + 1)) = 40579749411165941004173494948185 := by
  have hc : boundaryPieceBlock 66557 25344 126 197 320 = 40579749411165941004173494948185 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25469. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66557 - (24704 + i) + 1)) = 223945802238608138687300675647118 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25470 through 25471.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (25470 + i + 1) *
      refinedSplineSample (66557 - (25470 + i) + 1)) = 655913392907474802873476353233 := by
  have hc : boundaryPieceBlock 66557 25470 2 197 319 = 655913392907474802873476353233 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25471. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66557 - (24704 + i) + 1)) = 224601715631515613490174152000351 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25472 through 25597.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (25472 + i + 1) *
      refinedSplineSample (66557 - (25472 + i) + 1)) = 42062344973963004736227625684620 := by
  have hc : boundaryPieceBlock 66557 25472 126 198 319 = 42062344973963004736227625684620 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25597. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66557 - (24704 + i) + 1)) = 266664060605478618226401777684971 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25598 through 25599.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (25598 + i + 1) *
      refinedSplineSample (66557 - (25598 + i) + 1)) = 679372725803545929489067037761 := by
  have hc : boundaryPieceBlock 66557 25598 2 198 318 = 679372725803545929489067037761 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25599. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66557 - (24704 + i) + 1)) = 267343433331282164155890844722732 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25600 through 25725.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (25600 + i + 1) *
      refinedSplineSample (66557 - (25600 + i) + 1)) = 43535099311784831997366894332358 := by
  have hc : boundaryPieceBlock 66557 25600 126 199 318 = 43535099311784831997366894332358 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25725. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66557 - (24704 + i) + 1)) = 310878532643066996153257739055090 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25726 through 25727.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (25726 + i + 1) *
      refinedSplineSample (66557 - (25726 + i) + 1)) = 702663296864019899162980563000 := by
  have hc : boundaryPieceBlock 66557 25726 2 199 317 = 702663296864019899162980563000 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25727. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66557 - (24704 + i) + 1)) = 311581195939931016052420719618090 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 24704 through 25727.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_384 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66557 - (24704 + i) + 1)) = 311581195939931016052420719618090 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
