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
/-- Verify the signed convolution on indices 28800 through 28927.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66559 - (28800 + i) + 1)) = 76050393723743378664408799208465 := by
  have hc : boundaryPieceBlock 66559 28800 128 224 293 = 76050393723743378664408799208465 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28928 through 29055.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (28928 + i + 1) *
      refinedSplineSample (66559 - (28928 + i) + 1)) = 77060195644162462921830222398115 := by
  have hc : boundaryPieceBlock 66559 28928 128 225 292 = 77060195644162462921830222398115 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29055. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66559 - (28800 + i) + 1)) = 153110589367905841586239021606580 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29056 through 29183.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (29056 + i + 1) *
      refinedSplineSample (66559 - (29056 + i) + 1)) = 78047190562781987439890962645606 := by
  have hc : boundaryPieceBlock 66559 29056 128 226 291 = 78047190562781987439890962645606 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29183. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66559 - (28800 + i) + 1)) = 231157779930687829026129984252186 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29184 through 29311.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (29184 + i + 1) *
      refinedSplineSample (66559 - (29184 + i) + 1)) = 79010895846041171032476462615571 := by
  have hc : boundaryPieceBlock 66559 29184 128 227 290 = 79010895846041171032476462615571 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29311. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66559 - (28800 + i) + 1)) = 310168675776729000058606446867757 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29312 through 29439.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (29312 + i + 1) *
      refinedSplineSample (66559 - (29312 + i) + 1)) = 79950796978035538214000429317578 := by
  have hc : boundaryPieceBlock 66559 29312 128 228 289 = 79950796978035538214000429317578 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29439. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66559 - (28800 + i) + 1)) = 390119472754764538272606876185335 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29440 through 29567.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (29440 + i + 1) *
      refinedSplineSample (66559 - (29440 + i) + 1)) = 80866372493388169473770147028089 := by
  have hc : boundaryPieceBlock 66559 29440 128 229 288 = 80866372493388169473770147028089 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29567. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66559 - (28800 + i) + 1)) = 470985845248152707746377023213424 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29568 through 29695.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (29568 + i + 1) *
      refinedSplineSample (66559 - (29568 + i) + 1)) = 81757086257718560219905646884143 := by
  have hc : boundaryPieceBlock 66559 29568 128 230 287 = 81757086257718560219905646884143 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29695. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66559 - (28800 + i) + 1)) = 552742931505871267966282670097567 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29696 through 29823.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (29696 + i + 1) *
      refinedSplineSample (66559 - (29696 + i) + 1)) = 82622367811913309181454473542265 := by
  have hc : boundaryPieceBlock 66559 29696 128 231 286 = 82622367811913309181454473542265 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29823. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66559 - (28800 + i) + 1)) = 635365299317784577147737143639832 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29824 through 29951.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66559 - (29824 + i) + 1)) = 83461642134547180077769734727782 := by
  have hc : boundaryPieceBlock 66559 29824 128 232 285 = 83461642134547180077769734727782 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29951. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66559 - (28800 + i) + 1)) = 718826941452331757225506878367614 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29952 through 30079.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (29952 + i + 1) *
      refinedSplineSample (66559 - (29952 + i) + 1)) = 84274337123312098546302798634437 := by
  have hc : boundaryPieceBlock 66559 29952 128 233 284 = 84274337123312098546302798634437 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 30079. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66559 - (28800 + i) + 1)) = 803101278575643855771809677002051 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30080 through 30207.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (30080 + i + 1) *
      refinedSplineSample (66559 - (30080 + i) + 1)) = 85059880112787697365089125192895 := by
  have hc : boundaryPieceBlock 66559 30080 128 234 283 = 85059880112787697365089125192895 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 30207. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66559 - (28800 + i) + 1)) = 888161158688431553136898802194946 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30208 through 30335.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (30208 + i + 1) *
      refinedSplineSample (66559 - (30208 + i) + 1)) = 85817698951992427173505642670128 := by
  have hc : boundaryPieceBlock 66559 30208 128 235 282 = 85817698951992427173505642670128 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 30335. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66559 - (28800 + i) + 1)) = 973978857640423980310404444865074 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30336 through 30463.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (30336 + i + 1) *
      refinedSplineSample (66559 - (30336 + i) + 1)) = 86547250934500830969712995930679 := by
  have hc : boundaryPieceBlock 66559 30336 128 236 281 = 86547250934500830969712995930679 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 30463. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66559 - (28800 + i) + 1)) = 1060526108574924811280117440795753 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30464 through 30591.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (30464 + i + 1) *
      refinedSplineSample (66559 - (30464 + i) + 1)) = 87248039421255863971929133081173 := by
  have hc : boundaryPieceBlock 66559 30464 128 237 280 = 87248039421255863971929133081173 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 30591. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66559 - (28800 + i) + 1)) = 1147774147996180675252046573876926 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30592 through 30719.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (30592 + i + 1) *
      refinedSplineSample (66559 - (30592 + i) + 1)) = 87919577153395815668797054618793 := by
  have hc : boundaryPieceBlock 66559 30592 128 238 279 = 87919577153395815668797054618793 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 30719. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66559 - (28800 + i) + 1)) = 1235693725149576490920843628495719 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30720 through 30847.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (30720 + i + 1) *
      refinedSplineSample (66559 - (30720 + i) + 1)) = 88561401637591528438953995369395 := by
  have hc : boundaryPieceBlock 66559 30720 128 239 278 = 88561401637591528438953995369395 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 30847. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66559 - (28800 + i) + 1)) = 1324255126787168019359797623865114 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 28800 through 30847.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_224 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66559 - (28800 + i) + 1)) = 1324255126787168019359797623865114 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
