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
/-- Verify the signed convolution on indices 34944 through 35071.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66559 - (34944 + i) + 1)) = 91768564906252160120258782635199 := by
  have hc : boundaryPieceBlock 66559 34944 128 272 245 = 91768564906252160120258782635199 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35072 through 35199.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (35072 + i + 1) *
      refinedSplineSample (66559 - (35072 + i) + 1)) = 91312126741796258438016431239089 := by
  have hc : boundaryPieceBlock 66559 35072 128 273 244 = 91312126741796258438016431239089 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35199. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66559 - (34944 + i) + 1)) = 183080691648048418558275213874288 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35200 through 35327.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (35200 + i + 1) *
      refinedSplineSample (66559 - (35200 + i) + 1)) = 90824121240971765779465042751580 := by
  have hc : boundaryPieceBlock 66559 35200 128 274 243 = 90824121240971765779465042751580 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35327. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66559 - (34944 + i) + 1)) = 273904812889020184337740256625868 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35328 through 35455.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (35328 + i + 1) *
      refinedSplineSample (66559 - (35328 + i) + 1)) = 90304772301424788787870553542494 := by
  have hc : boundaryPieceBlock 66559 35328 128 275 242 = 90304772301424788787870553542494 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35455. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66559 - (34944 + i) + 1)) = 364209585190444973125610810168362 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35456 through 35583.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (35456 + i + 1) *
      refinedSplineSample (66559 - (35456 + i) + 1)) = 89754337297951429320509433223526 := by
  have hc : boundaryPieceBlock 66559 35456 128 276 241 = 89754337297951429320509433223526 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35583. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66559 - (34944 + i) + 1)) = 453963922488396402446120243391888 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35584 through 35711.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (35584 + i + 1) *
      refinedSplineSample (66559 - (35584 + i) + 1)) = 89173107442737604525001854826820 := by
  have hc : boundaryPieceBlock 66559 35584 128 277 240 = 89173107442737604525001854826820 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35711. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66559 - (34944 + i) + 1)) = 543137029931134006971122098218708 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35712 through 35839.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (35712 + i + 1) *
      refinedSplineSample (66559 - (35712 + i) + 1)) = 88561401637591528438953995369395 := by
  have hc : boundaryPieceBlock 66559 35712 128 278 239 = 88561401637591528438953995369395 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35839. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66559 - (34944 + i) + 1)) = 631698431568725535410076093588103 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35840 through 35967.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (35840 + i + 1) *
      refinedSplineSample (66559 - (35840 + i) + 1)) = 87919577153395815668797054618793 := by
  have hc : boundaryPieceBlock 66559 35840 128 279 238 = 87919577153395815668797054618793 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35967. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66559 - (34944 + i) + 1)) = 719618008722121351078873148206896 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35968 through 36095.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66559 - (35968 + i) + 1)) = 87248039421255863971929133081173 := by
  have hc : boundaryPieceBlock 66559 35968 128 280 237 = 87248039421255863971929133081173 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 36095. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66559 - (34944 + i) + 1)) = 806866048143377215050802281288069 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36096 through 36223.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (36096 + i + 1) *
      refinedSplineSample (66559 - (36096 + i) + 1)) = 86547250934500830969712995930679 := by
  have hc : boundaryPieceBlock 66559 36096 128 281 236 = 86547250934500830969712995930679 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 36223. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66559 - (34944 + i) + 1)) = 893413299077878046020515277218748 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36224 through 36351.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (36224 + i + 1) *
      refinedSplineSample (66559 - (36224 + i) + 1)) = 85817698951992427173505642670128 := by
  have hc : boundaryPieceBlock 66559 36224 128 282 235 = 85817698951992427173505642670128 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 36351. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66559 - (34944 + i) + 1)) = 979230998029870473194020919888876 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36352 through 36479.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (36352 + i + 1) *
      refinedSplineSample (66559 - (36352 + i) + 1)) = 85059880112787697365089125192895 := by
  have hc : boundaryPieceBlock 66559 36352 128 283 234 = 85059880112787697365089125192895 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 36479. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66559 - (34944 + i) + 1)) = 1064290878142658170559110045081771 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36480 through 36607.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (36480 + i + 1) *
      refinedSplineSample (66559 - (36480 + i) + 1)) = 84274337123312098546302798634437 := by
  have hc : boundaryPieceBlock 66559 36480 128 284 233 = 84274337123312098546302798634437 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 36607. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66559 - (34944 + i) + 1)) = 1148565215265970269105412843716208 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36608 through 36735.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (36608 + i + 1) *
      refinedSplineSample (66559 - (36608 + i) + 1)) = 83461642134547180077769734727782 := by
  have hc : boundaryPieceBlock 66559 36608 128 285 232 = 83461642134547180077769734727782 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 36735. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66559 - (34944 + i) + 1)) = 1232026857400517449183182578443990 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36736 through 36863.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (36736 + i + 1) *
      refinedSplineSample (66559 - (36736 + i) + 1)) = 82622367811913309181454473542265 := by
  have hc : boundaryPieceBlock 66559 36736 128 286 231 = 82622367811913309181454473542265 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 36863. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66559 - (34944 + i) + 1)) = 1314649225212430758364637051986255 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36864 through 36991.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (36864 + i + 1) *
      refinedSplineSample (66559 - (36864 + i) + 1)) = 81757086257718560219905646884143 := by
  have hc : boundaryPieceBlock 66559 36864 128 287 230 = 81757086257718560219905646884143 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 36991. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66559 - (34944 + i) + 1)) = 1396406311470149318584542698870398 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 34944 through 36991.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_272 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66559 - (34944 + i) + 1)) = 1396406311470149318584542698870398 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
