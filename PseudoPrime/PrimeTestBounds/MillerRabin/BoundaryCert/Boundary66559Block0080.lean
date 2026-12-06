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
/-- Verify the signed convolution on indices 10368 through 10495.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66559 - (10368 + i) + 1)) = 1931677348430439718738343617 := by
  have hc : boundaryPieceBlock 66559 10368 128 80 437 = 1931677348430439718738343617 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10496 through 10623.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (10496 + i + 1) *
      refinedSplineSample (66559 - (10496 + i) + 1)) = 1603307265275394269986518210 := by
  have hc : boundaryPieceBlock 66559 10496 128 81 436 = 1603307265275394269986518210 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 10623. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66559 - (10368 + i) + 1)) = 3534984613705833988724861827 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10624 through 10751.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (10624 + i + 1) *
      refinedSplineSample (66559 - (10624 + i) + 1)) = 1252297156561989840419057938 := by
  have hc : boundaryPieceBlock 66559 10624 128 82 435 = 1252297156561989840419057938 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 10751. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66559 - (10368 + i) + 1)) = 4787281770267823829143919765 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10752 through 10879.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (10752 + i + 1) *
      refinedSplineSample (66559 - (10752 + i) + 1)) = 933566695213018814628099246 := by
  have hc : boundaryPieceBlock 66559 10752 128 83 434 = 933566695213018814628099246 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 10879. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66559 - (10368 + i) + 1)) = 5720848465480842643772019011 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10880 through 11007.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (10880 + i + 1) *
      refinedSplineSample (66559 - (10880 + i) + 1)) = 713441993122974301331625484 := by
  have hc : boundaryPieceBlock 66559 10880 128 84 433 = 713441993122974301331625484 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11007. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66559 - (10368 + i) + 1)) = 6434290458603816945103644495 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11008 through 11135.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (11008 + i + 1) *
      refinedSplineSample (66559 - (11008 + i) + 1)) = 651681948355961931966162440 := by
  have hc : boundaryPieceBlock 66559 11008 128 85 432 = 651681948355961931966162440 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11135. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66559 - (10368 + i) + 1)) = 7085972406959778877069806935 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11136 through 11263.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (11136 + i + 1) *
      refinedSplineSample (66559 - (11136 + i) + 1)) = 806216923843693994397225917 := by
  have hc : boundaryPieceBlock 66559 11136 128 86 431 = 806216923843693994397225917 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11263. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66559 - (10368 + i) + 1)) = 7892189330803472871467032852 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11264 through 11391.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (11264 + i + 1) *
      refinedSplineSample (66559 - (11264 + i) + 1)) = 1219093581821191505364128003 := by
  have hc : boundaryPieceBlock 66559 11264 128 87 430 = 1219093581821191505364128003 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11391. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66559 - (10368 + i) + 1)) = 9111282912624664376831160855 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11392 through 11519.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66559 - (11392 + i) + 1)) = 1915108462860601356015199378 := by
  have hc : boundaryPieceBlock 66559 11392 128 88 429 = 1915108462860601356015199378 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11519. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66559 - (10368 + i) + 1)) = 11026391375485265732846360233 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11520 through 11647.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (11520 + i + 1) *
      refinedSplineSample (66559 - (11520 + i) + 1)) = 2913427600539223604043677917 := by
  have hc : boundaryPieceBlock 66559 11520 128 89 428 = 2913427600539223604043677917 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11647. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66559 - (10368 + i) + 1)) = 13939818976024489336890038150 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11648 through 11775.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (11648 + i + 1) *
      refinedSplineSample (66559 - (11648 + i) + 1)) = 4191230987720359411527768892 := by
  have hc : boundaryPieceBlock 66559 11648 128 90 427 = 4191230987720359411527768892 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11775. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66559 - (10368 + i) + 1)) = 18131049963744848748417807042 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11776 through 11903.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (11776 + i + 1) *
      refinedSplineSample (66559 - (11776 + i) + 1)) = 5687845248790836483164319459 := by
  have hc : boundaryPieceBlock 66559 11776 128 91 426 = 5687845248790836483164319459 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11903. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66559 - (10368 + i) + 1)) = 23818895212535685231582126501 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11904 through 12031.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (11904 + i + 1) *
      refinedSplineSample (66559 - (11904 + i) + 1)) = 7325457337135142033214224576 := by
  have hc : boundaryPieceBlock 66559 11904 128 92 425 = 7325457337135142033214224576 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 12031. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66559 - (10368 + i) + 1)) = 31144352549670827264796351077 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12032 through 12159.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (12032 + i + 1) *
      refinedSplineSample (66559 - (12032 + i) + 1)) = 9002949687483029695220781679 := by
  have hc : boundaryPieceBlock 66559 12032 128 93 424 = 9002949687483029695220781679 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 12159. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66559 - (10368 + i) + 1)) = 40147302237153856960017132756 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12160 through 12287.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (12160 + i + 1) *
      refinedSplineSample (66559 - (12160 + i) + 1)) = 10605408929646286430485468239 := by
  have hc : boundaryPieceBlock 66559 12160 128 94 423 = 10605408929646286430485468239 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 12287. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66559 - (10368 + i) + 1)) = 50752711166800143390502600995 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12288 through 12415.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (12288 + i + 1) *
      refinedSplineSample (66559 - (12288 + i) + 1)) = 12008665486349966110699516800 := by
  have hc : boundaryPieceBlock 66559 12288 128 95 422 = 12008665486349966110699516800 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 12415. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66559 - (10368 + i) + 1)) = 62761376653150109501202117795 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 10368 through 12415.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_80 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66559 - (10368 + i) + 1)) = 62761376653150109501202117795 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
