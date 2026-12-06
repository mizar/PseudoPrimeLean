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
/-- Verify the signed convolution on indices 55424 through 55551.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66559 - (55424 + i) + 1)) = 651681948355961931966162440 := by
  have hc : boundaryPieceBlock 66559 55424 128 432 85 = 651681948355961931966162440 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55552 through 55679.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (55552 + i + 1) *
      refinedSplineSample (66559 - (55552 + i) + 1)) = 713441993122974301331625484 := by
  have hc : boundaryPieceBlock 66559 55552 128 433 84 = 713441993122974301331625484 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 55679. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66559 - (55424 + i) + 1)) = 1365123941478936233297787924 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55680 through 55807.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (55680 + i + 1) *
      refinedSplineSample (66559 - (55680 + i) + 1)) = 933566695213018814628099246 := by
  have hc : boundaryPieceBlock 66559 55680 128 434 83 = 933566695213018814628099246 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 55807. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66559 - (55424 + i) + 1)) = 2298690636691955047925887170 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55808 through 55935.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (55808 + i + 1) *
      refinedSplineSample (66559 - (55808 + i) + 1)) = 1252297156561989840419057938 := by
  have hc : boundaryPieceBlock 66559 55808 128 435 82 = 1252297156561989840419057938 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 55935. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66559 - (55424 + i) + 1)) = 3550987793253944888344945108 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55936 through 56063.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (55936 + i + 1) *
      refinedSplineSample (66559 - (55936 + i) + 1)) = 1603307265275394269986518210 := by
  have hc : boundaryPieceBlock 66559 55936 128 436 81 = 1603307265275394269986518210 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56063. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66559 - (55424 + i) + 1)) = 5154295058529339158331463318 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56064 through 56191.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (56064 + i + 1) *
      refinedSplineSample (66559 - (56064 + i) + 1)) = 1931677348430439718738343617 := by
  have hc : boundaryPieceBlock 66559 56064 128 437 80 = 1931677348430439718738343617 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56191. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66559 - (55424 + i) + 1)) = 7085972406959778877069806935 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56192 through 56319.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (56192 + i + 1) *
      refinedSplineSample (66559 - (56192 + i) + 1)) = 2196916056063590007112758459 := by
  have hc : boundaryPieceBlock 66559 56192 128 438 79 = 2196916056063590007112758459 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56319. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66559 - (55424 + i) + 1)) = 9282888463023368884182565394 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56320 through 56447.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (56320 + i + 1) *
      refinedSplineSample (66559 - (56320 + i) + 1)) = 2349645177330252225645128485 := by
  have hc : boundaryPieceBlock 66559 56320 128 439 78 = 2349645177330252225645128485 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56447. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66559 - (55424 + i) + 1)) = 11632533640353621109827693879 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56448 through 56575.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66559 - (56448 + i) + 1)) = 2346671646338952814892405361 := by
  have hc : boundaryPieceBlock 66559 56448 128 440 77 = 2346671646338952814892405361 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56575. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66559 - (55424 + i) + 1)) = 13979205286692573924720099240 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56576 through 56703.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (56576 + i + 1) *
      refinedSplineSample (66559 - (56576 + i) + 1)) = 2189473549466049454144861698 := by
  have hc : boundaryPieceBlock 66559 56576 128 441 76 = 2189473549466049454144861698 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56703. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66559 - (55424 + i) + 1)) = 16168678836158623378864960938 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56704 through 56831.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (56704 + i + 1) *
      refinedSplineSample (66559 - (56704 + i) + 1)) = 1910572222421742676952092713 := by
  have hc : boundaryPieceBlock 66559 56704 128 442 75 = 1910572222421742676952092713 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56831. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66559 - (55424 + i) + 1)) = 18079251058580366055817053651 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56832 through 56959.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (56832 + i + 1) *
      refinedSplineSample (66559 - (56832 + i) + 1)) = 1553117440666896086576033870 := by
  have hc : boundaryPieceBlock 66559 56832 128 443 74 = 1553117440666896086576033870 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56959. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66559 - (55424 + i) + 1)) = 19632368499247262142393087521 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56960 through 57087.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (56960 + i + 1) *
      refinedSplineSample (66559 - (56960 + i) + 1)) = 1143253465549147195621808883 := by
  have hc : boundaryPieceBlock 66559 56960 128 444 73 = 1143253465549147195621808883 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 57087. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66559 - (55424 + i) + 1)) = 20775621964796409338014896404 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57088 through 57215.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (57088 + i + 1) *
      refinedSplineSample (66559 - (57088 + i) + 1)) = 705200926506398647220950554 := by
  have hc : boundaryPieceBlock 66559 57088 128 445 72 = 705200926506398647220950554 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 57215. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66559 - (55424 + i) + 1)) = 21480822891302807985235846958 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57216 through 57343.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (57216 + i + 1) *
      refinedSplineSample (66559 - (57216 + i) + 1)) = 300136851113741071265168459 := by
  have hc : boundaryPieceBlock 66559 57216 128 446 71 = 300136851113741071265168459 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 57343. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66559 - (55424 + i) + 1)) = 21780959742416549056501015417 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57344 through 57471.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (57344 + i + 1) *
      refinedSplineSample (66559 - (57344 + i) + 1)) = 3158705094649184280452303 := by
  have hc : boundaryPieceBlock 66559 57344 128 447 70 = 3158705094649184280452303 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 57471. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66559 - (55424 + i) + 1)) = 21784118447511198240781467720 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 55424 through 57471.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_432 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66559 - (55424 + i) + 1)) = 21784118447511198240781467720 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
