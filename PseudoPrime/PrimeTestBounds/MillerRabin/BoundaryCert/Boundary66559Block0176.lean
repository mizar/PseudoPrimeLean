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
/-- Verify the signed convolution on indices 22656 through 22783.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66559 - (22656 + i) + 1)) = 11557730814289126343697318018673 := by
  have hc : boundaryPieceBlock 66559 22656 128 176 341 = 11557730814289126343697318018673 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22784 through 22911.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (22784 + i + 1) *
      refinedSplineSample (66559 - (22784 + i) + 1)) = 12693808816464627499823285249493 := by
  have hc : boundaryPieceBlock 66559 22784 128 177 340 = 12693808816464627499823285249493 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 22911. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66559 - (22656 + i) + 1)) = 24251539630753753843520603268166 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22912 through 23039.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (22912 + i + 1) *
      refinedSplineSample (66559 - (22912 + i) + 1)) = 13873683879142479346931221210326 := by
  have hc : boundaryPieceBlock 66559 22912 128 178 339 = 13873683879142479346931221210326 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23039. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66559 - (22656 + i) + 1)) = 38125223509896233190451824478492 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23040 through 23167.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (23040 + i + 1) *
      refinedSplineSample (66559 - (23040 + i) + 1)) = 15095425019505613953584706806322 := by
  have hc : boundaryPieceBlock 66559 23040 128 179 338 = 15095425019505613953584706806322 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23167. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66559 - (22656 + i) + 1)) = 53220648529401847144036531284814 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23168 through 23295.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (23168 + i + 1) *
      refinedSplineSample (66559 - (23168 + i) + 1)) = 16356895237892985123417298058549 := by
  have hc : boundaryPieceBlock 66559 23168 128 180 337 = 16356895237892985123417298058549 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23295. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66559 - (22656 + i) + 1)) = 69577543767294832267453829343363 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23296 through 23423.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (23296 + i + 1) *
      refinedSplineSample (66559 - (23296 + i) + 1)) = 17655761011280477598300864420348 := by
  have hc : boundaryPieceBlock 66559 23296 128 181 336 = 17655761011280477598300864420348 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23423. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66559 - (22656 + i) + 1)) = 87233304778575309865754693763711 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23424 through 23551.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (23424 + i + 1) *
      refinedSplineSample (66559 - (23424 + i) + 1)) = 18989523126591556382716370581759 := by
  have hc : boundaryPieceBlock 66559 23424 128 182 335 = 18989523126591556382716370581759 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23551. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66559 - (22656 + i) + 1)) = 106222827905166866248471064345470 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23552 through 23679.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (23552 + i + 1) *
      refinedSplineSample (66559 - (23552 + i) + 1)) = 20355538851178596733802288442957 := by
  have hc : boundaryPieceBlock 66559 23552 128 183 334 = 20355538851178596733802288442957 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23679. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66559 - (22656 + i) + 1)) = 126578366756345462982273352788427 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23680 through 23807.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66559 - (23680 + i) + 1)) = 21751032071433132313551398301392 := by
  have hc : boundaryPieceBlock 66559 23680 128 184 333 = 21751032071433132313551398301392 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23807. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66559 - (22656 + i) + 1)) = 148329398827778595295824751089819 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23808 through 23935.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (23808 + i + 1) *
      refinedSplineSample (66559 - (23808 + i) + 1)) = 23173116205937455130892421957003 := by
  have hc : boundaryPieceBlock 66559 23808 128 185 332 = 23173116205937455130892421957003 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23935. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66559 - (22656 + i) + 1)) = 171502515033716050426717173046822 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23936 through 24063.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (23936 + i + 1) *
      refinedSplineSample (66559 - (23936 + i) + 1)) = 24618819319827863445064862366510 := by
  have hc : boundaryPieceBlock 66559 23936 128 186 331 = 24618819319827863445064862366510 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 24063. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66559 - (22656 + i) + 1)) = 196121334353543913871782035413332 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24064 through 24191.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (24064 + i + 1) *
      refinedSplineSample (66559 - (24064 + i) + 1)) = 26085117552289326569451929860484 := by
  have hc : boundaryPieceBlock 66559 24064 128 187 330 = 26085117552289326569451929860484 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 24191. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66559 - (22656 + i) + 1)) = 222206451905833240441233965273816 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24192 through 24319.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (24192 + i + 1) *
      refinedSplineSample (66559 - (24192 + i) + 1)) = 27568971547712612464139595173298 := by
  have hc : boundaryPieceBlock 66559 24192 128 188 329 = 27568971547712612464139595173298 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 24319. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66559 - (22656 + i) + 1)) = 249775423453545852905373560447114 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24320 through 24447.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (24320 + i + 1) *
      refinedSplineSample (66559 - (24320 + i) + 1)) = 29067335000671985947431633386904 := by
  have hc : boundaryPieceBlock 66559 24320 128 189 328 = 29067335000671985947431633386904 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 24447. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66559 - (22656 + i) + 1)) = 278842758454217838852805193834018 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24448 through 24575.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (24448 + i + 1) *
      refinedSplineSample (66559 - (24448 + i) + 1)) = 30577179537604561030440073757932 := by
  have hc : boundaryPieceBlock 66559 24448 128 190 327 = 30577179537604561030440073757932 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 24575. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66559 - (22656 + i) + 1)) = 309419937991822399883245267591950 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24576 through 24703.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (24576 + i + 1) *
      refinedSplineSample (66559 - (24576 + i) + 1)) = 32095549962436616419864752258846 := by
  have hc : boundaryPieceBlock 66559 24576 128 191 326 = 32095549962436616419864752258846 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 24703. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66559 - (22656 + i) + 1)) = 341515487954259016303110019850796 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 22656 through 24703.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_176 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66559 - (22656 + i) + 1)) = 341515487954259016303110019850796 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
