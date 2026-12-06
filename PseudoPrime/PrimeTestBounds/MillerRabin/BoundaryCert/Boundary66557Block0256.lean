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
/-- Verify the signed convolution on indices 16512 through 16637.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66557 - (16512 + i) + 1)) = 221912121230292098549147576783 := by
  have hc : boundaryPieceBlock 66557 16512 126 128 389 = 221912121230292098549147576783 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16638 through 16639.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (16638 + i + 1) *
      refinedSplineSample (66557 - (16638 + i) + 1)) = 3431602150075057012704134686 := by
  have hc : boundaryPieceBlock 66557 16638 2 128 388 = 3431602150075057012704134686 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 16639. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66557 - (16512 + i) + 1)) = 225343723380367155561851711469 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16640 through 16765.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (16640 + i + 1) *
      refinedSplineSample (66557 - (16640 + i) + 1)) = 207798211392695646333912307015 := by
  have hc : boundaryPieceBlock 66557 16640 126 129 388 = 207798211392695646333912307015 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 16765. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66557 - (16512 + i) + 1)) = 433141934773062801895764018484 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16766 through 16767.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (16766 + i + 1) *
      refinedSplineSample (66557 - (16766 + i) + 1)) = 3142736881933411049836862340 := by
  have hc : boundaryPieceBlock 66557 16766 2 129 387 = 3142736881933411049836862340 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 16767. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66557 - (16512 + i) + 1)) = 436284671654996212945600880824 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16768 through 16893.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (16768 + i + 1) *
      refinedSplineSample (66557 - (16768 + i) + 1)) = 185318014323064472813647197668 := by
  have hc : boundaryPieceBlock 66557 16768 126 130 387 = 185318014323064472813647197668 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 16893. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66557 - (16512 + i) + 1)) = 621602685978060685759248078492 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16894 through 16895.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (16894 + i + 1) *
      refinedSplineSample (66557 - (16894 + i) + 1)) = 2716817148501270855900151385 := by
  have hc : boundaryPieceBlock 66557 16894 2 130 386 = 2716817148501270855900151385 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 16895. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66557 - (16512 + i) + 1)) = 624319503126561956615148229877 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16896 through 17021.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (16896 + i + 1) *
      refinedSplineSample (66557 - (16896 + i) + 1)) = 154051644570573453028078581204 := by
  have hc : boundaryPieceBlock 66557 16896 126 131 386 = 154051644570573453028078581204 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17021. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66557 - (16512 + i) + 1)) = 778371147697135409643226811081 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17022 through 17023.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (17022 + i + 1) *
      refinedSplineSample (66557 - (17022 + i) + 1)) = 2149669458932982073124375427 := by
  have hc : boundaryPieceBlock 66557 17022 2 131 385 = 2149669458932982073124375427 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17023. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66557 - (16512 + i) + 1)) = 780520817156068391716351186508 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17024 through 17149.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (17024 + i + 1) *
      refinedSplineSample (66557 - (17024 + i) + 1)) = 113829651967967579641809272356 := by
  have hc : boundaryPieceBlock 66557 17024 126 132 385 = 113829651967967579641809272356 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17149. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66557 - (16512 + i) + 1)) = 894350469124035971358160458864 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17150 through 17151.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (17150 + i + 1) *
      refinedSplineSample (66557 - (17150 + i) + 1)) = 1439722936692763891759070980 := by
  have hc : boundaryPieceBlock 66557 17150 2 132 384 = 1439722936692763891759070980 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17151. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66557 - (16512 + i) + 1)) = 895790192060728735249919529844 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17152 through 17277.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (17152 + i + 1) *
      refinedSplineSample (66557 - (17152 + i) + 1)) = 64568254511174408236890058562 := by
  have hc : boundaryPieceBlock 66557 17152 126 133 384 = 64568254511174408236890058562 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17277. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66557 - (16512 + i) + 1)) = 960358446571903143486809588406 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17278 through 17279.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (17278 + i + 1) *
      refinedSplineSample (66557 - (17278 + i) + 1)) = 586079590138550080177797892 := by
  have hc : boundaryPieceBlock 66557 17278 2 133 383 = 586079590138550080177797892 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17279. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66557 - (16512 + i) + 1)) = 960944526162041693566987386298 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17280 through 17405.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (17280 + i + 1) *
      refinedSplineSample (66557 - (17280 + i) + 1)) = 6363050460030563494689289235 := by
  have hc : boundaryPieceBlock 66557 17280 126 134 383 = 6363050460030563494689289235 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17405. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66557 - (16512 + i) + 1)) = 967307576622072257061676675533 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17406 through 17407.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (17406 + i + 1) *
      refinedSplineSample (66557 - (17406 + i) + 1)) = -407105435267527093292849868 := by
  have hc : boundaryPieceBlock 66557 17406 2 134 382 = -407105435267527093292849868 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17407. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66557 - (16512 + i) + 1)) = 966900471186804729968383825665 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17408 through 17533.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (17408 + i + 1) *
      refinedSplineSample (66557 - (17408 + i) + 1)) = -60424619000529354415496253022 := by
  have hc : boundaryPieceBlock 66557 17408 126 135 382 = -60424619000529354415496253022 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17533. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66557 - (16512 + i) + 1)) = 906475852186275375552887572643 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17534 through 17535.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (17534 + i + 1) *
      refinedSplineSample (66557 - (17534 + i) + 1)) = -1532715471677052728654359462 := by
  have hc : boundaryPieceBlock 66557 17534 2 135 381 = -1532715471677052728654359462 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17535. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66557 - (16512 + i) + 1)) = 904943136714598322824233213181 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 16512 through 17535.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_256 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66557 - (16512 + i) + 1)) = 904943136714598322824233213181 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
