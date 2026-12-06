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
/-- Verify the signed convolution on indices 23680 through 23805.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66557 - (23680 + i) + 1)) = 21401573236733237609330890575900 := by
  have hc : boundaryPieceBlock 66557 23680 126 184 333 = 21401573236733237609330890575900 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23806 through 23807.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (23806 + i + 1) *
      refinedSplineSample (66557 - (23806 + i) + 1)) = 350751349261722495332239384390 := by
  have hc : boundaryPieceBlock 66557 23806 2 184 332 = 350751349261722495332239384390 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 23807. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66557 - (23680 + i) + 1)) = 21752324585994960104663129960290 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23808 through 23933.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (23808 + i + 1) *
      refinedSplineSample (66557 - (23808 + i) + 1)) = 22801280972187725514894419831333 := by
  have hc : boundaryPieceBlock 66557 23808 126 185 332 = 22801280972187725514894419831333 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 23933. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66557 - (23680 + i) + 1)) = 44553605558182685619557549791623 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23934 through 23935.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (23934 + i + 1) *
      refinedSplineSample (66557 - (23934 + i) + 1)) = 373161377398042380049198050712 := by
  have hc : boundaryPieceBlock 66557 23934 2 185 331 = 373161377398042380049198050712 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 23935. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66557 - (23680 + i) + 1)) = 44926766935580727999606747842335 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23936 through 24061.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (23936 + i + 1) *
      refinedSplineSample (66557 - (23936 + i) + 1)) = 24224256521161613537209834610811 := by
  have hc : boundaryPieceBlock 66557 23936 126 186 331 = 24224256521161613537209834610811 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24061. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66557 - (23680 + i) + 1)) = 69151023456742341536816582453146 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24062 through 24063.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (24062 + i + 1) *
      refinedSplineSample (66557 - (24062 + i) + 1)) = 395917182824998145946704126338 := by
  have hc : boundaryPieceBlock 66557 24062 2 186 330 = 395917182824998145946704126338 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24063. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66557 - (23680 + i) + 1)) = 69546940639567339682763286579484 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24064 through 24189.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (24064 + i + 1) *
      refinedSplineSample (66557 - (24064 + i) + 1)) = 25667523165295319748381460662952 := by
  have hc : boundaryPieceBlock 66557 24064 126 187 330 = 25667523165295319748381460662952 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24189. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66557 - (23680 + i) + 1)) = 95214463804862659431144747242436 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24190 through 24191.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (24190 + i + 1) *
      refinedSplineSample (66557 - (24190 + i) + 1)) = 418971326510681178056705352392 := by
  have hc : boundaryPieceBlock 66557 24190 2 187 329 = 418971326510681178056705352392 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24191. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66557 - (23680 + i) + 1)) = 95633435131373340609201452594828 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24192 through 24317.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (24192 + i + 1) *
      refinedSplineSample (66557 - (24192 + i) + 1)) = 27128088808156801468469558062493 := by
  have hc : boundaryPieceBlock 66557 24192 126 188 329 = 27128088808156801468469558062493 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24317. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66557 - (23680 + i) + 1)) = 122761523939530142077671010657321 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24318 through 24319.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (24318 + i + 1) *
      refinedSplineSample (66557 - (24318 + i) + 1)) = 442276291942950927302273065392 := by
  have hc : boundaryPieceBlock 66557 24318 2 188 328 = 442276291942950927302273065392 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24319. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66557 - (23680 + i) + 1)) = 123203800231473093004973283722713 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24320 through 24445.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (24320 + i + 1) *
      refinedSplineSample (66557 - (24320 + i) + 1)) = 28602954555151266895522672868071 := by
  have hc : boundaryPieceBlock 66557 24320 126 189 328 = 28602954555151266895522672868071 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24445. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66557 - (23680 + i) + 1)) = 151806754786624359900495956590784 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24446 through 24447.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (24446 + i + 1) *
      refinedSplineSample (66557 - (24446 + i) + 1)) = 465784457953357401578667293159 := by
  have hc : boundaryPieceBlock 66557 24446 2 189 327 = 465784457953357401578667293159 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24447. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66557 - (23680 + i) + 1)) = 152272539244577717302074623883943 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24448 through 24573.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (24448 + i + 1) *
      refinedSplineSample (66557 - (24448 + i) + 1)) = 30089138762367460168869186352303 := by
  have hc : boundaryPieceBlock 66557 24448 126 190 327 = 30089138762367460168869186352303 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24573. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66557 - (23680 + i) + 1)) = 182361678006945177470943810236246 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24574 through 24575.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (24574 + i + 1) *
      refinedSplineSample (66557 - (24574 + i) + 1)) = 489448928529903227141287225977 := by
  have hc : boundaryPieceBlock 66557 24574 2 190 326 = 489448928529903227141287225977 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24575. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66557 - (23680 + i) + 1)) = 182851126935475080698085097462223 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24576 through 24701.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (24576 + i + 1) *
      refinedSplineSample (66557 - (24576 + i) + 1)) = 31583731493836090191352933355838 := by
  have hc : boundaryPieceBlock 66557 24576 126 191 326 = 31583731493836090191352933355838 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24701. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66557 - (23680 + i) + 1)) = 214434858429311170889438030818061 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24702 through 24703.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (24702 + i + 1) *
      refinedSplineSample (66557 - (24702 + i) + 1)) = 513224315855673190351152834218 := by
  have hc : boundaryPieceBlock 66557 24702 2 191 325 = 513224315855673190351152834218 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24703. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66557 - (23680 + i) + 1)) = 214948082745166844079789183652279 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 23680 through 24703.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_368 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66557 - (23680 + i) + 1)) = 214948082745166844079789183652279 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
