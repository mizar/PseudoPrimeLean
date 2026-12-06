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
/-- Verify the signed convolution on indices 42112 through 42237.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66557 - (42112 + i) + 1)) = 28602954555151266895522672868071 := by
  have hc : boundaryPieceBlock 66557 42112 126 328 189 = 28602954555151266895522672868071 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42238 through 42239.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (42238 + i + 1) *
      refinedSplineSample (66557 - (42238 + i) + 1)) = 442276291942950927302273065392 := by
  have hc : boundaryPieceBlock 66557 42238 2 328 188 = 442276291942950927302273065392 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42239. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66557 - (42112 + i) + 1)) = 29045230847094217822824945933463 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42240 through 42365.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (42240 + i + 1) *
      refinedSplineSample (66557 - (42240 + i) + 1)) = 27128088808156801468469558062493 := by
  have hc : boundaryPieceBlock 66557 42240 126 329 188 = 27128088808156801468469558062493 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42365. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66557 - (42112 + i) + 1)) = 56173319655251019291294503995956 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42366 through 42367.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (42366 + i + 1) *
      refinedSplineSample (66557 - (42366 + i) + 1)) = 418971326510681178056705352392 := by
  have hc : boundaryPieceBlock 66557 42366 2 329 187 = 418971326510681178056705352392 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42367. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66557 - (42112 + i) + 1)) = 56592290981761700469351209348348 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42368 through 42493.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (42368 + i + 1) *
      refinedSplineSample (66557 - (42368 + i) + 1)) = 25667523165295319748381460662952 := by
  have hc : boundaryPieceBlock 66557 42368 126 330 187 = 25667523165295319748381460662952 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42493. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66557 - (42112 + i) + 1)) = 82259814147057020217732670011300 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42494 through 42495.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (42494 + i + 1) *
      refinedSplineSample (66557 - (42494 + i) + 1)) = 395917182824998145946704126338 := by
  have hc : boundaryPieceBlock 66557 42494 2 330 186 = 395917182824998145946704126338 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42495. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66557 - (42112 + i) + 1)) = 82655731329882018363679374137638 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42496 through 42621.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (42496 + i + 1) *
      refinedSplineSample (66557 - (42496 + i) + 1)) = 24224256521161613537209834610811 := by
  have hc : boundaryPieceBlock 66557 42496 126 331 186 = 24224256521161613537209834610811 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42621. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66557 - (42112 + i) + 1)) = 106879987851043631900889208748449 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42622 through 42623.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (42622 + i + 1) *
      refinedSplineSample (66557 - (42622 + i) + 1)) = 373161377398042380049198050712 := by
  have hc : boundaryPieceBlock 66557 42622 2 331 185 = 373161377398042380049198050712 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42623. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66557 - (42112 + i) + 1)) = 107253149228441674280938406799161 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42624 through 42749.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (42624 + i + 1) *
      refinedSplineSample (66557 - (42624 + i) + 1)) = 22801280972187725514894419831333 := by
  have hc : boundaryPieceBlock 66557 42624 126 332 185 = 22801280972187725514894419831333 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42749. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66557 - (42112 + i) + 1)) = 130054430200629399795832826630494 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42750 through 42751.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (42750 + i + 1) *
      refinedSplineSample (66557 - (42750 + i) + 1)) = 350751349261722495332239384390 := by
  have hc : boundaryPieceBlock 66557 42750 2 332 184 = 350751349261722495332239384390 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42751. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66557 - (42112 + i) + 1)) = 130405181549891122291165066014884 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42752 through 42877.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (42752 + i + 1) *
      refinedSplineSample (66557 - (42752 + i) + 1)) = 21401573236733237609330890575900 := by
  have hc : boundaryPieceBlock 66557 42752 126 333 184 = 21401573236733237609330890575900 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42877. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66557 - (42112 + i) + 1)) = 151806754786624359900495956590784 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42878 through 42879.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (42878 + i + 1) *
      refinedSplineSample (66557 - (42878 + i) + 1)) = 328734065996236774815585055452 := by
  have hc : boundaryPieceBlock 66557 42878 2 333 183 = 328734065996236774815585055452 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42879. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66557 - (42112 + i) + 1)) = 152135488852620596675311541646236 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42880 through 43005.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (42880 + i + 1) *
      refinedSplineSample (66557 - (42880 + i) + 1)) = 20028058618987897398398939280116 := by
  have hc : boundaryPieceBlock 66557 42880 126 334 183 = 20028058618987897398398939280116 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 43005. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66557 - (42112 + i) + 1)) = 172163547471608494073710480926352 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43006 through 43007.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (43006 + i + 1) *
      refinedSplineSample (66557 - (43006 + i) + 1)) = 307155340817475030431983934415 := by
  have hc : boundaryPieceBlock 66557 43006 2 334 182 = 307155340817475030431983934415 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 43007. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66557 - (42112 + i) + 1)) = 172470702812425969104142464860767 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43008 through 43133.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (43008 + i + 1) *
      refinedSplineSample (66557 - (43008 + i) + 1)) = 18683578263001098936268738552362 := by
  have hc : boundaryPieceBlock 66557 43008 126 335 182 = 18683578263001098936268738552362 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 43133. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66557 - (42112 + i) + 1)) = 191154281075427068040411203413129 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43134 through 43135.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (43134 + i + 1) *
      refinedSplineSample (66557 - (43134 + i) + 1)) = 286059487557867216039667443778 := by
  have hc : boundaryPieceBlock 66557 43134 2 335 181 = 286059487557867216039667443778 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 43135. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66557 - (42112 + i) + 1)) = 191440340562984935256450870856907 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 42112 through 43135.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_656 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66557 - (42112 + i) + 1)) = 191440340562984935256450870856907 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
