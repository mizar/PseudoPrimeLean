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

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29824 through 29948.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66556 - (29824 + i) + 1)) = 81490951061697953228586838936872 := by
  have hc : boundaryPieceBlock 66556 29824 125 232 285 = 81490951061697953228586838936872 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29949 through 29951.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (29949 + i + 1) *
      refinedSplineSample (66556 - (29949 + i) + 1)) = 1965410229641322336593027020120 := by
  have hc : boundaryPieceBlock 66556 29949 3 232 284 = 1965410229641322336593027020120 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 29951. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66556 - (29824 + i) + 1)) = 83456361291339275565179865956992 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29952 through 30076.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (29952 + i + 1) *
      refinedSplineSample (66556 - (29952 + i) + 1)) = 82284592096398957846589828792080 := by
  have hc : boundaryPieceBlock 66556 29952 125 233 284 = 82284592096398957846589828792080 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30076. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66556 - (29824 + i) + 1)) = 165740953387738233411769694749072 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30077 through 30079.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (30077 + i + 1) *
      refinedSplineSample (66556 - (30077 + i) + 1)) = 1984141640626027818041421635981 := by
  have hc : boundaryPieceBlock 66556 30077 3 233 283 = 1984141640626027818041421635981 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30079. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66556 - (29824 + i) + 1)) = 167725095028364261229811116385053 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30080 through 30204.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (30080 + i + 1) *
      refinedSplineSample (66556 - (30080 + i) + 1)) = 83051718822517391514575635826766 := by
  have hc : boundaryPieceBlock 66556 30080 125 234 283 = 83051718822517391514575635826766 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30204. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66556 - (29824 + i) + 1)) = 250776813850881652744386752211819 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30205 through 30207.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (30205 + i + 1) *
      refinedSplineSample (66556 - (30205 + i) + 1)) = 2002230031750030348013961671455 := by
  have hc : boundaryPieceBlock 66556 30205 3 234 282 = 2002230031750030348013961671455 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30207. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66556 - (29824 + i) + 1)) = 252779043882631683092400713883274 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30208 through 30332.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (30208 + i + 1) *
      refinedSplineSample (66556 - (30208 + i) + 1)) = 83791772431052565247824847056486 := by
  have hc : boundaryPieceBlock 66556 30208 125 235 282 = 83791772431052565247824847056486 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30332. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66556 - (29824 + i) + 1)) = 336570816313684248340225560939760 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30333 through 30335.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (30333 + i + 1) *
      refinedSplineSample (66556 - (30333 + i) + 1)) = 2019662049085586409528858379039 := by
  have hc : boundaryPieceBlock 66556 30333 3 235 281 = 2019662049085586409528858379039 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30335. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66556 - (29824 + i) + 1)) = 338590478362769834749754419318799 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30336 through 30460.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (30336 + i + 1) *
      refinedSplineSample (66556 - (30336 + i) + 1)) = 84504223258592539853840440154398 := by
  have hc : boundaryPieceBlock 66556 30336 125 236 281 = 84504223258592539853840440154398 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30460. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66556 - (29824 + i) + 1)) = 423094701621362374603594859473197 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30461 through 30463.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (30461 + i + 1) *
      refinedSplineSample (66556 - (30461 + i) + 1)) = 2036425680308137365428529553521 := by
  have hc : boundaryPieceBlock 66556 30461 3 236 280 = 2036425680308137365428529553521 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30463. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66556 - (29824 + i) + 1)) = 425131127301670511969023389026718 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30464 through 30588.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (30464 + i + 1) *
      refinedSplineSample (66556 - (30464 + i) + 1)) = 85188586717952608099839757929176 := by
  have hc : boundaryPieceBlock 66556 30464 125 237 280 = 85188586717952608099839757929176 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30588. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66556 - (29824 + i) + 1)) = 510319714019623120068863146955894 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30589 through 30591.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (30589 + i + 1) *
      refinedSplineSample (66556 - (30589 + i) + 1)) = 2052509547083570862549689466642 := by
  have hc : boundaryPieceBlock 66556 30589 3 237 279 = 2052509547083570862549689466642 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30591. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66556 - (29824 + i) + 1)) = 512372223566706690931412836422536 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30592 through 30716.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (30592 + i + 1) *
      refinedSplineSample (66556 - (30592 + i) + 1)) = 85844386204047822236343104198299 := by
  have hc : boundaryPieceBlock 66556 30592 125 238 279 = 85844386204047822236343104198299 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30716. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66556 - (29824 + i) + 1)) = 598216609770754513167755940620835 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30717 through 30719.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (30717 + i + 1) *
      refinedSplineSample (66556 - (30717 + i) + 1)) = 2067902208648833047807089984958 := by
  have hc : boundaryPieceBlock 66556 30717 3 238 278 = 2067902208648833047807089984958 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30719. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66556 - (29824 + i) + 1)) = 600284511979403346215563030605793 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30720 through 30844.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (30720 + i + 1) *
      refinedSplineSample (66556 - (30720 + i) + 1)) = 86471169135679144220627939745870 := by
  have hc : boundaryPieceBlock 66556 30720 125 239 278 = 86471169135679144220627939745870 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30844. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66556 - (29824 + i) + 1)) = 686755681115082490436190970351663 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30845 through 30847.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (30845 + i + 1) *
      refinedSplineSample (66556 - (30845 + i) + 1)) = 2082593511380040820759344910797 := by
  have hc : boundaryPieceBlock 66556 30845 3 239 277 = 2082593511380040820759344910797 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 29824 through 30847. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66556 - (29824 + i) + 1)) = 688838274626462531256950315262460 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 29824 through 30847.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_464 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66556 - (29824 + i) + 1)) = 688838274626462531256950315262460 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
