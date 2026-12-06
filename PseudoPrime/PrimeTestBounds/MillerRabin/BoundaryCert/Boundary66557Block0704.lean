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
/-- Verify the signed convolution on indices 45184 through 45309.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66557 - (45184 + i) + 1)) = 2246714925705537874137670783085 := by
  have hc : boundaryPieceBlock 66557 45184 126 352 165 = 2246714925705537874137670783085 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45310 through 45311.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (45310 + i + 1) *
      refinedSplineSample (66557 - (45310 + i) + 1)) = 31328969355816366567973305327 := by
  have hc : boundaryPieceBlock 66557 45310 2 352 164 = 31328969355816366567973305327 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45311. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66557 - (45184 + i) + 1)) = 2278043895061354240705644088412 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45312 through 45437.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (45312 + i + 1) *
      refinedSplineSample (66557 - (45312 + i) + 1)) = 1717020088548478087202599992279 := by
  have hc : boundaryPieceBlock 66557 45312 126 353 164 = 1717020088548478087202599992279 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45437. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66557 - (45184 + i) + 1)) = 3995063983609832327908244080691 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45438 through 45439.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (45438 + i + 1) *
      refinedSplineSample (66557 - (45438 + i) + 1)) = 23310566514203076570936524700 := by
  have hc : boundaryPieceBlock 66557 45438 2 353 163 = 23310566514203076570936524700 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45439. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66557 - (45184 + i) + 1)) = 4018374550124035404479180605391 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45440 through 45565.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (45440 + i + 1) *
      refinedSplineSample (66557 - (45440 + i) + 1)) = 1236082175508988220370323508507 := by
  have hc : boundaryPieceBlock 66557 45440 126 354 163 = 1236082175508988220370323508507 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45565. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66557 - (45184 + i) + 1)) = 5254456725633023624849504113898 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45566 through 45567.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (45566 + i + 1) *
      refinedSplineSample (66557 - (45566 + i) + 1)) = 16058376111276134009852306592 := by
  have hc : boundaryPieceBlock 66557 45566 2 354 162 = 16058376111276134009852306592 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45567. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66557 - (45184 + i) + 1)) = 5270515101744299758859356420490 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45568 through 45693.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (45568 + i + 1) *
      refinedSplineSample (66557 - (45568 + i) + 1)) = 802881353217245677272921380862 := by
  have hc : boundaryPieceBlock 66557 45568 126 355 162 = 802881353217245677272921380862 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45693. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66557 - (45184 + i) + 1)) = 6073396454961545436132277801352 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45694 through 45695.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (45694 + i + 1) *
      refinedSplineSample (66557 - (45694 + i) + 1)) = 9555091208003656731471348768 := by
  have hc : boundaryPieceBlock 66557 45694 2 355 161 = 9555091208003656731471348768 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45695. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66557 - (45184 + i) + 1)) = 6082951546169549092863749150120 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45696 through 45821.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (45696 + i + 1) *
      refinedSplineSample (66557 - (45696 + i) + 1)) = 416276843828521959432787662596 := by
  have hc : boundaryPieceBlock 66557 45696 126 356 161 = 416276843828521959432787662596 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45821. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66557 - (45184 + i) + 1)) = 6499228389998071052296536812716 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45822 through 45823.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (45822 + i + 1) *
      refinedSplineSample (66557 - (45822 + i) + 1)) = 3781771813761958819587410621 := by
  have hc : boundaryPieceBlock 66557 45822 2 356 160 = 3781771813761958819587410621 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45823. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66557 - (45184 + i) + 1)) = 6503010161811833011116124223337 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45824 through 45949.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (45824 + i + 1) *
      refinedSplineSample (66557 - (45824 + i) + 1)) = 74993854797235096772274582675 := by
  have hc : boundaryPieceBlock 66557 45824 126 357 160 = 74993854797235096772274582675 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45949. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66557 - (45184 + i) + 1)) = 6578004016609068107888398806012 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45950 through 45951.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (45950 + i + 1) *
      refinedSplineSample (66557 - (45950 + i) + 1)) = -1283336463810418450846820258 := by
  have hc : boundaryPieceBlock 66557 45950 2 357 159 = -1283336463810418450846820258 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45951. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66557 - (45184 + i) + 1)) = 6576720680145257689437551985754 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45952 through 46077.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (45952 + i + 1) *
      refinedSplineSample (66557 - (45952 + i) + 1)) = -222471396658755512532036539973 := by
  have hc : boundaryPieceBlock 66557 45952 126 358 159 = -222471396658755512532036539973 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 46077. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66557 - (45184 + i) + 1)) = 6354249283486502176905515445781 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46078 through 46079.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (46078 + i + 1) *
      refinedSplineSample (66557 - (46078 + i) + 1)) = -5666214824065822902833398228 := by
  have hc : boundaryPieceBlock 66557 46078 2 358 158 = -5666214824065822902833398228 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 46079. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66557 - (45184 + i) + 1)) = 6348583068662436354002682047553 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46080 through 46205.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (46080 + i + 1) *
      refinedSplineSample (66557 - (46080 + i) + 1)) = -477851587368538882004562344516 := by
  have hc : boundaryPieceBlock 66557 46080 126 359 158 = -477851587368538882004562344516 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 46205. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66557 - (45184 + i) + 1)) = 5870731481293897471998119703037 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46206 through 46207.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (46206 + i + 1) *
      refinedSplineSample (66557 - (46206 + i) + 1)) = -9395716272797236825323425462 := by
  have hc : boundaryPieceBlock 66557 46206 2 359 157 = -9395716272797236825323425462 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 46207. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66557 - (45184 + i) + 1)) = 5861335765021100235172796277575 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 45184 through 46207.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_704 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66557 - (45184 + i) + 1)) = 5861335765021100235172796277575 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
