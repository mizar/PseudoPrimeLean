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
/-- Verify the signed convolution on indices 35968 through 36092.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66556 - (35968 + i) + 1)) = 85188586717952608099839757929176 := by
  have hc : boundaryPieceBlock 66556 35968 125 280 237 = 85188586717952608099839757929176 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36093 through 36095.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (36093 + i + 1) *
      refinedSplineSample (66556 - (36093 + i) + 1)) = 2036425680308137365428529553521 := by
  have hc : boundaryPieceBlock 66556 36093 3 280 236 = 2036425680308137365428529553521 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36095. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66556 - (35968 + i) + 1)) = 87225012398260745465268287482697 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36096 through 36220.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (36096 + i + 1) *
      refinedSplineSample (66556 - (36096 + i) + 1)) = 84504223258592539853840440154398 := by
  have hc : boundaryPieceBlock 66556 36096 125 281 236 = 84504223258592539853840440154398 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36220. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66556 - (35968 + i) + 1)) = 171729235656853285319108727637095 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36221 through 36223.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (36221 + i + 1) *
      refinedSplineSample (66556 - (36221 + i) + 1)) = 2019662049085586409528858379039 := by
  have hc : boundaryPieceBlock 66556 36221 3 281 235 = 2019662049085586409528858379039 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36223. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66556 - (35968 + i) + 1)) = 173748897705938871728637586016134 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36224 through 36348.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (36224 + i + 1) *
      refinedSplineSample (66556 - (36224 + i) + 1)) = 83791772431052565247824847056486 := by
  have hc : boundaryPieceBlock 66556 36224 125 282 235 = 83791772431052565247824847056486 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36348. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66556 - (35968 + i) + 1)) = 257540670136991436976462433072620 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36349 through 36351.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (36349 + i + 1) *
      refinedSplineSample (66556 - (36349 + i) + 1)) = 2002230031750030348013961671455 := by
  have hc : boundaryPieceBlock 66556 36349 3 282 234 = 2002230031750030348013961671455 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36351. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66556 - (35968 + i) + 1)) = 259542900168741467324476394744075 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36352 through 36476.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (36352 + i + 1) *
      refinedSplineSample (66556 - (36352 + i) + 1)) = 83051718822517391514575635826766 := by
  have hc : boundaryPieceBlock 66556 36352 125 283 234 = 83051718822517391514575635826766 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36476. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66556 - (35968 + i) + 1)) = 342594618991258858839052030570841 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36477 through 36479.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (36477 + i + 1) *
      refinedSplineSample (66556 - (36477 + i) + 1)) = 1984141640626027818041421635981 := by
  have hc : boundaryPieceBlock 66556 36477 3 283 233 = 1984141640626027818041421635981 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36479. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66556 - (35968 + i) + 1)) = 344578760631884886657093452206822 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36480 through 36604.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (36480 + i + 1) *
      refinedSplineSample (66556 - (36480 + i) + 1)) = 82284592096398957846589828792080 := by
  have hc : boundaryPieceBlock 66556 36480 125 284 233 = 82284592096398957846589828792080 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36604. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66556 - (35968 + i) + 1)) = 426863352728283844503683280998902 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36605 through 36607.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (36605 + i + 1) *
      refinedSplineSample (66556 - (36605 + i) + 1)) = 1965410229641322336593027020120 := by
  have hc : boundaryPieceBlock 66556 36605 3 284 232 = 1965410229641322336593027020120 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36607. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66556 - (35968 + i) + 1)) = 428828762957925166840276308019022 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36608 through 36732.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (36608 + i + 1) *
      refinedSplineSample (66556 - (36608 + i) + 1)) = 81490951061697953228586838936872 := by
  have hc : boundaryPieceBlock 66556 36608 125 285 232 = 81490951061697953228586838936872 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36732. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66556 - (35968 + i) + 1)) = 510319714019623120068863146955894 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36733 through 36735.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (36733 + i + 1) *
      refinedSplineSample (66556 - (36733 + i) + 1)) = 1946049160737603298485301191201 := by
  have hc : boundaryPieceBlock 66556 36733 3 285 231 = 1946049160737603298485301191201 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36735. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66556 - (35968 + i) + 1)) = 512265763180360723367348448147095 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36736 through 36860.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (36736 + i + 1) *
      refinedSplineSample (66556 - (36736 + i) + 1)) = 80671355033286277038319709506720 := by
  have hc : boundaryPieceBlock 66556 36736 125 286 231 = 80671355033286277038319709506720 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36860. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66556 - (35968 + i) + 1)) = 592937118213647000405668157653815 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36861 through 36863.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (36861 + i + 1) *
      refinedSplineSample (66556 - (36861 + i) + 1)) = 1926071905813025525934621193142 := by
  have hc : boundaryPieceBlock 66556 36861 3 286 230 = 1926071905813025525934621193142 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36863. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66556 - (35968 + i) + 1)) = 594863190119460025931602778846957 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36864 through 36988.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (36864 + i + 1) *
      refinedSplineSample (66556 - (36864 + i) + 1)) = 79826362418590110304306111731952 := by
  have hc : boundaryPieceBlock 66556 36864 125 287 230 = 79826362418590110304306111731952 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36988. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66556 - (35968 + i) + 1)) = 674689552538050136235908890578909 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 36989 through 36991.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (36989 + i + 1) *
      refinedSplineSample (66556 - (36989 + i) + 1)) = 1905491814480248212502439512799 := by
  have hc : boundaryPieceBlock 66556 36989 3 287 229 = 1905491814480248212502439512799 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 35968 through 36991. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66556 - (35968 + i) + 1)) = 676595044352530384448411330091708 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 35968 through 36991.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_560 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66556 - (35968 + i) + 1)) = 676595044352530384448411330091708 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
