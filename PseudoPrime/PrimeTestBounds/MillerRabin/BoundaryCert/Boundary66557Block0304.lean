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
/-- Verify the signed convolution on indices 19584 through 19709.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66557 - (19584 + i) + 1)) = -1241453403770948398922255038852 := by
  have hc : boundaryPieceBlock 66557 19584 126 152 365 = -1241453403770948398922255038852 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19710 through 19711.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (19710 + i + 1) *
      refinedSplineSample (66557 - (19710 + i) + 1)) = -19404072119341476254041737920 := by
  have hc : boundaryPieceBlock 66557 19710 2 152 364 = -19404072119341476254041737920 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 19711. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66557 - (19584 + i) + 1)) = -1260857475890289875176296776772 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19712 through 19837.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (19712 + i + 1) *
      refinedSplineSample (66557 - (19712 + i) + 1)) = -1194335332894042096273881660545 := by
  have hc : boundaryPieceBlock 66557 19712 126 153 364 = -1194335332894042096273881660545 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 19837. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66557 - (19584 + i) + 1)) = -2455192808784331971450178437317 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19838 through 19839.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (19838 + i + 1) *
      refinedSplineSample (66557 - (19838 + i) + 1)) = -18433867090475541864791580978 := by
  have hc : boundaryPieceBlock 66557 19838 2 153 363 = -18433867090475541864791580978 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 19839. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66557 - (19584 + i) + 1)) = -2473626675874807513314970018295 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19840 through 19965.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (19840 + i + 1) *
      refinedSplineSample (66557 - (19840 + i) + 1)) = -1118369192103635685582026450602 := by
  have hc : boundaryPieceBlock 66557 19840 126 154 363 = -1118369192103635685582026450602 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 19965. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66557 - (19584 + i) + 1)) = -3591995867978443198896996468897 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19966 through 19967.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (19966 + i + 1) *
      refinedSplineSample (66557 - (19966 + i) + 1)) = -16985773168130268851483044998 := by
  have hc : boundaryPieceBlock 66557 19966 2 154 362 = -16985773168130268851483044998 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 19967. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66557 - (19584 + i) + 1)) = -3608981641146573467748479513895 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19968 through 20093.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (19968 + i + 1) *
      refinedSplineSample (66557 - (19968 + i) + 1)) = -1011069710617311385312489640307 := by
  have hc : boundaryPieceBlock 66557 19968 126 155 362 = -1011069710617311385312489640307 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20093. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66557 - (19584 + i) + 1)) = -4620051351763884853060969154202 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20094 through 20095.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (20094 + i + 1) *
      refinedSplineSample (66557 - (20094 + i) + 1)) = -15021124859191321266555355368 := by
  have hc : boundaryPieceBlock 66557 20094 2 155 361 = -15021124859191321266555355368 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20095. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66557 - (19584 + i) + 1)) = -4635072476623076174327524509570 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20096 through 20221.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (20096 + i + 1) *
      refinedSplineSample (66557 - (20096 + i) + 1)) = -870051837535390145262987775030 := by
  have hc : boundaryPieceBlock 66557 20096 126 156 361 = -870051837535390145262987775030 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20221. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66557 - (19584 + i) + 1)) = -5505124314158466319590512284600 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20222 through 20223.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (20222 + i + 1) *
      refinedSplineSample (66557 - (20222 + i) + 1)) = -12502886952209045794617028369 := by
  have hc : boundaryPieceBlock 66557 20222 2 156 360 = -12502886952209045794617028369 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20223. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66557 - (19584 + i) + 1)) = -5517627201110675365385129312969 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20224 through 20349.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (20224 + i + 1) *
      refinedSplineSample (66557 - (20224 + i) + 1)) = -693034830238092750548053091608 := by
  have hc : boundaryPieceBlock 66557 20224 126 157 360 = -693034830238092750548053091608 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20349. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66557 - (19584 + i) + 1)) = -6210662031348768115933182404577 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20350 through 20351.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (20350 + i + 1) *
      refinedSplineSample (66557 - (20350 + i) + 1)) = -9395716272797236825323425462 := by
  have hc : boundaryPieceBlock 66557 20350 2 157 359 = -9395716272797236825323425462 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20351. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66557 - (19584 + i) + 1)) = -6220057747621565352758505830039 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20352 through 20477.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (20352 + i + 1) *
      refinedSplineSample (66557 - (20352 + i) + 1)) = -477851587368538882004562344516 := by
  have hc : boundaryPieceBlock 66557 20352 126 158 359 = -477851587368538882004562344516 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20477. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66557 - (19584 + i) + 1)) = -6697909334990104234763068174555 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20478 through 20479.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (20478 + i + 1) *
      refinedSplineSample (66557 - (20478 + i) + 1)) = -5666214824065822902833398228 := by
  have hc : boundaryPieceBlock 66557 20478 2 158 358 = -5666214824065822902833398228 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20479. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66557 - (19584 + i) + 1)) = -6703575549814170057665901572783 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20480 through 20605.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (20480 + i + 1) *
      refinedSplineSample (66557 - (20480 + i) + 1)) = -222471396658755512532036539973 := by
  have hc : boundaryPieceBlock 66557 20480 126 159 358 = -222471396658755512532036539973 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20605. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66557 - (19584 + i) + 1)) = -6926046946472925570197938112756 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20606 through 20607.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (20606 + i + 1) *
      refinedSplineSample (66557 - (20606 + i) + 1)) = -1283336463810418450846820258 := by
  have hc : boundaryPieceBlock 66557 20606 2 159 357 = -1283336463810418450846820258 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20607. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66557 - (19584 + i) + 1)) = -6927330282936735988648784933014 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 19584 through 20607.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_304 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66557 - (19584 + i) + 1)) = -6927330282936735988648784933014 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
