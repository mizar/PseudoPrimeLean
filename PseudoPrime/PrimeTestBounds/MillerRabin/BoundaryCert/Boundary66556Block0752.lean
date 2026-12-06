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
/-- Verify the signed convolution on indices 48256 through 48380.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66556 - (48256 + i) + 1)) = -591904372564011617838093562942 := by
  have hc : boundaryPieceBlock 66556 48256 125 376 141 = -591904372564011617838093562942 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48381 through 48383.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (48381 + i + 1) *
      refinedSplineSample (66556 - (48381 + i) + 1)) = -13010758521326298853176483538 := by
  have hc : boundaryPieceBlock 66556 48381 3 376 140 = -13010758521326298853176483538 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48383. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66556 - (48256 + i) + 1)) = -604915131085337916691270046480 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48384 through 48508.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (48384 + i + 1) *
      refinedSplineSample (66556 - (48384 + i) + 1)) = -492817904328407122844704227608 := by
  have hc : boundaryPieceBlock 66556 48384 125 377 140 = -492817904328407122844704227608 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48508. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66556 - (48256 + i) + 1)) = -1097733035413745039535974274088 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48509 through 48511.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (48509 + i + 1) *
      refinedSplineSample (66556 - (48509 + i) + 1)) = -10653916626815930109834101900 := by
  have hc : boundaryPieceBlock 66556 48509 3 377 139 = -10653916626815930109834101900 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48511. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66556 - (48256 + i) + 1)) = -1108386952040560969645808375988 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48512 through 48636.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (48512 + i + 1) *
      refinedSplineSample (66556 - (48512 + i) + 1)) = -396039613625786318848647287165 := by
  have hc : boundaryPieceBlock 66556 48512 125 378 139 = -396039613625786318848647287165 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48636. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66556 - (48256 + i) + 1)) = -1504426565666347288494455663153 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48637 through 48639.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (48637 + i + 1) *
      refinedSplineSample (66556 - (48637 + i) + 1)) = -8371690194822943360732012749 := by
  have hc : boundaryPieceBlock 66556 48637 3 378 138 = -8371690194822943360732012749 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48639. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66556 - (48256 + i) + 1)) = -1512798255861170231855187675902 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48640 through 48764.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (48640 + i + 1) *
      refinedSplineSample (66556 - (48640 + i) + 1)) = -303106878937967065234709221401 := by
  have hc : boundaryPieceBlock 66556 48640 125 379 138 = -303106878937967065234709221401 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48764. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66556 - (48256 + i) + 1)) = -1815905134799137297089896897303 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48765 through 48767.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (48765 + i + 1) *
      refinedSplineSample (66556 - (48765 + i) + 1)) = -6198561903441738143980782037 := by
  have hc : boundaryPieceBlock 66556 48765 3 379 137 = -6198561903441738143980782037 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48767. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66556 - (48256 + i) + 1)) = -1822103696702579035233877679340 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48768 through 48892.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (48768 + i + 1) *
      refinedSplineSample (66556 - (48768 + i) + 1)) = -215342833374447525555175388314 := by
  have hc : boundaryPieceBlock 66556 48768 125 380 137 = -215342833374447525555175388314 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48892. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66556 - (48256 + i) + 1)) = -2037446530077026560789053067654 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48893 through 48895.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (48893 + i + 1) *
      refinedSplineSample (66556 - (48893 + i) + 1)) = -4163654473297754100046972403 := by
  have hc : boundaryPieceBlock 66556 48893 3 380 136 = -4163654473297754100046972403 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48895. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66556 - (48256 + i) + 1)) = -2041610184550324314889100040057 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48896 through 49020.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (48896 + i + 1) *
      refinedSplineSample (66556 - (48896 + i) + 1)) = -133880121677199485466671359744 := by
  have hc : boundaryPieceBlock 66556 48896 125 381 136 = -133880121677199485466671359744 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 49020. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66556 - (48256 + i) + 1)) = -2175490306227523800355771399801 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49021 through 49023.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (49021 + i + 1) *
      refinedSplineSample (66556 - (49021 + i) + 1)) = -2292225319355548235911632351 := by
  have hc : boundaryPieceBlock 66556 49021 3 381 135 = -2292225319355548235911632351 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 49023. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66556 - (48256 + i) + 1)) = -2177782531546879348591683032152 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49024 through 49148.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (49024 + i + 1) *
      refinedSplineSample (66556 - (49024 + i) + 1)) = -59668141217552364402002412173 := by
  have hc : boundaryPieceBlock 66556 49024 125 382 135 = -59668141217552364402002412173 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 49148. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66556 - (48256 + i) + 1)) = -2237450672764431712993685444325 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49149 through 49151.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (49149 + i + 1) *
      refinedSplineSample (66556 - (49149 + i) + 1)) = -604477274622085787013020253 := by
  have hc : boundaryPieceBlock 66556 49149 3 382 134 = -604477274622085787013020253 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 49151. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66556 - (48256 + i) + 1)) = -2238055150039053798780698464578 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49152 through 49276.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (49152 + i + 1) *
      refinedSplineSample (66556 - (49152 + i) + 1)) = 6560712548145437720598363278 := by
  have hc : boundaryPieceBlock 66556 49152 125 383 134 = 6560712548145437720598363278 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 49276. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66556 - (48256 + i) + 1)) = -2231494437490908361060100101300 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49277 through 49279.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (49277 + i + 1) *
      refinedSplineSample (66556 - (49277 + i) + 1)) = 884573050141542646602651353 := by
  have hc : boundaryPieceBlock 66556 49277 3 383 133 = 884573050141542646602651353 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 49279. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66556 - (48256 + i) + 1)) = -2230609864440766818413497449947 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 48256 through 49279.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_752 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66556 - (48256 + i) + 1)) = -2230609864440766818413497449947 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
