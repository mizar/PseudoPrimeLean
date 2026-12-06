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
/-- Verify the signed convolution on indices 26752 through 26876.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66556 - (26752 + i) + 1)) = 55696069279458437492755443860019 := by
  have hc : boundaryPieceBlock 66556 26752 125 208 309 = 55696069279458437492755443860019 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26877 through 26879.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (26877 + i + 1) *
      refinedSplineSample (66556 - (26877 + i) + 1)) = 1352440505683483394546302607177 := by
  have hc : boundaryPieceBlock 66556 26877 3 208 308 = 1352440505683483394546302607177 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 26879. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66556 - (26752 + i) + 1)) = 57048509785141920887301746467196 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26880 through 27004.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (26880 + i + 1) *
      refinedSplineSample (66556 - (26880 + i) + 1)) = 57001213866270554476285369217321 := by
  have hc : boundaryPieceBlock 66556 26880 125 209 308 = 57001213866270554476285369217321 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27004. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66556 - (26752 + i) + 1)) = 114049723651412475363587115684517 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27005 through 27007.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (27005 + i + 1) *
      refinedSplineSample (66556 - (27005 + i) + 1)) = 1383541555121649452823223940264 := by
  have hc : boundaryPieceBlock 66556 27005 3 209 307 = 1383541555121649452823223940264 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27007. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66556 - (26752 + i) + 1)) = 115433265206534124816410339624781 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27008 through 27132.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (27008 + i + 1) *
      refinedSplineSample (66556 - (27008 + i) + 1)) = 58287738850980744270435894774258 := by
  have hc : boundaryPieceBlock 66556 27008 125 210 307 = 58287738850980744270435894774258 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27132. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66556 - (26752 + i) + 1)) = 173721004057514869086846234399039 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27133 through 27135.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (27133 + i + 1) *
      refinedSplineSample (66556 - (27133 + i) + 1)) = 1414192862937150254074042035360 := by
  have hc : boundaryPieceBlock 66556 27133 3 210 306 = 1414192862937150254074042035360 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27135. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66556 - (26752 + i) + 1)) = 175135196920452019340920276434399 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27136 through 27260.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (27136 + i + 1) *
      refinedSplineSample (66556 - (27136 + i) + 1)) = 59555440684717163058991048272773 := by
  have hc : boundaryPieceBlock 66556 27136 125 211 306 = 59555440684717163058991048272773 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27260. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66556 - (26752 + i) + 1)) = 234690637605169182399911324707172 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27261 through 27263.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (27261 + i + 1) *
      refinedSplineSample (66556 - (27261 + i) + 1)) = 1444390678222169911630894297708 := by
  have hc : boundaryPieceBlock 66556 27261 3 211 305 = 1444390678222169911630894297708 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27263. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66556 - (26752 + i) + 1)) = 236135028283391352311542219004880 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27264 through 27388.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (27264 + i + 1) *
      refinedSplineSample (66556 - (27264 + i) + 1)) = 60804185880594491678047057615484 := by
  have hc : boundaryPieceBlock 66556 27264 125 212 305 = 60804185880594491678047057615484 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27388. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66556 - (26752 + i) + 1)) = 296939214163985843989589276620364 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27389 through 27391.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (27389 + i + 1) *
      refinedSplineSample (66556 - (27389 + i) + 1)) = 1474132083929388789860272722847 := by
  have hc : boundaryPieceBlock 66556 27389 3 212 304 = 1474132083929388789860272722847 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27391. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66556 - (26752 + i) + 1)) = 298413346247915232779449549343211 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27392 through 27516.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (27392 + i + 1) *
      refinedSplineSample (66556 - (27392 + i) + 1)) = 62033840107743524913314652492639 := by
  have hc : boundaryPieceBlock 66556 27392 125 213 304 = 62033840107743524913314652492639 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27516. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66556 - (26752 + i) + 1)) = 360447186355658757692764201835850 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27517 through 27519.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (27517 + i + 1) *
      refinedSplineSample (66556 - (27517 + i) + 1)) = 1503413517419729003374320378502 := by
  have hc : boundaryPieceBlock 66556 27517 3 213 303 = 1503413517419729003374320378502 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27519. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66556 - (26752 + i) + 1)) = 361950599873078486696138522214352 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27520 through 27644.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (27520 + i + 1) *
      refinedSplineSample (66556 - (27520 + i) + 1)) = 63244266075770631403303679411083 := by
  have hc : boundaryPieceBlock 66556 27520 125 214 303 = 63244266075770631403303679411083 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27644. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66556 - (26752 + i) + 1)) = 425194865948849118099442201625435 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27645 through 27647.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (27645 + i + 1) *
      refinedSplineSample (66556 - (27645 + i) + 1)) = 1532231969181027306512446029738 := by
  have hc : boundaryPieceBlock 66556 27645 3 214 302 = 1532231969181027306512446029738 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27647. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66556 - (26752 + i) + 1)) = 426727097918030145405954647655173 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27648 through 27772.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (27648 + i + 1) *
      refinedSplineSample (66556 - (27648 + i) + 1)) = 64435327341220128360890457331958 := by
  have hc : boundaryPieceBlock 66556 27648 125 215 302 = 64435327341220128360890457331958 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27772. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66556 - (26752 + i) + 1)) = 491162425259250273766845104987131 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27773 through 27775.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (27773 + i + 1) *
      refinedSplineSample (66556 - (27773 + i) + 1)) = 1560583826310046043867201420071 := by
  have hc : boundaryPieceBlock 66556 27773 3 215 301 = 1560583826310046043867201420071 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27775. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66556 - (26752 + i) + 1)) = 492723009085560319810712306407202 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 26752 through 27775.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_416 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66556 - (26752 + i) + 1)) = 492723009085560319810712306407202 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
