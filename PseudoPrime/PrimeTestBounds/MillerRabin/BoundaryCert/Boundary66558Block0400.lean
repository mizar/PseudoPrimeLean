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

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25728 through 25854.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66558 - (25728 + i) + 1)) = 45358737124422149506716973551965 := by
  have hc : boundaryPieceBlock 66558 25728 127 200 317 = 45358737124422149506716973551965 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25855 through 25855.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (25855 + i + 1) *
      refinedSplineSample (66558 - (25855 + i) + 1)) = 362921195592045532821893997240 := by
  have hc : boundaryPieceBlock 66558 25855 1 200 316 = 362921195592045532821893997240 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 25855. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66558 - (25728 + i) + 1)) = 45721658320014195039538867549205 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25856 through 25982.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (25856 + i + 1) *
      refinedSplineSample (66558 - (25856 + i) + 1)) = 46818746168219266352547183320732 := by
  have hc : boundaryPieceBlock 66558 25856 127 201 316 = 46818746168219266352547183320732 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 25982. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66558 - (25728 + i) + 1)) = 92540404488233461392086050869937 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25983 through 25983.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (25983 + i + 1) *
      refinedSplineSample (66558 - (25983 + i) + 1)) = 374363331415612416416352101509 := by
  have hc : boundaryPieceBlock 66558 25983 1 201 315 = 374363331415612416416352101509 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 25983. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66558 - (25728 + i) + 1)) = 92914767819649073808502402971446 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25984 through 26110.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (25984 + i + 1) *
      refinedSplineSample (66558 - (25984 + i) + 1)) = 48264709692538508295257485242270 := by
  have hc : boundaryPieceBlock 66558 25984 127 202 315 = 48264709692538508295257485242270 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26110. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66558 - (25728 + i) + 1)) = 141179477512187582103759888213716 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26111 through 26111.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (26111 + i + 1) *
      refinedSplineSample (66558 - (26111 + i) + 1)) = 385690977480910747336993763737 := by
  have hc : boundaryPieceBlock 66558 26111 1 202 314 = 385690977480910747336993763737 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26111. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66558 - (25728 + i) + 1)) = 141565168489668492851096881977453 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26112 through 26238.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (26112 + i + 1) *
      refinedSplineSample (66558 - (26112 + i) + 1)) = 49695654566431821427742580448645 := by
  have hc : boundaryPieceBlock 66558 26112 127 203 314 = 49695654566431821427742580448645 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26238. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66558 - (25728 + i) + 1)) = 191260823056100314278839462426098 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26239 through 26239.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (26239 + i + 1) *
      refinedSplineSample (66558 - (26239 + i) + 1)) = 396896678847888215403549274680 := by
  have hc : boundaryPieceBlock 66558 26239 1 203 313 = 396896678847888215403549274680 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26239. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66558 - (25728 + i) + 1)) = 191657719734948202494243011700778 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26240 through 26366.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (26240 + i + 1) *
      refinedSplineSample (66558 - (26240 + i) + 1)) = 51110655931411629537820343540165 := by
  have hc : boundaryPieceBlock 66558 26240 127 204 313 = 51110655931411629537820343540165 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26366. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66558 - (25728 + i) + 1)) = 242768375666359832032063355240943 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26367 through 26367.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (26367 + i + 1) *
      refinedSplineSample (66558 - (26367 + i) + 1)) = 407973394402033722784243466783 := by
  have hc : boundaryPieceBlock 66558 26367 1 204 312 = 407973394402033722784243466783 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26367. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66558 - (25728 + i) + 1)) = 243176349060761865754847598707726 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26368 through 26494.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (26368 + i + 1) *
      refinedSplineSample (66558 - (26368 + i) + 1)) = 52508903796719586054054092834010 := by
  have hc : boundaryPieceBlock 66558 26368 127 205 312 = 52508903796719586054054092834010 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26494. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66558 - (25728 + i) + 1)) = 295685252857481451808901691541736 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26495 through 26495.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (26495 + i + 1) *
      refinedSplineSample (66558 - (26495 + i) + 1)) = 418915448181789423868593195874 := by
  have hc : boundaryPieceBlock 66558 26495 1 205 311 = 418915448181789423868593195874 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26495. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66558 - (25728 + i) + 1)) = 296104168305663241232770284737610 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26496 through 26622.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (26496 + i + 1) *
      refinedSplineSample (66558 - (26496 + i) + 1)) = 53889730166932804787583836861481 := by
  have hc : boundaryPieceBlock 66558 26496 127 206 311 = 53889730166932804787583836861481 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26622. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66558 - (25728 + i) + 1)) = 349993898472596046020354121599091 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26623 through 26623.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (26623 + i + 1) *
      refinedSplineSample (66558 - (26623 + i) + 1)) = 429718007902818872825353611385 := by
  have hc : boundaryPieceBlock 66558 26623 1 206 310 = 429718007902818872825353611385 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26623. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66558 - (25728 + i) + 1)) = 350423616480498864893179475210476 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26624 through 26750.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (26624 + i + 1) *
      refinedSplineSample (66558 - (26624 + i) + 1)) = 55252618168167770411602247000529 := by
  have hc : boundaryPieceBlock 66558 26624 127 207 310 = 55252618168167770411602247000529 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26750. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66558 - (25728 + i) + 1)) = 405676234648666635304781722211005 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26751 through 26751.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (26751 + i + 1) *
      refinedSplineSample (66558 - (26751 + i) + 1)) = 440377774539181479614455541154 := by
  have hc : boundaryPieceBlock 66558 26751 1 207 309 = 440377774539181479614455541154 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26751. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66558 - (25728 + i) + 1)) = 406116612423205816784396177752159 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 25728 through 26751.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_400 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66558 - (25728 + i) + 1)) = 406116612423205816784396177752159 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
