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
/-- Verify the signed convolution on indices 19584 through 19710.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66558 - (19584 + i) + 1)) = -1251093832173246769108787511393 := by
  have hc : boundaryPieceBlock 66558 19584 127 152 365 = -1251093832173246769108787511393 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19711 through 19711.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (19711 + i + 1) *
      refinedSplineSample (66558 - (19711 + i) + 1)) = -9700093513837800512665380352 := by
  have hc : boundaryPieceBlock 66558 19711 1 152 364 = -9700093513837800512665380352 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 19711. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66558 - (19584 + i) + 1)) = -1260793925687084569621452891745 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19712 through 19838.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (19712 + i + 1) *
      refinedSplineSample (66558 - (19712 + i) + 1)) = -1203494048297233204713757797517 := by
  have hc : boundaryPieceBlock 66558 19712 127 153 364 = -1203494048297233204713757797517 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 19838. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66558 - (19584 + i) + 1)) = -2464287973984317774335210689262 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19839 through 19839.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (19839 + i + 1) *
      refinedSplineSample (66558 - (19839 + i) + 1)) = -9214121909949876848138836374 := by
  have hc : boundaryPieceBlock 66558 19839 1 153 363 = -9214121909949876848138836374 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 19839. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66558 - (19584 + i) + 1)) = -2473502095894267651183349525636 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19840 through 19966.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (19840 + i + 1) *
      refinedSplineSample (66558 - (19840 + i) + 1)) = -1126808819078811013138072866576 := by
  have hc : boundaryPieceBlock 66558 19840 127 154 363 = -1126808819078811013138072866576 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 19966. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66558 - (19584 + i) + 1)) = -3600310914973078664321422392212 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19967 through 19967.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (19967 + i + 1) *
      refinedSplineSample (66558 - (19967 + i) + 1)) = -8489140871485115048155705246 := by
  have hc : boundaryPieceBlock 66558 19967 1 154 362 = -8489140871485115048155705246 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 19967. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66558 - (19584 + i) + 1)) = -3608800055844563779369578097458 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19968 through 20094.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (19968 + i + 1) *
      refinedSplineSample (66558 - (19968 + i) + 1)) = -1018533647087703144648967353718 := by
  have hc : boundaryPieceBlock 66558 19968 127 155 362 = -1018533647087703144648967353718 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20094. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66558 - (19584 + i) + 1)) = -4627333702932266924018545451176 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20095 through 20095.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (20095 + i + 1) *
      refinedSplineSample (66558 - (20095 + i) + 1)) = -7505821675218855554807292651 := by
  have hc : boundaryPieceBlock 66558 20095 1 155 361 = -7505821675218855554807292651 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20095. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66558 - (19584 + i) + 1)) = -4634839524607485779573352743827 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20096 through 20222.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (20096 + i + 1) *
      refinedSplineSample (66558 - (20096 + i) + 1)) = -876265055943565614285104352637 := by
  have hc : boundaryPieceBlock 66558 20096 127 156 361 = -876265055943565614285104352637 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20222. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66558 - (19584 + i) + 1)) = -5511104580551051393858457096464 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20223 through 20223.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (20223 + i + 1) *
      refinedSplineSample (66558 - (20223 + i) + 1)) = -6245650672322940018488916070 := by
  have hc : boundaryPieceBlock 66558 20223 1 156 360 = -6245650672322940018488916070 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20223. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66558 - (19584 + i) + 1)) = -5517350231223374333876946012534 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20224 through 20350.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (20224 + i + 1) *
      refinedSplineSample (66558 - (20224 + i) + 1)) = -697704708115418136683812018221 := by
  have hc : boundaryPieceBlock 66558 20224 127 157 360 = -697704708115418136683812018221 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20350. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66558 - (19584 + i) + 1)) = -6215054939338792470560758030755 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20351 through 20351.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (20351 + i + 1) *
      refinedSplineSample (66558 - (20351 + i) + 1)) = -4690960331345401682112312804 := by
  have hc : boundaryPieceBlock 66558 20351 1 157 359 = -4690960331345401682112312804 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20351. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66558 - (19584 + i) + 1)) = -6219745899670137872242870343559 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20352 through 20478.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (20352 + i + 1) *
      refinedSplineSample (66558 - (20352 + i) + 1)) = -480668862481034674084830483704 := by
  have hc : boundaryPieceBlock 66558 20352 127 158 359 = -480668862481034674084830483704 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20478. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66558 - (19584 + i) + 1)) = -6700414762151172546327700827263 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20479 through 20479.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (20479 + i + 1) *
      refinedSplineSample (66558 - (20479 + i) + 1)) = -2825056226646880885386133416 := by
  have hc : boundaryPieceBlock 66558 20479 1 158 358 = -2825056226646880885386133416 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20479. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66558 - (19584 + i) + 1)) = -6703239818377819427213086960679 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20480 through 20606.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (20480 + i + 1) *
      refinedSplineSample (66558 - (20480 + i) + 1)) = -223111323597578054432157801673 := by
  have hc : boundaryPieceBlock 66558 20480 127 159 358 = -223111323597578054432157801673 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20606. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66558 - (19584 + i) + 1)) = -6926351141975397481645244762352 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20607 through 20607.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (20607 + i + 1) *
      refinedSplineSample (66558 - (20607 + i) + 1)) = -632420188810736419778728276 := by
  have hc : boundaryPieceBlock 66558 20607 1 159 357 = -632420188810736419778728276 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 19584 through 20607. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66558 - (19584 + i) + 1)) = -6926983562164208218065023490628 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 19584 through 20607.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_304 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66558 - (19584 + i) + 1)) = -6926983562164208218065023490628 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
