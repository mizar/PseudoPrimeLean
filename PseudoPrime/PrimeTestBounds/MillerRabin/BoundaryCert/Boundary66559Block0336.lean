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

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43136 through 43263.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66559 - (43136 + i) + 1)) = 17655761011280477598300864420348 := by
  have hc : boundaryPieceBlock 66559 43136 128 336 181 = 17655761011280477598300864420348 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43264 through 43391.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (43264 + i + 1) *
      refinedSplineSample (66559 - (43264 + i) + 1)) = 16356895237892985123417298058549 := by
  have hc : boundaryPieceBlock 66559 43264 128 337 180 = 16356895237892985123417298058549 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43391. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66559 - (43136 + i) + 1)) = 34012656249173462721718162478897 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43392 through 43519.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (43392 + i + 1) *
      refinedSplineSample (66559 - (43392 + i) + 1)) = 15095425019505613953584706806322 := by
  have hc : boundaryPieceBlock 66559 43392 128 338 179 = 15095425019505613953584706806322 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43519. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66559 - (43136 + i) + 1)) = 49108081268679076675302869285219 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43520 through 43647.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (43520 + i + 1) *
      refinedSplineSample (66559 - (43520 + i) + 1)) = 13873683879142479346931221210326 := by
  have hc : boundaryPieceBlock 66559 43520 128 339 178 = 13873683879142479346931221210326 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43647. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66559 - (43136 + i) + 1)) = 62981765147821556022234090495545 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43648 through 43775.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (43648 + i + 1) *
      refinedSplineSample (66559 - (43648 + i) + 1)) = 12693808816464627499823285249493 := by
  have hc : boundaryPieceBlock 66559 43648 128 340 177 = 12693808816464627499823285249493 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43775. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66559 - (43136 + i) + 1)) = 75675573964286183522057375745038 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43776 through 43903.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (43776 + i + 1) *
      refinedSplineSample (66559 - (43776 + i) + 1)) = 11557730814289126343697318018673 := by
  have hc : boundaryPieceBlock 66559 43776 128 341 176 = 11557730814289126343697318018673 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43903. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66559 - (43136 + i) + 1)) = 87233304778575309865754693763711 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43904 through 44031.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (43904 + i + 1) *
      refinedSplineSample (66559 - (43904 + i) + 1)) = 10467167080118622384498320449487 := by
  have hc : boundaryPieceBlock 66559 43904 128 342 175 = 10467167080118622384498320449487 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 44031. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66559 - (43136 + i) + 1)) = 97700471858693932250253014213198 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44032 through 44159.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (44032 + i + 1) *
      refinedSplineSample (66559 - (44032 + i) + 1)) = 9423625062251384235807961473177 := by
  have hc : boundaryPieceBlock 66559 44032 128 343 174 = 9423625062251384235807961473177 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 44159. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66559 - (43136 + i) + 1)) = 107124096920945316486060975686375 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44160 through 44287.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66559 - (44160 + i) + 1)) = 8428372570241884247965239863001 := by
  have hc : boundaryPieceBlock 66559 44160 128 344 173 = 8428372570241884247965239863001 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 44287. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66559 - (43136 + i) + 1)) = 115552469491187200734026215549376 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44288 through 44415.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (44288 + i + 1) *
      refinedSplineSample (66559 - (44288 + i) + 1)) = 7482439987742446647839352517181 := by
  have hc : boundaryPieceBlock 66559 44288 128 345 172 = 7482439987742446647839352517181 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 44415. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66559 - (43136 + i) + 1)) = 123034909478929647381865568066557 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44416 through 44543.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (44416 + i + 1) *
      refinedSplineSample (66559 - (44416 + i) + 1)) = 6586699039725848817430955679678 := by
  have hc : boundaryPieceBlock 66559 44416 128 346 171 = 6586699039725848817430955679678 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 44543. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66559 - (43136 + i) + 1)) = 129621608518655496199296523746235 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44544 through 44671.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (44544 + i + 1) *
      refinedSplineSample (66559 - (44544 + i) + 1)) = 5741826113692009085249450531726 := by
  have hc : boundaryPieceBlock 66559 44544 128 347 170 = 5741826113692009085249450531726 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 44671. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66559 - (43136 + i) + 1)) = 135363434632347505284545974277961 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44672 through 44799.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (44672 + i + 1) *
      refinedSplineSample (66559 - (44672 + i) + 1)) = 4948195353278958491371503845283 := by
  have hc : boundaryPieceBlock 66559 44672 128 348 169 = 4948195353278958491371503845283 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 44799. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66559 - (43136 + i) + 1)) = 140311629985626463775917478123244 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44800 through 44927.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (44800 + i + 1) *
      refinedSplineSample (66559 - (44800 + i) + 1)) = 4205938466781742183368918296570 := by
  have hc : boundaryPieceBlock 66559 44800 128 349 168 = 4205938466781742183368918296570 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 44927. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66559 - (43136 + i) + 1)) = 144517568452408205959286396419814 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44928 through 45055.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (44928 + i + 1) *
      refinedSplineSample (66559 - (44928 + i) + 1)) = 3515065600331039370398020914916 := by
  have hc : boundaryPieceBlock 66559 44928 128 350 167 = 3515065600331039370398020914916 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 45055. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66559 - (43136 + i) + 1)) = 148032634052739245329684417334730 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45056 through 45183.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (45056 + i + 1) *
      refinedSplineSample (66559 - (45056 + i) + 1)) = 2875414019261327017223896850810 := by
  have hc : boundaryPieceBlock 66559 45056 128 351 166 = 2875414019261327017223896850810 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 45183. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66559 - (43136 + i) + 1)) = 150908048072000572346908314185540 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 43136 through 45183.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_336 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66559 - (43136 + i) + 1)) = 150908048072000572346908314185540 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
