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
/-- Verify the signed convolution on indices 20608 through 20735.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66559 - (20608 + i) + 1)) = 78767968173305074402074527111 := by
  have hc : boundaryPieceBlock 66559 20608 128 160 357 = 78767968173305074402074527111 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20736 through 20863.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (20736 + i + 1) *
      refinedSplineSample (66559 - (20736 + i) + 1)) = 425790783169996832325839107357 := by
  have hc : boundaryPieceBlock 66559 20736 128 161 356 = 425790783169996832325839107357 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 20863. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66559 - (20608 + i) + 1)) = 504558751343301906727913634468 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20864 through 20991.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (20864 + i + 1) *
      refinedSplineSample (66559 - (20864 + i) + 1)) = 818861270318779838594826507873 := by
  have hc : boundaryPieceBlock 66559 20864 128 162 355 = 818861270318779838594826507873 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 20991. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66559 - (20608 + i) + 1)) = 1323420021662081745322740142341 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20992 through 21119.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (20992 + i + 1) *
      refinedSplineSample (66559 - (20992 + i) + 1)) = 1259273254062845956811766830775 := by
  have hc : boundaryPieceBlock 66559 20992 128 163 354 = 1259273254062845956811766830775 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21119. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66559 - (20608 + i) + 1)) = 2582693275724927702134506973116 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21120 through 21247.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (21120 + i + 1) *
      refinedSplineSample (66559 - (21120 + i) + 1)) = 1748184950871274140150236809567 := by
  have hc : boundaryPieceBlock 66559 21120 128 164 353 = 1748184950871274140150236809567 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21247. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66559 - (20608 + i) + 1)) = 4330878226596201842284743782683 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21248 through 21375.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (21248 + i + 1) *
      refinedSplineSample (66559 - (21248 + i) + 1)) = 2286631181686212963214803822248 := by
  have hc : boundaryPieceBlock 66559 21248 128 165 352 = 2286631181686212963214803822248 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21375. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66559 - (20608 + i) + 1)) = 6617509408282414805499547604931 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21376 through 21503.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (21376 + i + 1) *
      refinedSplineSample (66559 - (21376 + i) + 1)) = 2875414019261327017223896850810 := by
  have hc : boundaryPieceBlock 66559 21376 128 166 351 = 2875414019261327017223896850810 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21503. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66559 - (20608 + i) + 1)) = 9492923427543741822723444455741 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21504 through 21631.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (21504 + i + 1) *
      refinedSplineSample (66559 - (21504 + i) + 1)) = 3515065600331039370398020914916 := by
  have hc : boundaryPieceBlock 66559 21504 128 167 350 = 3515065600331039370398020914916 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21631. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66559 - (20608 + i) + 1)) = 13007989027874781193121465370657 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21632 through 21759.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66559 - (21632 + i) + 1)) = 4205938466781742183368918296570 := by
  have hc : boundaryPieceBlock 66559 21632 128 168 349 = 4205938466781742183368918296570 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21759. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66559 - (20608 + i) + 1)) = 17213927494656523376490383667227 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21760 through 21887.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (21760 + i + 1) *
      refinedSplineSample (66559 - (21760 + i) + 1)) = 4948195353278958491371503845283 := by
  have hc : boundaryPieceBlock 66559 21760 128 169 348 = 4948195353278958491371503845283 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21887. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66559 - (20608 + i) + 1)) = 22162122847935481867861887512510 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21888 through 22015.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (21888 + i + 1) *
      refinedSplineSample (66559 - (21888 + i) + 1)) = 5741826113692009085249450531726 := by
  have hc : boundaryPieceBlock 66559 21888 128 170 347 = 5741826113692009085249450531726 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 22015. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66559 - (20608 + i) + 1)) = 27903948961627490953111338044236 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22016 through 22143.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (22016 + i + 1) *
      refinedSplineSample (66559 - (22016 + i) + 1)) = 6586699039725848817430955679678 := by
  have hc : boundaryPieceBlock 66559 22016 128 171 346 = 6586699039725848817430955679678 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 22143. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66559 - (20608 + i) + 1)) = 34490648001353339770542293723914 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22144 through 22271.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (22144 + i + 1) *
      refinedSplineSample (66559 - (22144 + i) + 1)) = 7482439987742446647839352517181 := by
  have hc : boundaryPieceBlock 66559 22144 128 172 345 = 7482439987742446647839352517181 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 22271. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66559 - (20608 + i) + 1)) = 41973087989095786418381646241095 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22272 through 22399.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (22272 + i + 1) *
      refinedSplineSample (66559 - (22272 + i) + 1)) = 8428372570241884247965239863001 := by
  have hc : boundaryPieceBlock 66559 22272 128 173 344 = 8428372570241884247965239863001 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 22399. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66559 - (20608 + i) + 1)) = 50401460559337670666346886104096 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22400 through 22527.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (22400 + i + 1) *
      refinedSplineSample (66559 - (22400 + i) + 1)) = 9423625062251384235807961473177 := by
  have hc : boundaryPieceBlock 66559 22400 128 174 343 = 9423625062251384235807961473177 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 22527. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66559 - (20608 + i) + 1)) = 59825085621589054902154847577273 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22528 through 22655.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (22528 + i + 1) *
      refinedSplineSample (66559 - (22528 + i) + 1)) = 10467167080118622384498320449487 := by
  have hc : boundaryPieceBlock 66559 22528 128 175 342 = 10467167080118622384498320449487 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 22655. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66559 - (20608 + i) + 1)) = 70292252701707677286653168026760 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 20608 through 22655.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_160 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66559 - (20608 + i) + 1)) = 70292252701707677286653168026760 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
