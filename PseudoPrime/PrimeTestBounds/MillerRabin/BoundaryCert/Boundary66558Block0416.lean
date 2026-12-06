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
/-- Verify the signed convolution on indices 26752 through 26878.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66558 - (26752 + i) + 1)) = 56597216733594661511555913570537 := by
  have hc : boundaryPieceBlock 66558 26752 127 208 309 = 56597216733594661511555913570537 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26879 through 26879.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (26879 + i + 1) *
      refinedSplineSample (66558 - (26879 + i) + 1)) = 450892364438950991809488709723 := by
  have hc : boundaryPieceBlock 66558 26879 1 208 308 = 450892364438950991809488709723 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 26879. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66558 - (26752 + i) + 1)) = 57048109098033612503365402280260 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26880 through 27006.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (26880 + i + 1) *
      refinedSplineSample (66558 - (26880 + i) + 1)) = 57923205969865881548487855008374 := by
  have hc : boundaryPieceBlock 66558 26880 127 209 308 = 57923205969865881548487855008374 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27006. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66558 - (26752 + i) + 1)) = 114971315067899494051853257288634 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27007 through 27007.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (27007 + i + 1) *
      refinedSplineSample (66558 - (27007 + i) + 1)) = 461259098375502617632164600498 := by
  have hc : boundaryPieceBlock 66558 27007 1 209 307 = 461259098375502617632164600498 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27007. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66558 - (26752 + i) + 1)) = 115432574166274996669485421889132 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27008 through 27134.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (27008 + i + 1) *
      refinedSplineSample (66558 - (27008 + i) + 1)) = 59230280775531442094857100694408 := by
  have hc : boundaryPieceBlock 66558 27008 127 210 307 = 59230280775531442094857100694408 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27134. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66558 - (26752 + i) + 1)) = 174662854941806438764342522583540 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27135 through 27135.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (27135 + i + 1) *
      refinedSplineSample (66558 - (27135 + i) + 1)) = 471475944364013243322149849910 := by
  have hc : boundaryPieceBlock 66558 27135 1 210 306 = 471475944364013243322149849910 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27135. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66558 - (26752 + i) + 1)) = 175134330886170452007664672433450 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27136 through 27262.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (27136 + i + 1) *
      refinedSplineSample (66558 - (27136 + i) + 1)) = 60518235020999562138883758455105 := by
  have hc : boundaryPieceBlock 66558 27136 127 211 306 = 60518235020999562138883758455105 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27262. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66558 - (26752 + i) + 1)) = 235652565907170014146548430888555 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27263 through 27263.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (27263 + i + 1) *
      refinedSplineSample (66558 - (27263 + i) + 1)) = 481541656621061837119251672289 := by
  have hc : boundaryPieceBlock 66558 27263 1 211 305 = 481541656621061837119251672289 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27263. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66558 - (26752 + i) + 1)) = 236134107563791075983667682560844 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27264 through 27390.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (27264 + i + 1) *
      refinedSplineSample (66558 - (27264 + i) + 1)) = 61786933221099657340011456550364 := by
  have hc : boundaryPieceBlock 66558 27264 127 212 305 = 61786933221099657340011456550364 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27390. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66558 - (26752 + i) + 1)) = 297921040784890733323679139111208 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27391 through 27391.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (27391 + i + 1) *
      refinedSplineSample (66558 - (27391 + i) + 1)) = 491455262584135416833259108060 := by
  have hc : boundaryPieceBlock 66558 27391 1 212 304 = 491455262584135416833259108060 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27391. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66558 - (26752 + i) + 1)) = 298412496047474868740512398219268 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27392 through 27518.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (27392 + i + 1) *
      refinedSplineSample (66558 - (27392 + i) + 1)) = 63036238612913711764478524851632 := by
  have hc : boundaryPieceBlock 66558 27392 127 213 304 = 63036238612913711764478524851632 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27518. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66558 - (26752 + i) + 1)) = 361448734660388580504990923070900 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27519 through 27519.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (27519 + i + 1) *
      refinedSplineSample (66558 - (27519 + i) + 1)) = 501215572939664109327936159783 := by
  have hc : boundaryPieceBlock 66558 27519 1 213 303 = 501215572939664109327936159783 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27519. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66558 - (26752 + i) + 1)) = 361949950233328244614318859230683 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27520 through 27646.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (27520 + i + 1) *
      refinedSplineSample (66558 - (27520 + i) + 1)) = 64266011842790458267538389265454 := by
  have hc : boundaryPieceBlock 66558 27520 127 214 303 = 64266011842790458267538389265454 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27646. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66558 - (26752 + i) + 1)) = 426215962076118702881857248496137 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27647 through 27647.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (27647 + i + 1) *
      refinedSplineSample (66558 - (27647 + i) + 1)) = 510821585098328146490353323264 := by
  have hc : boundaryPieceBlock 66558 27647 1 214 302 = 510821585098328146490353323264 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27647. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66558 - (26752 + i) + 1)) = 426726783661217031028347601819401 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27648 through 27774.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (27648 + i + 1) *
      refinedSplineSample (66558 - (27648 + i) + 1)) = 65476114008075995132166809717335 := by
  have hc : boundaryPieceBlock 66558 27648 127 215 302 = 65476114008075995132166809717335 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27774. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66558 - (26752 + i) + 1)) = 492202897669293026160514411536736 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27775 through 27775.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (27775 + i + 1) *
      refinedSplineSample (66558 - (27775 + i) + 1)) = 520272092587249991736729313512 := by
  have hc : boundaryPieceBlock 66558 27775 1 215 301 = 520272092587249991736729313512 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27775. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66558 - (26752 + i) + 1)) = 492723169761880276152251140850248 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 26752 through 27775.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_416 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66558 - (26752 + i) + 1)) = 492723169761880276152251140850248 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
