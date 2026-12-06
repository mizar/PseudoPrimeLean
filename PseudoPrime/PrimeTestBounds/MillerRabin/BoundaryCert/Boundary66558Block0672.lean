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
/-- Verify the signed convolution on indices 43136 through 43262.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66558 - (43136 + i) + 1)) = 17513276690726623333491690512005 := by
  have hc : boundaryPieceBlock 66558 43136 127 336 181 = 17513276690726623333491690512005 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43263 through 43263.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (43263 + i + 1) *
      refinedSplineSample (66558 - (43263 + i) + 1)) = 132779629652510684528098869483 := by
  have hc : boundaryPieceBlock 66558 43263 1 336 180 = 132779629652510684528098869483 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43263. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66558 - (43136 + i) + 1)) = 17646056320379134018019789381488 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43264 through 43390.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (43264 + i + 1) *
      refinedSplineSample (66558 - (43264 + i) + 1)) = 16224671365818170472172105211716 := by
  have hc : boundaryPieceBlock 66558 43264 127 337 180 = 16224671365818170472172105211716 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43390. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66558 - (43136 + i) + 1)) = 33870727686197304490191894593204 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43391 through 43391.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (43391 + i + 1) *
      refinedSplineSample (66558 - (43391 + i) + 1)) = 122776090226072342755265457238 := by
  have hc : boundaryPieceBlock 66558 43391 1 337 179 = 122776090226072342755265457238 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43391. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66558 - (43136 + i) + 1)) = 33993503776423376832947160050442 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43392 through 43518.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (43392 + i + 1) *
      refinedSplineSample (66558 - (43392 + i) + 1)) = 14973177274247128761308680793084 := by
  have hc : boundaryPieceBlock 66558 43392 127 338 179 = 14973177274247128761308680793084 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43518. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66558 - (43136 + i) + 1)) = 48966681050670505594255840843526 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43519 through 43519.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (43519 + i + 1) *
      refinedSplineSample (66558 - (43519 + i) + 1)) = 113074119926464274740194522620 := by
  have hc : boundaryPieceBlock 66558 43519 1 338 178 = 113074119926464274740194522620 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43519. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66558 - (43136 + i) + 1)) = 49079755170596969868996035366146 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43520 through 43646.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (43520 + i + 1) *
      refinedSplineSample (66558 - (43520 + i) + 1)) = 13761109253688536468978661098888 := by
  have hc : boundaryPieceBlock 66558 43520 127 339 178 = 13761109253688536468978661098888 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43646. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66558 - (43136 + i) + 1)) = 62840864424285506337974696465034 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43647 through 43647.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (43647 + i + 1) *
      refinedSplineSample (66558 - (43647 + i) + 1)) = 103691207163774624776939974128 := by
  have hc : boundaryPieceBlock 66558 43647 1 339 177 = 103691207163774624776939974128 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43647. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66558 - (43136 + i) + 1)) = 62944555631449280962751636439162 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43648 through 43774.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (43648 + i + 1) *
      refinedSplineSample (66558 - (43648 + i) + 1)) = 12590587065488987073546667403656 := by
  have hc : boundaryPieceBlock 66558 43648 127 340 177 = 12590587065488987073546667403656 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43774. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66558 - (43136 + i) + 1)) = 75535142696938268036298303842818 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43775 through 43775.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (43775 + i + 1) *
      refinedSplineSample (66558 - (43775 + i) + 1)) = 94643231904345628890251711457 := by
  have hc : boundaryPieceBlock 66558 43775 1 340 176 = 94643231904345628890251711457 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43775. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66558 - (43136 + i) + 1)) = 75629785928842613665188555554275 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43776 through 43902.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (43776 + i + 1) *
      refinedSplineSample (66558 - (43776 + i) + 1)) = 11463526067572019966273328952346 := by
  have hc : boundaryPieceBlock 66558 43776 127 341 176 = 11463526067572019966273328952346 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43902. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66558 - (43136 + i) + 1)) = 87093311996414633631461884506621 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43903 through 43903.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (43903 + i + 1) *
      refinedSplineSample (66558 - (43903 + i) + 1)) = 85944467302630398453790734165 := by
  have hc : boundaryPieceBlock 66558 43903 1 341 175 = 85944467302630398453790734165 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43903. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66558 - (43136 + i) + 1)) = 87179256463717264029915675240786 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43904 through 44030.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (43904 + i + 1) *
      refinedSplineSample (66558 - (43904 + i) + 1)) = 10381629451271908910930831786368 := by
  have hc : boundaryPieceBlock 66558 43904 127 342 175 = 10381629451271908910930831786368 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 44030. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66558 - (43136 + i) + 1)) = 97560885914989172940846507027154 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44031 through 44031.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (44031 + i + 1) *
      refinedSplineSample (66558 - (44031 + i) + 1)) = 77607464440566698070632604732 := by
  have hc : boundaryPieceBlock 66558 44031 1 342 174 = 77607464440566698070632604732 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 44031. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66558 - (43136 + i) + 1)) = 97638493379429739638917139631886 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44032 through 44158.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (44032 + i + 1) *
      refinedSplineSample (66558 - (44032 + i) + 1)) = 9346392370040972275678059047478 := by
  have hc : boundaryPieceBlock 66558 44032 127 343 174 = 9346392370040972275678059047478 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 44158. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66558 - (43136 + i) + 1)) = 106984885749470711914595198679364 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44159 through 44159.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (44159 + i + 1) *
      refinedSplineSample (66558 - (44159 + i) + 1)) = 69643182991030385071877843288 := by
  have hc : boundaryPieceBlock 66558 44159 1 343 173 = 69643182991030385071877843288 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 44159. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66558 - (43136 + i) + 1)) = 107054528932461742299667076522652 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 43136 through 44159.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_672 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66558 - (43136 + i) + 1)) = 107054528932461742299667076522652 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
