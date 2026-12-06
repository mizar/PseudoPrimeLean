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
/-- Verify the signed convolution on indices 24704 through 24831.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66559 - (24704 + i) + 1)) = 33619600721138315432883371359753 := by
  have hc : boundaryPieceBlock 66559 24704 128 192 325 = 33619600721138315432883371359753 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24832 through 24959.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (24832 + i + 1) *
      refinedSplineSample (66559 - (24832 + i) + 1)) = 35146600718331024453730224258239 := by
  have hc : boundaryPieceBlock 66559 24832 128 193 324 = 35146600718331024453730224258239 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 24959. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66559 - (24704 + i) + 1)) = 68766201439469339886613595617992 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24960 through 25087.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (24960 + i + 1) *
      refinedSplineSample (66559 - (24960 + i) + 1)) = 36673936179922214379649216508765 := by
  have hc : boundaryPieceBlock 66559 24960 128 194 323 = 36673936179922214379649216508765 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25087. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66559 - (24704 + i) + 1)) = 105440137619391554266262812126757 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25088 through 25215.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (25088 + i + 1) *
      refinedSplineSample (66559 - (25088 + i) + 1)) = 38199152752231423065058806219957 := by
  have hc : boundaryPieceBlock 66559 25088 128 195 322 = 38199152752231423065058806219957 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25215. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66559 - (24704 + i) + 1)) = 143639290371622977331321618346714 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25216 through 25343.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (25216 + i + 1) *
      refinedSplineSample (66559 - (25216 + i) + 1)) = 39719997551718660665512006210603 := by
  have hc : boundaryPieceBlock 66559 25216 128 196 321 = 39719997551718660665512006210603 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25343. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66559 - (24704 + i) + 1)) = 183359287923341637996833624557317 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25344 through 25471.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (25344 + i + 1) *
      refinedSplineSample (66559 - (25344 + i) + 1)) = 41234408594602486862497376410370 := by
  have hc : boundaryPieceBlock 66559 25344 128 197 320 = 41234408594602486862497376410370 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25471. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66559 - (24704 + i) + 1)) = 224593696517944124859331000967687 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25472 through 25599.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (25472 + i + 1) *
      refinedSplineSample (66559 - (25472 + i) + 1)) = 42740511452310776295214452337187 := by
  have hc : boundaryPieceBlock 66559 25472 128 198 319 = 42740511452310776295214452337187 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25599. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66559 - (24704 + i) + 1)) = 267334207970254901154545453304874 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25600 through 25727.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (25600 + i + 1) *
      refinedSplineSample (66559 - (25600 + i) + 1)) = 44236610572267972723827150673546 := by
  have hc : boundaryPieceBlock 66559 25600 128 199 318 = 44236610572267972723827150673546 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25727. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66559 - (24704 + i) + 1)) = 311570818542522873878372603978420 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25728 through 25855.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66559 - (25728 + i) + 1)) = 45721112334140528258728272160956 := by
  have hc : boundaryPieceBlock 66559 25728 128 200 317 = 45721112334140528258728272160956 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25855. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66559 - (24704 + i) + 1)) = 357291930876663402137100876139376 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25856 through 25983.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (25856 + i + 1) *
      refinedSplineSample (66559 - (25856 + i) + 1)) = 47192596743122121899230147891276 := by
  have hc : boundaryPieceBlock 66559 25856 128 201 316 = 47192596743122121899230147891276 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25983. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66559 - (24704 + i) + 1)) = 404484527619785524036331024030652 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25984 through 26111.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (25984 + i + 1) *
      refinedSplineSample (66559 - (25984 + i) + 1)) = 48649924093774531663300852622173 := by
  have hc : boundaryPieceBlock 66559 25984 128 202 315 = 48649924093774531663300852622173 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 26111. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66559 - (24704 + i) + 1)) = 453134451713560055699631876652825 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26112 through 26239.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (26112 + i + 1) *
      refinedSplineSample (66559 - (26112 + i) + 1)) = 50092113741484625338813217483114 := by
  have hc : boundaryPieceBlock 66559 26112 128 203 314 = 50092113741484625338813217483114 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 26239. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66559 - (24704 + i) + 1)) = 503226565455044681038445094135939 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26240 through 26367.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (26240 + i + 1) *
      refinedSplineSample (66559 - (26240 + i) + 1)) = 51518233714143297251494395435395 := by
  have hc : boundaryPieceBlock 66559 26240 128 204 313 = 51518233714143297251494395435395 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 26367. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66559 - (24704 + i) + 1)) = 554744799169187978289939489571334 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26368 through 26495.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (26368 + i + 1) *
      refinedSplineSample (66559 - (26368 + i) + 1)) = 52927468282368568737254834165180 := by
  have hc : boundaryPieceBlock 66559 26368 128 205 312 = 52927468282368568737254834165180 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 26495. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66559 - (24704 + i) + 1)) = 607672267451556547027194323736514 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26496 through 26623.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (26496 + i + 1) *
      refinedSplineSample (66559 - (26496 + i) + 1)) = 54319144559567477465913811254503 := by
  have hc : boundaryPieceBlock 66559 26496 128 206 311 = 54319144559567477465913811254503 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 26623. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66559 - (24704 + i) + 1)) = 661991412011124024493108134991017 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26624 through 26751.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (26624 + i + 1) *
      refinedSplineSample (66559 - (26624 + i) + 1)) = 55692742319173460500896710814340 := by
  have hc : boundaryPieceBlock 66559 26624 128 207 310 = 55692742319173460500896710814340 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 26751. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66559 - (24704 + i) + 1)) = 717684154330297484994004845805357 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 24704 through 26751.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_192 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66559 - (24704 + i) + 1)) = 717684154330297484994004845805357 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
