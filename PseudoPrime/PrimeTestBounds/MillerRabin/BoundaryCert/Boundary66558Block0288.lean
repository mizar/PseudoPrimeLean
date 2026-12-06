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
/-- Verify the signed convolution on indices 18560 through 18686.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66558 - (18560 + i) + 1)) = -899493012272196756727404983989 := by
  have hc : boundaryPieceBlock 66558 18560 127 144 373 = -899493012272196756727404983989 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18687 through 18687.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (18687 + i + 1) *
      refinedSplineSample (66558 - (18687 + i) + 1)) = -7448352619307806579260168175 := by
  have hc : boundaryPieceBlock 66558 18687 1 144 372 = -7448352619307806579260168175 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 18687. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66558 - (18560 + i) + 1)) = -906941364891504563306665152164 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18688 through 18814.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (18688 + i + 1) *
      refinedSplineSample (66558 - (18688 + i) + 1)) = -990094549071385264646955013398 := by
  have hc : boundaryPieceBlock 66558 18688 127 145 372 = -990094549071385264646955013398 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 18814. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66558 - (18560 + i) + 1)) = -1897035913962889827953620165562 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18815 through 18815.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (18815 + i + 1) *
      refinedSplineSample (66558 - (18815 + i) + 1)) = -8132908951953335953016676418 := by
  have hc : boundaryPieceBlock 66558 18815 1 145 371 = -8132908951953335953016676418 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 18815. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66558 - (18560 + i) + 1)) = -1905168822914843163906636841980 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18816 through 18942.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (18816 + i + 1) *
      refinedSplineSample (66558 - (18816 + i) + 1)) = -1072543848761619149756479963280 := by
  have hc : boundaryPieceBlock 66558 18816 127 146 371 = -1072543848761619149756479963280 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 18942. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66558 - (18560 + i) + 1)) = -2977712671676462313663116805260 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18943 through 18943.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (18943 + i + 1) *
      refinedSplineSample (66558 - (18943 + i) + 1)) = -8743430646545777813426488602 := by
  have hc : boundaryPieceBlock 66558 18943 1 146 370 = -8743430646545777813426488602 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 18943. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66558 - (18560 + i) + 1)) = -2986456102323008091476543293862 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18944 through 19070.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (18944 + i + 1) *
      refinedSplineSample (66558 - (18944 + i) + 1)) = -1144315146585000053047179493488 := by
  have hc : boundaryPieceBlock 66558 18944 127 147 370 = -1144315146585000053047179493488 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19070. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66558 - (18560 + i) + 1)) = -4130771248908008144523722787350 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19071 through 19071.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (19071 + i + 1) *
      refinedSplineSample (66558 - (19071 + i) + 1)) = -9259735977304224465046295120 := by
  have hc : boundaryPieceBlock 66558 19071 1 147 369 = -9259735977304224465046295120 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19071. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66558 - (18560 + i) + 1)) = -4140030984885312368988769082470 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19072 through 19198.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (19072 + i + 1) *
      refinedSplineSample (66558 - (19072 + i) + 1)) = -1202813102806516165300488183847 := by
  have hc : boundaryPieceBlock 66558 19072 127 148 369 = -1202813102806516165300488183847 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19198. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66558 - (18560 + i) + 1)) = -5342844087691828534289257266317 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19199 through 19199.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (19199 + i + 1) *
      refinedSplineSample (66558 - (19199 + i) + 1)) = -9661168486302432382526170872 := by
  have hc : boundaryPieceBlock 66558 19199 1 148 368 = -9661168486302432382526170872 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19199. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66558 - (18560 + i) + 1)) = -5352505256178130966671783437189 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19200 through 19326.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (19200 + i + 1) *
      refinedSplineSample (66558 - (19200 + i) + 1)) = -1245396886652459178408142140691 := by
  have hc : boundaryPieceBlock 66558 19200 127 149 368 = -1245396886652459178408142140691 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19326. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66558 - (18560 + i) + 1)) = -6597902142830590145079925577880 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19327 through 19327.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (19327 + i + 1) *
      refinedSplineSample (66558 - (19327 + i) + 1)) = -9926833563328095688566748554 := by
  have hc : boundaryPieceBlock 66558 19327 1 149 367 = -9926833563328095688566748554 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19327. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66558 - (18560 + i) + 1)) = -6607828976393918240768492326434 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19328 through 19454.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (19328 + i + 1) *
      refinedSplineSample (66558 - (19328 + i) + 1)) = -1269409166118989084860157835427 := by
  have hc : boundaryPieceBlock 66558 19328 127 150 367 = -1269409166118989084860157835427 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19454. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66558 - (18560 + i) + 1)) = -7877238142512907325628650161861 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19455 through 19455.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (19455 + i + 1) *
      refinedSplineSample (66558 - (19455 + i) + 1)) = -10035798812149346595683991957 := by
  have hc : boundaryPieceBlock 66558 19455 1 150 366 = -10035798812149346595683991957 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19455. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66558 - (18560 + i) + 1)) = -7887273941325056672224334153818 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19456 through 19582.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (19456 + i + 1) *
      refinedSplineSample (66558 - (19456 + i) + 1)) = -1272190822173761296117771636114 := by
  have hc : boundaryPieceBlock 66558 19456 127 151 366 = -1272190822173761296117771636114 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19582. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66558 - (18560 + i) + 1)) = -9159464763498817968342105789932 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19583 through 19583.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (19583 + i + 1) *
      refinedSplineSample (66558 - (19583 + i) + 1)) = -9967137787810853815805976135 := by
  have hc : boundaryPieceBlock 66558 19583 1 151 365 = -9967137787810853815805976135 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19583. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66558 - (18560 + i) + 1)) = -9169431901286628822157911766067 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 18560 through 19583.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_288 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66558 - (18560 + i) + 1)) = -9169431901286628822157911766067 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
