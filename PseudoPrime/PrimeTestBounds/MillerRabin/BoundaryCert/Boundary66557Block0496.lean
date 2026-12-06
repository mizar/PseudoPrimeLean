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

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31872 through 31997.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66557 - (31872 + i) + 1)) = 91484383324108369410560459951801 := by
  have hc : boundaryPieceBlock 66557 31872 126 248 269 = 91484383324108369410560459951801 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31998 through 31999.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (31998 + i + 1) *
      refinedSplineSample (66557 - (31998 + i) + 1)) = 1454781296632145139828868582014 := by
  have hc : boundaryPieceBlock 66557 31998 2 248 268 = 1454781296632145139828868582014 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 31999. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66557 - (31872 + i) + 1)) = 92939164620740514550389328533815 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32000 through 32125.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (32000 + i + 1) *
      refinedSplineSample (66557 - (32000 + i) + 1)) = 91807529148260930150573447994841 := by
  have hc : boundaryPieceBlock 66557 32000 126 249 268 = 91807529148260930150573447994841 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32125. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66557 - (31872 + i) + 1)) = 184746693769001444700962776528656 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32126 through 32127.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (32126 + i + 1) *
      refinedSplineSample (66557 - (32126 + i) + 1)) = 1459657737085335206530217045908 := by
  have hc : boundaryPieceBlock 66557 32126 2 249 267 = 1459657737085335206530217045908 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32127. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66557 - (31872 + i) + 1)) = 186206351506086779907492993574564 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32128 through 32253.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (32128 + i + 1) *
      refinedSplineSample (66557 - (32128 + i) + 1)) = 92098778244161786986077041149721 := by
  have hc : boundaryPieceBlock 66557 32128 126 250 267 = 92098778244161786986077041149721 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32253. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66557 - (31872 + i) + 1)) = 278305129750248566893570034724285 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32254 through 32255.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (32254 + i + 1) *
      refinedSplineSample (66557 - (32254 + i) + 1)) = 1464027040572329320003334394316 := by
  have hc : boundaryPieceBlock 66557 32254 2 250 266 = 1464027040572329320003334394316 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32255. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66557 - (31872 + i) + 1)) = 279769156790820896213573369118601 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32256 through 32381.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (32256 + i + 1) *
      refinedSplineSample (66557 - (32256 + i) + 1)) = 92358038714764464976219485015663 := by
  have hc : boundaryPieceBlock 66557 32256 126 251 266 = 92358038714764464976219485015663 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32381. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66557 - (31872 + i) + 1)) = 372127195505585361189792854134264 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32382 through 32383.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (32382 + i + 1) *
      refinedSplineSample (66557 - (32382 + i) + 1)) = 1467887895579193785870020259214 := by
  have hc : boundaryPieceBlock 66557 32382 2 251 265 = 1467887895579193785870020259214 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32383. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66557 - (31872 + i) + 1)) = 373595083401164554975662874393478 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32384 through 32509.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (32384 + i + 1) *
      refinedSplineSample (66557 - (32384 + i) + 1)) = 92585185617888574260819114539951 := by
  have hc : boundaryPieceBlock 66557 32384 126 252 265 = 92585185617888574260819114539951 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32509. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66557 - (31872 + i) + 1)) = 466180269019053129236481988933429 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32510 through 32511.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (32510 + i + 1) *
      refinedSplineSample (66557 - (32510 + i) + 1)) = 1471237676622448531789421371944 := by
  have hc : boundaryPieceBlock 66557 32510 2 252 264 = 1471237676622448531789421371944 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32511. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66557 - (31872 + i) + 1)) = 467651506695675577768271410305373 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32512 through 32637.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (32512 + i + 1) *
      refinedSplineSample (66557 - (32512 + i) + 1)) = 92780072565054515736053489186622 := by
  have hc : boundaryPieceBlock 66557 32512 126 253 264 = 92780072565054515736053489186622 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32637. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66557 - (31872 + i) + 1)) = 560431579260730093504324899491995 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32638 through 32639.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (32638 + i + 1) *
      refinedSplineSample (66557 - (32638 + i) + 1)) = 1474074582142102288911368567568 := by
  have hc : boundaryPieceBlock 66557 32638 2 253 263 = 1474074582142102288911368567568 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32639. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66557 - (31872 + i) + 1)) = 561905653842872195793236268059563 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32640 through 32765.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (32640 + i + 1) *
      refinedSplineSample (66557 - (32640 + i) + 1)) = 92942627953957276098252084229516 := by
  have hc : boundaryPieceBlock 66557 32640 126 254 263 = 92942627953957276098252084229516 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32765. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66557 - (31872 + i) + 1)) = 654848281796829471891488352289079 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32766 through 32767.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (32766 + i + 1) *
      refinedSplineSample (66557 - (32766 + i) + 1)) = 1476398049302165327760876831942 := by
  have hc : boundaryPieceBlock 66557 32766 2 254 262 = 1476398049302165327760876831942 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32767. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66557 - (31872 + i) + 1)) = 656324679846131637219249229121021 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32768 through 32893.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (32768 + i + 1) *
      refinedSplineSample (66557 - (32768 + i) + 1)) = 93072813232784148311549527968872 := by
  have hc : boundaryPieceBlock 66557 32768 126 255 262 = 93072813232784148311549527968872 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32893. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66557 - (31872 + i) + 1)) = 749397493078915785530798757089893 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32894 through 32895.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (32894 + i + 1) *
      refinedSplineSample (66557 - (32894 + i) + 1)) = 1478207248852128811684622250509 := by
  have hc : boundaryPieceBlock 66557 32894 2 255 261 = 1478207248852128811684622250509 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 31872 through 32895. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66557 - (31872 + i) + 1)) = 750875700327767914342483379340402 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 31872 through 32895.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_496 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66557 - (31872 + i) + 1)) = 750875700327767914342483379340402 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
