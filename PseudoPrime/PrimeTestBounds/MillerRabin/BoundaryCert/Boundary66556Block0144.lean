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
/-- Verify the signed convolution on indices 9344 through 9468.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66556 - (9344 + i) + 1)) = 683738162553148599729711238 := by
  have hc : boundaryPieceBlock 66556 9344 125 72 445 = 683738162553148599729711238 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9469 through 9471.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (9469 + i + 1) *
      refinedSplineSample (66556 - (9469 + i) + 1)) = 21566067562207529022476322 := by
  have hc : boundaryPieceBlock 66556 9469 3 72 444 = 21566067562207529022476322 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9471. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66556 - (9344 + i) + 1)) = 705304230115356128752187560 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9472 through 9596.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (9472 + i + 1) *
      refinedSplineSample (66556 - (9472 + i) + 1)) = 1111724481304365704756261519 := by
  have hc : boundaryPieceBlock 66556 9472 125 73 444 = 1111724481304365704756261519 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9596. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66556 - (9344 + i) + 1)) = 1817028711419721833508449079 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9597 through 9599.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (9597 + i + 1) *
      refinedSplineSample (66556 - (9597 + i) + 1)) = 31696450898194714826563602 := by
  have hc : boundaryPieceBlock 66556 9597 3 73 443 = 31696450898194714826563602 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9599. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66556 - (9344 + i) + 1)) = 1848725162317916548335012681 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9600 through 9724.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (9600 + i + 1) *
      refinedSplineSample (66556 - (9600 + i) + 1)) = 1512645239502197509716490720 := by
  have hc : boundaryPieceBlock 66556 9600 125 74 443 = 1512645239502197509716490720 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9724. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66556 - (9344 + i) + 1)) = 3361370401820114058051503401 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9725 through 9727.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (9725 + i + 1) *
      refinedSplineSample (66556 - (9725 + i) + 1)) = 40699700189168784622888509 := by
  have hc : boundaryPieceBlock 66556 9725 3 74 442 = 40699700189168784622888509 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9727. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66556 - (9344 + i) + 1)) = 3402070102009282842674391910 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9728 through 9852.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (9728 + i + 1) *
      refinedSplineSample (66556 - (9728 + i) + 1)) = 1862467344508005770978990282 := by
  have hc : boundaryPieceBlock 66556 9728 125 75 442 = 1862467344508005770978990282 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9852. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66556 - (9344 + i) + 1)) = 5264537446517288613653382192 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9853 through 9855.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (9853 + i + 1) *
      refinedSplineSample (66556 - (9853 + i) + 1)) = 48384731456757470027167852 := by
  have hc : boundaryPieceBlock 66556 9853 3 75 441 = 48384731456757470027167852 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9855. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66556 - (9344 + i) + 1)) = 5312922177974046083680550044 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9856 through 9980.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (9856 + i + 1) *
      refinedSplineSample (66556 - (9856 + i) + 1)) = 2136126364534094748895487429 := by
  have hc : boundaryPieceBlock 66556 9856 125 76 441 = 2136126364534094748895487429 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9980. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66556 - (9344 + i) + 1)) = 7449048542508140832576037473 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9981 through 9983.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (9981 + i + 1) *
      refinedSplineSample (66556 - (9981 + i) + 1)) = 53667885507584777461231028 := by
  have hc : boundaryPieceBlock 66556 9981 3 76 440 = 53667885507584777461231028 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9983. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66556 - (9344 + i) + 1)) = 7502716428015725610037268501 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9984 through 10108.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (9984 + i + 1) *
      refinedSplineSample (66556 - (9984 + i) + 1)) = 2291305973929287815127443749 := by
  have hc : boundaryPieceBlock 66556 9984 125 77 440 = 2291305973929287815127443749 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 10108. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66556 - (9344 + i) + 1)) = 9794022401945013425164712250 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10109 through 10111.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (10109 + i + 1) *
      refinedSplineSample (66556 - (10109 + i) + 1)) = 55709395394696414287366368 := by
  have hc : boundaryPieceBlock 66556 10109 3 77 439 = 55709395394696414287366368 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 10111. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66556 - (9344 + i) + 1)) = 9849731797339709839452078618 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10112 through 10236.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (10112 + i + 1) *
      refinedSplineSample (66556 - (10112 + i) + 1)) = 2296098850505640466670394367 := by
  have hc : boundaryPieceBlock 66556 10112 125 78 439 = 2296098850505640466670394367 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 10236. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66556 - (9344 + i) + 1)) = 12145830647845350306122472985 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10237 through 10239.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (10237 + i + 1) *
      refinedSplineSample (66556 - (10237 + i) + 1)) = 53890486801420854669534597 := by
  have hc : boundaryPieceBlock 66556 10237 3 78 438 = 53890486801420854669534597 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 10239. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66556 - (9344 + i) + 1)) = 12199721134646771160792007582 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10240 through 10364.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (10240 + i + 1) *
      refinedSplineSample (66556 - (10240 + i) + 1)) = 2148454734079189926255918099 := by
  have hc : boundaryPieceBlock 66556 10240 125 79 438 = 2148454734079189926255918099 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 10364. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66556 - (9344 + i) + 1)) = 14348175868725961087047925681 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10365 through 10367.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (10365 + i + 1) *
      refinedSplineSample (66556 - (10365 + i) + 1)) = 48783116351776488170004278 := by
  have hc : boundaryPieceBlock 66556 10365 3 79 437 = 48783116351776488170004278 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 10367. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66556 - (9344 + i) + 1)) = 14396958985077737575217929959 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 9344 through 10367.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_144 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66556 - (9344 + i) + 1)) = 14396958985077737575217929959 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
