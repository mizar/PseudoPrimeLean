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
/-- Verify the signed convolution on indices 56448 through 56572.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66556 - (56448 + i) + 1)) = 2291305973929287815127443749 := by
  have hc : boundaryPieceBlock 66556 56448 125 440 77 = 2291305973929287815127443749 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56573 through 56575.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (56573 + i + 1) *
      refinedSplineSample (66556 - (56573 + i) + 1)) = 53667885507584777461231028 := by
  have hc : boundaryPieceBlock 66556 56573 3 440 76 = 53667885507584777461231028 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 56575. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66556 - (56448 + i) + 1)) = 2344973859436872592588674777 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56576 through 56700.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (56576 + i + 1) *
      refinedSplineSample (66556 - (56576 + i) + 1)) = 2136126364534094748895487429 := by
  have hc : boundaryPieceBlock 66556 56576 125 441 76 = 2136126364534094748895487429 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 56700. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66556 - (56448 + i) + 1)) = 4481100223970967341484162206 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56701 through 56703.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (56701 + i + 1) *
      refinedSplineSample (66556 - (56701 + i) + 1)) = 48384731456757470027167852 := by
  have hc : boundaryPieceBlock 66556 56701 3 441 75 = 48384731456757470027167852 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 56703. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66556 - (56448 + i) + 1)) = 4529484955427724811511330058 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56704 through 56828.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (56704 + i + 1) *
      refinedSplineSample (66556 - (56704 + i) + 1)) = 1862467344508005770978990282 := by
  have hc : boundaryPieceBlock 66556 56704 125 442 75 = 1862467344508005770978990282 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 56828. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66556 - (56448 + i) + 1)) = 6391952299935730582490320340 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56829 through 56831.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (56829 + i + 1) *
      refinedSplineSample (66556 - (56829 + i) + 1)) = 40699700189168784622888509 := by
  have hc : boundaryPieceBlock 66556 56829 3 442 74 = 40699700189168784622888509 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 56831. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66556 - (56448 + i) + 1)) = 6432652000124899367113208849 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56832 through 56956.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (56832 + i + 1) *
      refinedSplineSample (66556 - (56832 + i) + 1)) = 1512645239502197509716490720 := by
  have hc : boundaryPieceBlock 66556 56832 125 443 74 = 1512645239502197509716490720 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 56956. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66556 - (56448 + i) + 1)) = 7945297239627096876829699569 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56957 through 56959.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (56957 + i + 1) *
      refinedSplineSample (66556 - (56957 + i) + 1)) = 31696450898194714826563602 := by
  have hc : boundaryPieceBlock 66556 56957 3 443 73 = 31696450898194714826563602 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 56959. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66556 - (56448 + i) + 1)) = 7976993690525291591656263171 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56960 through 57084.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (56960 + i + 1) *
      refinedSplineSample (66556 - (56960 + i) + 1)) = 1111724481304365704756261519 := by
  have hc : boundaryPieceBlock 66556 56960 125 444 73 = 1111724481304365704756261519 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 57084. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66556 - (56448 + i) + 1)) = 9088718171829657296412524690 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57085 through 57087.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (57085 + i + 1) *
      refinedSplineSample (66556 - (57085 + i) + 1)) = 21566067562207529022476322 := by
  have hc : boundaryPieceBlock 66556 57085 3 444 72 = 21566067562207529022476322 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 57087. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66556 - (56448 + i) + 1)) = 9110284239391864825435001012 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57088 through 57212.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (57088 + i + 1) *
      refinedSplineSample (66556 - (57088 + i) + 1)) = 683738162553148599729711238 := by
  have hc : boundaryPieceBlock 66556 57088 125 445 72 = 683738162553148599729711238 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 57212. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66556 - (56448 + i) + 1)) = 9794022401945013425164712250 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57213 through 57215.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (57213 + i + 1) *
      refinedSplineSample (66556 - (57213 + i) + 1)) = 11393418233120564612123142 := by
  have hc : boundaryPieceBlock 66556 57213 3 445 71 = 11393418233120564612123142 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 57215. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66556 - (56448 + i) + 1)) = 9805415820178133989776835392 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57216 through 57340.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (57216 + i + 1) *
      refinedSplineSample (66556 - (57216 + i) + 1)) = 288787401060313972092025605 := by
  have hc : boundaryPieceBlock 66556 57216 125 446 71 = 288787401060313972092025605 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 57340. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66556 - (56448 + i) + 1)) = 10094203221238447961868860997 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57341 through 57343.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (57341 + i + 1) *
      refinedSplineSample (66556 - (57341 + i) + 1)) = 2888554220955954625909907 := by
  have hc : boundaryPieceBlock 66556 57341 3 446 70 = 2888554220955954625909907 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 57343. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66556 - (56448 + i) + 1)) = 10097091775459403916494770904 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57344 through 57468.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (57344 + i + 1) *
      refinedSplineSample (66556 - (57344 + i) + 1)) = 270613571674562973436027 := by
  have hc : boundaryPieceBlock 66556 57344 125 447 70 = 270613571674562973436027 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 57468. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66556 - (56448 + i) + 1)) = 10097362389031078479468206931 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57469 through 57471.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (57469 + i + 1) *
      refinedSplineSample (66556 - (57469 + i) + 1)) = -2464256255649071327772594 := by
  have hc : boundaryPieceBlock 66556 57469 3 447 69 = -2464256255649071327772594 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 56448 through 57471. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66556 - (56448 + i) + 1)) = 10094898132775429408140434337 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 56448 through 57471.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_880 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66556 - (56448 + i) + 1)) = 10094898132775429408140434337 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
