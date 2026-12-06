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
/-- Verify the signed convolution on indices 54400 through 54525.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66557 - (54400 + i) + 1)) = 8850469693855676810062499134 := by
  have hc : boundaryPieceBlock 66557 54400 126 424 93 = 8850469693855676810062499134 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54526 through 54527.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (54526 + i + 1) *
      refinedSplineSample (66557 - (54526 + i) + 1)) = 127412011969771136887996899 := by
  have hc : boundaryPieceBlock 66557 54526 2 424 92 = 127412011969771136887996899 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 54527. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66557 - (54400 + i) + 1)) = 8977881705825447946950496033 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54528 through 54653.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (54528 + i + 1) *
      refinedSplineSample (66557 - (54528 + i) + 1)) = 7198760451097615269915744394 := by
  have hc : boundaryPieceBlock 66557 54528 126 425 92 = 7198760451097615269915744394 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 54653. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66557 - (54400 + i) + 1)) = 16176642156923063216866240427 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54654 through 54655.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (54654 + i + 1) *
      refinedSplineSample (66557 - (54654 + i) + 1)) = 101226373334753621023759250 := by
  have hc : boundaryPieceBlock 66557 54654 2 425 91 = 101226373334753621023759250 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 54655. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66557 - (54400 + i) + 1)) = 16277868530257816837889999677 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54656 through 54781.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (54656 + i + 1) *
      refinedSplineSample (66557 - (54656 + i) + 1)) = 5587174182110810116704303093 := by
  have hc : boundaryPieceBlock 66557 54656 126 426 91 = 5587174182110810116704303093 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 54781. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66557 - (54400 + i) + 1)) = 21865042712368626954594302770 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54782 through 54783.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (54782 + i + 1) *
      refinedSplineSample (66557 - (54782 + i) + 1)) = 76515750004409601580498702 := by
  have hc : boundaryPieceBlock 66557 54782 2 426 90 = 76515750004409601580498702 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 54783. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66557 - (54400 + i) + 1)) = 21941558462373036556174801472 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54784 through 54909.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (54784 + i + 1) *
      refinedSplineSample (66557 - (54784 + i) + 1)) = 4115124462276538233208420482 := by
  have hc : boundaryPieceBlock 66557 54784 126 427 90 = 4115124462276538233208420482 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 54909. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66557 - (54400 + i) + 1)) = 26056682924649574789383221954 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54910 through 54911.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (54910 + i + 1) *
      refinedSplineSample (66557 - (54910 + i) + 1)) = 54700115033715774955519959 := by
  have hc : boundaryPieceBlock 66557 54910 2 427 89 = 54700115033715774955519959 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 54911. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66557 - (54400 + i) + 1)) = 26111383039683290564338741913 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54912 through 55037.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (54912 + i + 1) *
      refinedSplineSample (66557 - (54912 + i) + 1)) = 2859011967408355120788873354 := by
  have hc : boundaryPieceBlock 66557 54912 126 428 89 = 2859011967408355120788873354 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 55037. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66557 - (54400 + i) + 1)) = 28970395007091645685127615267 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55038 through 55039.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (55038 + i + 1) *
      refinedSplineSample (66557 - (55038 + i) + 1)) = 36796338543523177115763570 := by
  have hc : boundaryPieceBlock 66557 55038 2 428 88 = 36796338543523177115763570 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 55039. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66557 - (54400 + i) + 1)) = 29007191345635168862243378837 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55040 through 55165.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (55040 + i + 1) *
      refinedSplineSample (66557 - (55040 + i) + 1)) = 1878499135332392077640341220 := by
  have hc : boundaryPieceBlock 66557 55040 126 429 88 = 1878499135332392077640341220 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 55165. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66557 - (54400 + i) + 1)) = 30885690480967560939883720057 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55166 through 55167.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (55166 + i + 1) *
      refinedSplineSample (66557 - (55166 + i) + 1)) = 23629705059117151583314232 := by
  have hc : boundaryPieceBlock 66557 55166 2 429 87 = 23629705059117151583314232 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 55167. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66557 - (54400 + i) + 1)) = 30909320186026678091467034289 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55168 through 55293.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (55168 + i + 1) *
      refinedSplineSample (66557 - (55168 + i) + 1)) = 1195582926037362440529704350 := by
  have hc : boundaryPieceBlock 66557 55168 126 430 87 = 1195582926037362440529704350 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 55293. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66557 - (54400 + i) + 1)) = 32104903112064040531996738639 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55294 through 55295.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (55294 + i + 1) *
      refinedSplineSample (66557 - (55294 + i) + 1)) = 15071535561138292103040220 := by
  have hc : boundaryPieceBlock 66557 55294 2 430 86 = 15071535561138292103040220 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 55295. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66557 - (54400 + i) + 1)) = 32119974647625178824099778859 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55296 through 55421.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (55296 + i + 1) *
      refinedSplineSample (66557 - (55296 + i) + 1)) = 791224120276307701754502472 := by
  have hc : boundaryPieceBlock 66557 55296 126 431 86 = 791224120276307701754502472 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 55421. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66557 - (54400 + i) + 1)) = 32911198767901486525854281331 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55422 through 55423.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (55422 + i + 1) *
      refinedSplineSample (66557 - (55422 + i) + 1)) = 10726248692042095645388591 := by
  have hc : boundaryPieceBlock 66557 55422 2 431 85 = 10726248692042095645388591 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 55423. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66557 - (54400 + i) + 1)) = 32921925016593528621499669922 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 54400 through 55423.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_848 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66557 - (54400 + i) + 1)) = 32921925016593528621499669922 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
