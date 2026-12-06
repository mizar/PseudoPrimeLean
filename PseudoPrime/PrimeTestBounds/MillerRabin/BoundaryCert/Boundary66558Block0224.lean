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
/-- Verify the signed convolution on indices 14464 through 14590.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66558 - (14464 + i) + 1)) = -1862928553282088568011117344 := by
  have hc : boundaryPieceBlock 66558 14464 127 112 405 = -1862928553282088568011117344 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14591 through 14591.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (14591 + i + 1) *
      refinedSplineSample (66558 - (14591 + i) + 1)) = 14730390194024496630404051 := by
  have hc : boundaryPieceBlock 66558 14591 1 112 404 = 14730390194024496630404051 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 14591. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66558 - (14464 + i) + 1)) = -1848198163088064071380713293 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14592 through 14718.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (14592 + i + 1) *
      refinedSplineSample (66558 - (14592 + i) + 1)) = 6505857849671545413829158709 := by
  have hc : boundaryPieceBlock 66558 14592 127 113 404 = 6505857849671545413829158709 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 14718. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66558 - (14464 + i) + 1)) = 4657659686583481342448445416 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14719 through 14719.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (14719 + i + 1) *
      refinedSplineSample (66558 - (14719 + i) + 1)) = 91332685120878798392927244 := by
  have hc : boundaryPieceBlock 66558 14719 1 113 403 = 91332685120878798392927244 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 14719. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66558 - (14464 + i) + 1)) = 4748992371704360140841372660 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14720 through 14846.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (14720 + i + 1) *
      refinedSplineSample (66558 - (14720 + i) + 1)) = 17612503026950525937692653100 := by
  have hc : boundaryPieceBlock 66558 14720 127 114 403 = 17612503026950525937692653100 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 14846. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66558 - (14464 + i) + 1)) = 22361495398654886078534025760 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14847 through 14847.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (14847 + i + 1) *
      refinedSplineSample (66558 - (14847 + i) + 1)) = 189625461383686388772342039 := by
  have hc : boundaryPieceBlock 66558 14847 1 114 402 = 189625461383686388772342039 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 14847. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66558 - (14464 + i) + 1)) = 22551120860038572467306367799 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14848 through 14974.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (14848 + i + 1) *
      refinedSplineSample (66558 - (14848 + i) + 1)) = 31447958087979878643995244050 := by
  have hc : boundaryPieceBlock 66558 14848 127 115 402 = 31447958087979878643995244050 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 14974. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66558 - (14464 + i) + 1)) = 53999078948018451111301611849 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14975 through 14975.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (14975 + i + 1) *
      refinedSplineSample (66558 - (14975 + i) + 1)) = 309028868028361680345909396 := by
  have hc : boundaryPieceBlock 66558 14975 1 115 401 = 309028868028361680345909396 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 14975. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66558 - (14464 + i) + 1)) = 54308107816046812791647521245 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14976 through 15102.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (14976 + i + 1) *
      refinedSplineSample (66558 - (14976 + i) + 1)) = 47872392726364050750604457840 := by
  have hc : boundaryPieceBlock 66558 14976 127 116 401 = 47872392726364050750604457840 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15102. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66558 - (14464 + i) + 1)) = 102180500542410863542251979085 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15103 through 15103.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (15103 + i + 1) *
      refinedSplineSample (66558 - (15103 + i) + 1)) = 447910294158850550461889355 := by
  have hc : boundaryPieceBlock 66558 15103 1 116 400 = 447910294158850550461889355 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15103. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66558 - (14464 + i) + 1)) = 102628410836569714092713868440 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15104 through 15230.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (15104 + i + 1) *
      refinedSplineSample (66558 - (15104 + i) + 1)) = 66607700080493253257427299026 := by
  have hc : boundaryPieceBlock 66558 15104 127 117 400 = 66607700080493253257427299026 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15230. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66558 - (14464 + i) + 1)) = 169236110917062967350141167466 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15231 through 15231.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (15231 + i + 1) *
      refinedSplineSample (66558 - (15231 + i) + 1)) = 603513913880905355153957160 := by
  have hc : boundaryPieceBlock 66558 15231 1 117 399 = 603513913880905355153957160 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15231. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66558 - (14464 + i) + 1)) = 169839624830943872705295124626 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15232 through 15358.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (15232 + i + 1) *
      refinedSplineSample (66558 - (15232 + i) + 1)) = 87229934193822565190014957732 := by
  have hc : boundaryPieceBlock 66558 15232 127 118 399 = 87229934193822565190014957732 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15358. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66558 - (14464 + i) + 1)) = 257069559024766437895310082358 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15359 through 15359.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (15359 + i + 1) *
      refinedSplineSample (66558 - (15359 + i) + 1)) = 771927140520804251984819496 := by
  have hc : boundaryPieceBlock 66558 15359 1 118 398 = 771927140520804251984819496 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15359. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66558 - (14464 + i) + 1)) = 257841486165287242147294901854 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15360 through 15486.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (15360 + i + 1) *
      refinedSplineSample (66558 - (15360 + i) + 1)) = 109176399994431584230826022201 := by
  have hc : boundaryPieceBlock 66558 15360 127 119 398 = 109176399994431584230826022201 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15486. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66558 - (14464 + i) + 1)) = 367017886159718826378120924055 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15487 through 15487.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (15487 + i + 1) *
      refinedSplineSample (66558 - (15487 + i) + 1)) = 948211332879854519300365948 := by
  have hc : boundaryPieceBlock 66558 15487 1 119 397 = 948211332879854519300365948 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15487. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66558 - (14464 + i) + 1)) = 367966097492598680897421290003 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 14464 through 15487.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_224 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66558 - (14464 + i) + 1)) = 367966097492598680897421290003 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
