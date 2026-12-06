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
/-- Verify the signed convolution on indices 30848 through 30974.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66558 - (30848 + i) + 1)) = 88471507727187224801821052235405 := by
  have hc : boundaryPieceBlock 66558 30848 127 240 277 = 88471507727187224801821052235405 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30975 through 30975.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (30975 + i + 1) *
      refinedSplineSample (66558 - (30975 + i) + 1)) = 698936223822331469626245674970 := by
  have hc : boundaryPieceBlock 66558 30975 1 240 276 = 698936223822331469626245674970 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 30975. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66558 - (30848 + i) + 1)) = 89170443951009556271447297910375 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30976 through 31102.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (30976 + i + 1) *
      refinedSplineSample (66558 - (30976 + i) + 1)) = 89048197697744986451769426477265 := by
  have hc : boundaryPieceBlock 66558 30976 127 241 276 = 89048197697744986451769426477265 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31102. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66558 - (30848 + i) + 1)) = 178218641648754542723216724387640 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31103 through 31103.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (31103 + i + 1) *
      refinedSplineSample (66558 - (31103 + i) + 1)) = 703357187448081553652815925200 := by
  have hc : boundaryPieceBlock 66558 31103 1 241 275 = 703357187448081553652815925200 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31103. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66558 - (30848 + i) + 1)) = 178921998836202624276869540312840 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31104 through 31230.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (31104 + i + 1) *
      refinedSplineSample (66558 - (31104 + i) + 1)) = 89594333586195669279905075384312 := by
  have hc : boundaryPieceBlock 66558 31104 127 242 275 = 89594333586195669279905075384312 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31230. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66558 - (30848 + i) + 1)) = 268516332422398293556774615697152 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31231 through 31231.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (31231 + i + 1) *
      refinedSplineSample (66558 - (31231 + i) + 1)) = 707536407170870817462082395872 := by
  have hc : boundaryPieceBlock 66558 31231 1 242 274 = 707536407170870817462082395872 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31231. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66558 - (30848 + i) + 1)) = 269223868829569164374236698093024 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31232 through 31358.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (31232 + i + 1) *
      refinedSplineSample (66558 - (31232 + i) + 1)) = 90109626280254594238884310914098 := by
  have hc : boundaryPieceBlock 66558 31232 127 243 274 = 90109626280254594238884310914098 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31358. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66558 - (30848 + i) + 1)) = 359333495109823758613121009007122 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31359 through 31359.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (31359 + i + 1) *
      refinedSplineSample (66558 - (31359 + i) + 1)) = 711471695131179967628336766892 := by
  have hc : boundaryPieceBlock 66558 31359 1 243 273 = 711471695131179967628336766892 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31359. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66558 - (30848 + i) + 1)) = 360044966804954938580749345774014 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31360 through 31486.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (31360 + i + 1) *
      refinedSplineSample (66558 - (31360 + i) + 1)) = 90593820341407876673319876576102 := by
  have hc : boundaryPieceBlock 66558 31360 127 244 273 = 90593820341407876673319876576102 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31486. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66558 - (30848 + i) + 1)) = 450638787146362815254069222350116 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31487 through 31487.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (31487 + i + 1) *
      refinedSplineSample (66558 - (31487 + i) + 1)) = 715161214517648902652305044200 := by
  have hc : boundaryPieceBlock 66558 31487 1 244 272 = 715161214517648902652305044200 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31487. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66558 - (30848 + i) + 1)) = 451353948360880464156721527394316 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31488 through 31614.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (31488 + i + 1) *
      refinedSplineSample (66558 - (31488 + i) + 1)) = 91046693571475072572966227000256 := by
  have hc : boundaryPieceBlock 66558 31488 127 245 272 = 91046693571475072572966227000256 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31614. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66558 - (30848 + i) + 1)) = 542400641932355536729687754394572 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31615 through 31615.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (31615 + i + 1) *
      refinedSplineSample (66558 - (31615 + i) + 1)) = 718603276295797062717279286400 := by
  have hc : boundaryPieceBlock 66558 31615 1 245 271 = 718603276295797062717279286400 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31615. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66558 - (30848 + i) + 1)) = 543119245208651333792405033680972 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31616 through 31742.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (31616 + i + 1) *
      refinedSplineSample (66558 - (31616 + i) + 1)) = 91468032881456872932917320739147 := by
  have hc : boundaryPieceBlock 66558 31616 127 246 271 = 91468032881456872932917320739147 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31742. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66558 - (30848 + i) + 1)) = 634587278090108206725322354420119 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31743 through 31743.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (31743 + i + 1) *
      refinedSplineSample (66558 - (31743 + i) + 1)) = 721796226134911679622720440880 := by
  have hc : boundaryPieceBlock 66558 31743 1 246 270 = 721796226134911679622720440880 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31743. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66558 - (30848 + i) + 1)) = 635309074316243118404945074860999 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31744 through 31870.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (31744 + i + 1) *
      refinedSplineSample (66558 - (31744 + i) + 1)) = 91857645747352907101240708357639 := by
  have hc : boundaryPieceBlock 66558 31744 127 247 270 = 91857645747352907101240708357639 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31870. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66558 - (30848 + i) + 1)) = 727166720063596025506185783218638 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31871 through 31871.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (31871 + i + 1) *
      refinedSplineSample (66558 - (31871 + i) + 1)) = 724738705565320498076699124268 := by
  have hc : boundaryPieceBlock 66558 31871 1 247 269 = 724738705565320498076699124268 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31871. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66558 - (30848 + i) + 1)) = 727891458769161346004262482342906 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 30848 through 31871.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_480 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66558 - (30848 + i) + 1)) = 727891458769161346004262482342906 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
