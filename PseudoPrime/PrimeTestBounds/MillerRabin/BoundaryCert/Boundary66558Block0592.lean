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
/-- Verify the signed convolution on indices 38016 through 38142.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66558 - (38016 + i) + 1)) = 72314095851292658202741634385769 := by
  have hc : boundaryPieceBlock 66558 38016 127 296 221 = 72314095851292658202741634385769 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38143 through 38143.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (38143 + i + 1) *
      refinedSplineSample (66558 - (38143 + i) + 1)) = 565144755755429259246873741244 := by
  have hc : boundaryPieceBlock 66558 38143 1 296 220 = 565144755755429259246873741244 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38143. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66558 - (38016 + i) + 1)) = 72879240607048087461988508127013 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38144 through 38270.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (38144 + i + 1) *
      refinedSplineSample (66558 - (38144 + i) + 1)) = 71225720972680919631265077373858 := by
  have hc : boundaryPieceBlock 66558 38144 127 297 220 = 71225720972680919631265077373858 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38270. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66558 - (38016 + i) + 1)) = 144104961579729007093253585500871 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38271 through 38271.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (38271 + i + 1) *
      refinedSplineSample (66558 - (38271 + i) + 1)) = 556492613513403099596384929545 := by
  have hc : boundaryPieceBlock 66558 38271 1 297 219 = 556492613513403099596384929545 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38271. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66558 - (38016 + i) + 1)) = 144661454193242410192849970430416 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38272 through 38398.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (38272 + i + 1) *
      refinedSplineSample (66558 - (38272 + i) + 1)) = 70116536896705664093816606926587 := by
  have hc : boundaryPieceBlock 66558 38272 127 298 219 = 70116536896705664093816606926587 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38398. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66558 - (38016 + i) + 1)) = 214777991089948074286666577357003 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38399 through 38399.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (38399 + i + 1) *
      refinedSplineSample (66558 - (38399 + i) + 1)) = 547677607436878056572935081700 := by
  have hc : boundaryPieceBlock 66558 38399 1 298 218 = 547677607436878056572935081700 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38399. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66558 - (38016 + i) + 1)) = 215325668697384952343239512438703 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38400 through 38526.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (38400 + i + 1) *
      refinedSplineSample (66558 - (38400 + i) + 1)) = 68986782774468569886795763201898 := by
  have hc : boundaryPieceBlock 66558 38400 127 299 218 = 68986782774468569886795763201898 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38526. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66558 - (38016 + i) + 1)) = 284312451471853522230035275640601 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38527 through 38527.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (38527 + i + 1) *
      refinedSplineSample (66558 - (38527 + i) + 1)) = 538701489235319740984563298440 := by
  have hc : boundaryPieceBlock 66558 38527 1 299 217 = 538701489235319740984563298440 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38527. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66558 - (38016 + i) + 1)) = 284851152961088841971019838939041 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38528 through 38654.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (38528 + i + 1) *
      refinedSplineSample (66558 - (38528 + i) + 1)) = 67836668958020281268911073817974 := by
  have hc : boundaryPieceBlock 66558 38528 127 300 217 = 67836668958020281268911073817974 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38654. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66558 - (38016 + i) + 1)) = 352687821919109123239930912757015 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38655 through 38655.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (38655 + i + 1) *
      refinedSplineSample (66558 - (38655 + i) + 1)) = 529565833060364849963434454910 := by
  have hc : boundaryPieceBlock 66558 38655 1 300 216 = 529565833060364849963434454910 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38655. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66558 - (38016 + i) + 1)) = 353217387752169488089894347211925 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38656 through 38782.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (38656 + i + 1) *
      refinedSplineSample (66558 - (38656 + i) + 1)) = 66666387503835196290439661737489 := by
  have hc : boundaryPieceBlock 66558 38656 127 301 216 = 66666387503835196290439661737489 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38782. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66558 - (38016 + i) + 1)) = 419883775256004684380334008949414 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38783 through 38783.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (38783 + i + 1) *
      refinedSplineSample (66558 - (38783 + i) + 1)) = 520272092587249991736729313512 := by
  have hc : boundaryPieceBlock 66558 38783 1 301 215 = 520272092587249991736729313512 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38783. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66558 - (38016 + i) + 1)) = 420404047348591934372070738262926 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38784 through 38910.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (38784 + i + 1) *
      refinedSplineSample (66558 - (38784 + i) + 1)) = 65476114008075995132166809717335 := by
  have hc : boundaryPieceBlock 66558 38784 127 302 215 = 65476114008075995132166809717335 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38910. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66558 - (38016 + i) + 1)) = 485880161356667929504237547980261 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38911 through 38911.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (38911 + i + 1) *
      refinedSplineSample (66558 - (38911 + i) + 1)) = 510821585098328146490353323264 := by
  have hc : boundaryPieceBlock 66558 38911 1 302 214 = 510821585098328146490353323264 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38911. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66558 - (38016 + i) + 1)) = 486390982941766257650727901303525 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38912 through 39038.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (38912 + i + 1) *
      refinedSplineSample (66558 - (38912 + i) + 1)) = 64266011842790458267538389265454 := by
  have hc : boundaryPieceBlock 66558 38912 127 303 214 = 64266011842790458267538389265454 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 39038. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66558 - (38016 + i) + 1)) = 550656994784556715918266290568979 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39039 through 39039.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (39039 + i + 1) *
      refinedSplineSample (66558 - (39039 + i) + 1)) = 501215572939664109327936159783 := by
  have hc : boundaryPieceBlock 66558 39039 1 303 213 = 501215572939664109327936159783 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 39039. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66558 - (38016 + i) + 1)) = 551158210357496380027594226728762 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 38016 through 39039.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_592 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66558 - (38016 + i) + 1)) = 551158210357496380027594226728762 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
