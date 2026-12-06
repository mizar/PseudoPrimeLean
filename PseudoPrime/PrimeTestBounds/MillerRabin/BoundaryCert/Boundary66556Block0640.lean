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
/-- Verify the signed convolution on indices 41088 through 41212.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66556 - (41088 + i) + 1)) = 40252542787191024925837705989111 := by
  have hc : boundaryPieceBlock 66556 41088 125 320 197 = 40252542787191024925837705989111 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41213 through 41215.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (41213 + i + 1) *
      refinedSplineSample (66556 - (41213 + i) + 1)) = 948342330956341329870507146261 := by
  have hc : boundaryPieceBlock 66556 41213 3 320 196 = 948342330956341329870507146261 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41215. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66556 - (41088 + i) + 1)) = 41200885118147366255708213135372 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41216 through 41340.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (41216 + i + 1) *
      refinedSplineSample (66556 - (41216 + i) + 1)) = 38773598457027427332401422391531 := by
  have hc : boundaryPieceBlock 66556 41216 125 321 196 = 38773598457027427332401422391531 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41340. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66556 - (41088 + i) + 1)) = 79974483575174793588109635526903 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41341 through 41343.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (41341 + i + 1) *
      refinedSplineSample (66556 - (41341 + i) + 1)) = 912764785946773466347501725181 := by
  have hc : boundaryPieceBlock 66556 41341 3 321 195 = 912764785946773466347501725181 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41343. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66556 - (41088 + i) + 1)) = 80887248361121567054457137252084 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41344 through 41468.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (41344 + i + 1) *
      refinedSplineSample (66556 - (41344 + i) + 1)) = 37288383910310208965413532274104 := by
  have hc : boundaryPieceBlock 66556 41344 125 322 195 = 37288383910310208965413532274104 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41468. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66556 - (41088 + i) + 1)) = 118175632271431776019870669526188 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41469 through 41471.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (41469 + i + 1) *
      refinedSplineSample (66556 - (41469 + i) + 1)) = 877060287395434893756044049633 := by
  have hc : boundaryPieceBlock 66556 41469 3 322 194 = 877060287395434893756044049633 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41471. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66556 - (41088 + i) + 1)) = 119052692558827210913626713575821 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41472 through 41596.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (41472 + i + 1) *
      refinedSplineSample (66556 - (41472 + i) + 1)) = 35798914757345315360687660172489 := by
  have hc : boundaryPieceBlock 66556 41472 125 323 194 = 35798914757345315360687660172489 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41596. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66556 - (41088 + i) + 1)) = 154851607316172526274314373748310 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41597 through 41599.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (41597 + i + 1) *
      refinedSplineSample (66556 - (41597 + i) + 1)) = 841279288905443161788766988706 := by
  have hc : boundaryPieceBlock 66556 41597 3 323 193 = 841279288905443161788766988706 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41599. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66556 - (41088 + i) + 1)) = 155692886605077969436103140737016 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41600 through 41724.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (41600 + i + 1) *
      refinedSplineSample (66556 - (41600 + i) + 1)) = 34307393351102061155905568691068 := by
  have hc : boundaryPieceBlock 66556 41600 125 324 193 = 34307393351102061155905568691068 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41724. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66556 - (41088 + i) + 1)) = 190000279956180030592008709428084 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41725 through 41727.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (41725 + i + 1) *
      refinedSplineSample (66556 - (41725 + i) + 1)) = 805477074469356391573616194752 := by
  have hc : boundaryPieceBlock 66556 41725 3 324 192 = 805477074469356391573616194752 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41727. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66556 - (41088 + i) + 1)) = 190805757030649386983582325622836 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41728 through 41852.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (41728 + i + 1) *
      refinedSplineSample (66556 - (41728 + i) + 1)) = 32816218732981002453598259872490 := by
  have hc : boundaryPieceBlock 66556 41728 125 325 192 = 32816218732981002453598259872490 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41852. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66556 - (41088 + i) + 1)) = 223621975763630389437180585495326 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41853 through 41855.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (41853 + i + 1) *
      refinedSplineSample (66556 - (41853 + i) + 1)) = 769713354188379984607384463740 := by
  have hc : boundaryPieceBlock 66556 41853 3 325 191 = 769713354188379984607384463740 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41855. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66556 - (41088 + i) + 1)) = 224391689117818769421787969959066 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41856 through 41980.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (41856 + i + 1) *
      refinedSplineSample (66556 - (41856 + i) + 1)) = 31327944979013349925187013392151 := by
  have hc : boundaryPieceBlock 66556 41856 125 326 191 = 31327944979013349925187013392151 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41980. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66556 - (41088 + i) + 1)) = 255719634096832119346974983351217 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41981 through 41983.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (41981 + i + 1) *
      refinedSplineSample (66556 - (41981 + i) + 1)) = 734050859785891112328072262832 := by
  have hc : boundaryPieceBlock 66556 41981 3 326 190 = 734050859785891112328072262832 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41983. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66556 - (41088 + i) + 1)) = 256453684956618010459303055614049 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41984 through 42108.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (41984 + i + 1) *
      refinedSplineSample (66556 - (41984 + i) + 1)) = 29845240528785467955523856475850 := by
  have hc : boundaryPieceBlock 66556 41984 125 327 190 = 29845240528785467955523856475850 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 42108. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66556 - (41088 + i) + 1)) = 286298925485403478414826912089899 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42109 through 42111.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (42109 + i + 1) *
      refinedSplineSample (66556 - (42109 + i) + 1)) = 698554925308026548278502742693 := by
  have hc : boundaryPieceBlock 66556 42109 3 327 189 = 698554925308026548278502742693 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 42111. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66556 - (41088 + i) + 1)) = 286997480410711504963105414832592 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 41088 through 42111.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_640 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66556 - (41088 + i) + 1)) = 286997480410711504963105414832592 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
