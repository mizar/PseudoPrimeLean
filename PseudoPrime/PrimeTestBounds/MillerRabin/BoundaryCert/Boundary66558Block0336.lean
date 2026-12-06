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
/-- Verify the signed convolution on indices 21632 through 21758.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66558 - (21632 + i) + 1)) = 4170455332692125566226870621517 := by
  have hc : boundaryPieceBlock 66558 21632 127 168 349 = 4170455332692125566226870621517 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21759 through 21759.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (21759 + i + 1) *
      refinedSplineSample (66558 - (21759 + i) + 1)) = 35670331396466897278688355392 := by
  have hc : boundaryPieceBlock 66558 21759 1 168 348 = 35670331396466897278688355392 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 21759. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66558 - (21632 + i) + 1)) = 4206125664088592463505558976909 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21760 through 21886.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (21760 + i + 1) *
      refinedSplineSample (66558 - (21760 + i) + 1)) = 4906743474626565354937093286947 := by
  have hc : boundaryPieceBlock 66558 21760 127 169 348 = 4906743474626565354937093286947 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 21886. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66558 - (21632 + i) + 1)) = 9112869138715157818442652263856 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21887 through 21887.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (21887 + i + 1) *
      refinedSplineSample (66558 - (21887 + i) + 1)) = 41668633885820327693688943958 := by
  have hc : boundaryPieceBlock 66558 21887 1 169 347 = 41668633885820327693688943958 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 21887. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66558 - (21632 + i) + 1)) = 9154537772600978146136341207814 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21888 through 22014.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (21888 + i + 1) *
      refinedSplineSample (66558 - (21888 + i) + 1)) = 5694005412734873804094028791588 := by
  have hc : boundaryPieceBlock 66558 21888 127 170 347 = 5694005412734873804094028791588 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22014. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66558 - (21632 + i) + 1)) = 14848543185335851950230369999402 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22015 through 22015.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (22015 + i + 1) *
      refinedSplineSample (66558 - (22015 + i) + 1)) = 48067974749417723773754559693 := by
  have hc : boundaryPieceBlock 66558 22015 1 170 346 = 48067974749417723773754559693 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22015. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66558 - (21632 + i) + 1)) = 14896611160085269674004124559095 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22016 through 22142.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (22016 + i + 1) *
      refinedSplineSample (66558 - (22016 + i) + 1)) = 6532110939636481328049443945266 := by
  have hc : boundaryPieceBlock 66558 22016 127 171 346 = 6532110939636481328049443945266 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22142. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66558 - (21632 + i) + 1)) = 21428722099721751002053568504361 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22143 through 22143.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (22143 + i + 1) *
      refinedSplineSample (66558 - (22143 + i) + 1)) = 54866653232727931246972681092 := by
  have hc : boundaryPieceBlock 66558 22143 1 171 345 = 54866653232727931246972681092 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22143. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66558 - (21632 + i) + 1)) = 21483588752954478933300541185453 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22144 through 22270.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (22144 + i + 1) *
      refinedSplineSample (66558 - (22144 + i) + 1)) = 7420689905995574385699566722512 := by
  have hc : boundaryPieceBlock 66558 22144 127 172 345 = 7420689905995574385699566722512 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22270. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66558 - (21632 + i) + 1)) = 28904278658950053319000107907965 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22271 through 22271.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (22271 + i + 1) *
      refinedSplineSample (66558 - (22271 + i) + 1)) = 62060468614755129703856112289 := by
  have hc : boundaryPieceBlock 66558 22271 1 172 344 = 62060468614755129703856112289 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22271. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66558 - (21632 + i) + 1)) = 28966339127564808448703964020254 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22272 through 22398.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (22272 + i + 1) *
      refinedSplineSample (66558 - (22272 + i) + 1)) = 8359071927227695553701208988897 := by
  have hc : boundaryPieceBlock 66558 22272 127 173 344 = 8359071927227695553701208988897 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22398. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66558 - (21632 + i) + 1)) = 37325411054792504002405173009151 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22399 through 22399.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (22399 + i + 1) *
      refinedSplineSample (66558 - (22399 + i) + 1)) = 69643182991030385071877843288 := by
  have hc : boundaryPieceBlock 66558 22399 1 173 343 = 69643182991030385071877843288 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22399. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66558 - (21632 + i) + 1)) = 37395054237783534387477050852439 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22400 through 22526.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (22400 + i + 1) *
      refinedSplineSample (66558 - (22400 + i) + 1)) = 9346392370040972275678059047478 := by
  have hc : boundaryPieceBlock 66558 22400 127 174 343 = 9346392370040972275678059047478 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22526. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66558 - (21632 + i) + 1)) = 46741446607824506663155109899917 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22527 through 22527.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (22527 + i + 1) *
      refinedSplineSample (66558 - (22527 + i) + 1)) = 77607464440566698070632604732 := by
  have hc : boundaryPieceBlock 66558 22527 1 174 342 = 77607464440566698070632604732 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22527. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66558 - (21632 + i) + 1)) = 46819054072265073361225742504649 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22528 through 22654.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (22528 + i + 1) *
      refinedSplineSample (66558 - (22528 + i) + 1)) = 10381629451271908910930831786368 := by
  have hc : boundaryPieceBlock 66558 22528 127 175 342 = 10381629451271908910930831786368 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22654. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66558 - (21632 + i) + 1)) = 57200683523536982272156574291017 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22655 through 22655.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (22655 + i + 1) *
      refinedSplineSample (66558 - (22655 + i) + 1)) = 85944467302630398453790734165 := by
  have hc : boundaryPieceBlock 66558 22655 1 175 341 = 85944467302630398453790734165 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22655. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66558 - (21632 + i) + 1)) = 57286627990839612670610365025182 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 21632 through 22655.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_336 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66558 - (21632 + i) + 1)) = 57286627990839612670610365025182 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
