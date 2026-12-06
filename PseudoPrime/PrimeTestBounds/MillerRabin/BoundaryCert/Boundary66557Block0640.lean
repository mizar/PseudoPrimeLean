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
/-- Verify the signed convolution on indices 41088 through 41213.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66557 - (41088 + i) + 1)) = 40579749411165941004173494948185 := by
  have hc : boundaryPieceBlock 66557 41088 126 320 197 = 40579749411165941004173494948185 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41214 through 41215.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (41214 + i + 1) *
      refinedSplineSample (66557 - (41214 + i) + 1)) = 632310701565974456089523217737 := by
  have hc : boundaryPieceBlock 66557 41214 2 320 196 = 632310701565974456089523217737 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41215. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66557 - (41088 + i) + 1)) = 41212060112731915460263018165922 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41216 through 41341.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (41216 + i + 1) *
      refinedSplineSample (66557 - (41216 + i) + 1)) = 39088982673876137102609974100087 := by
  have hc : boundaryPieceBlock 66557 41216 126 321 196 = 39088982673876137102609974100087 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41341. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66557 - (41088 + i) + 1)) = 80301042786608052562872992266009 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41342 through 41343.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (41342 + i + 1) *
      refinedSplineSample (66557 - (41342 + i) + 1)) = 608592431021417054103081800123 := by
  have hc : boundaryPieceBlock 66557 41342 2 321 195 = 608592431021417054103081800123 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41343. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66557 - (41088 + i) + 1)) = 80909635217629469616976074066132 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41344 through 41469.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (41344 + i + 1) *
      refinedSplineSample (66557 - (41344 + i) + 1)) = 37591891270827145313022304306150 := by
  have hc : boundaryPieceBlock 66557 41344 126 322 195 = 37591891270827145313022304306150 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41469. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66557 - (41088 + i) + 1)) = 118501526488456614929998378372282 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41470 through 41471.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (41470 + i + 1) *
      refinedSplineSample (66557 - (41470 + i) + 1)) = 584789449964268690230309037975 := by
  have hc : boundaryPieceBlock 66557 41470 2 322 194 = 584789449964268690230309037975 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41471. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66557 - (41088 + i) + 1)) = 119086315938420883620228687410257 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41472 through 41597.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (41472 + i + 1) *
      refinedSplineSample (66557 - (41472 + i) + 1)) = 36090506280591401968204999533158 := by
  have hc : boundaryPieceBlock 66557 41472 126 323 194 = 36090506280591401968204999533158 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41597. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66557 - (41088 + i) + 1)) = 155176822219012285588433686943415 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41598 through 41599.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (41598 + i + 1) *
      refinedSplineSample (66557 - (41598 + i) + 1)) = 560935382266662086531771520676 := by
  have hc : boundaryPieceBlock 66557 41598 2 323 193 = 560935382266662086531771520676 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41599. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66557 - (41088 + i) + 1)) = 155737757601278947674965458464091 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41600 through 41725.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (41600 + i + 1) *
      refinedSplineSample (66557 - (41600 + i) + 1)) = 34587046911366439391234584892052 := by
  have hc : boundaryPieceBlock 66557 41600 126 324 193 = 34587046911366439391234584892052 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41725. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66557 - (41088 + i) + 1)) = 190324804512645387066200043356143 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41726 through 41727.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (41726 + i + 1) *
      refinedSplineSample (66557 - (41726 + i) + 1)) = 537067071722370666935938252140 := by
  have hc : boundaryPieceBlock 66557 41726 2 324 192 = 537067071722370666935938252140 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41727. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66557 - (41088 + i) + 1)) = 190861871584367757733135981608283 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41728 through 41853.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (41728 + i + 1) *
      refinedSplineSample (66557 - (41728 + i) + 1)) = 33083930654240380954164694038835 := by
  have hc : boundaryPieceBlock 66557 41728 126 325 192 = 33083930654240380954164694038835 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41853. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66557 - (41088 + i) + 1)) = 223945802238608138687300675647118 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41854 through 41855.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (41854 + i + 1) *
      refinedSplineSample (66557 - (41854 + i) + 1)) = 513224315855673190351152834218 := by
  have hc : boundaryPieceBlock 66557 41854 2 325 191 = 513224315855673190351152834218 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41855. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66557 - (41088 + i) + 1)) = 224459026554463811877651828481336 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41856 through 41981.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (41856 + i + 1) *
      refinedSplineSample (66557 - (41856 + i) + 1)) = 31583731493836090191352933355838 := by
  have hc : boundaryPieceBlock 66557 41856 126 326 191 = 31583731493836090191352933355838 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41981. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66557 - (41088 + i) + 1)) = 256042758048299902069004761837174 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41982 through 41983.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (41982 + i + 1) *
      refinedSplineSample (66557 - (41982 + i) + 1)) = 489448928529903227141287225977 := by
  have hc : boundaryPieceBlock 66557 41982 2 326 190 = 489448928529903227141287225977 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41983. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66557 - (41088 + i) + 1)) = 256532206976829805296146049063151 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41984 through 42109.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (41984 + i + 1) *
      refinedSplineSample (66557 - (41984 + i) + 1)) = 30089138762367460168869186352303 := by
  have hc : boundaryPieceBlock 66557 41984 126 327 190 = 30089138762367460168869186352303 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 42109. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66557 - (41088 + i) + 1)) = 286621345739197265465015235415454 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42110 through 42111.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (42110 + i + 1) *
      refinedSplineSample (66557 - (42110 + i) + 1)) = 465784457953357401578667293159 := by
  have hc : boundaryPieceBlock 66557 42110 2 327 189 = 465784457953357401578667293159 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 42111. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66557 - (41088 + i) + 1)) = 287087130197150622866593902708613 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 41088 through 42111.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_640 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66557 - (41088 + i) + 1)) = 287087130197150622866593902708613 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
