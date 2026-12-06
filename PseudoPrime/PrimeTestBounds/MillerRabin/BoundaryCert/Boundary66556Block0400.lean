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
/-- Verify the signed convolution on indices 25728 through 25852.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66556 - (25728 + i) + 1)) = 44634230216183757293764537663623 := by
  have hc : boundaryPieceBlock 66556 25728 125 200 317 = 44634230216183757293764537663623 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25853 through 25855.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (25853 + i + 1) *
      refinedSplineSample (66556 - (25853 + i) + 1)) = 1088518937589368785497712868267 := by
  have hc : boundaryPieceBlock 66556 25853 3 200 316 = 1088518937589368785497712868267 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 25855. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66556 - (25728 + i) + 1)) = 45722749153773126079262250531890 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25856 through 25980.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (25856 + i + 1) *
      refinedSplineSample (66556 - (25856 + i) + 1)) = 46071287528000285340726482600743 := by
  have hc : boundaryPieceBlock 66556 25856 125 201 316 = 46071287528000285340726482600743 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 25980. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66556 - (25728 + i) + 1)) = 91794036681773411419988733132633 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25981 through 25983.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (25981 + i + 1) *
      refinedSplineSample (66556 - (25981 + i) + 1)) = 1122846314714235064572902809051 := by
  have hc : boundaryPieceBlock 66556 25981 3 201 315 = 1122846314714235064572902809051 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 25983. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66556 - (25728 + i) + 1)) = 92916882996487646484561635941684 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25984 through 26108.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (25984 + i + 1) *
      refinedSplineSample (66556 - (25984 + i) + 1)) = 47494522360165733333655756364103 := by
  have hc : boundaryPieceBlock 66556 25984 125 202 315 = 47494522360165733333655756364103 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26108. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66556 - (25728 + i) + 1)) = 140411405356653379818217392305787 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26109 through 26111.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (26109 + i + 1) *
      refinedSplineSample (66556 - (26109 + i) + 1)) = 1156830261232749330687834361654 := by
  have hc : boundaryPieceBlock 66556 26109 3 202 314 = 1156830261232749330687834361654 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26111. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66556 - (25728 + i) + 1)) = 141568235617886129148905226667441 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26112 through 26236.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (26112 + i + 1) *
      refinedSplineSample (66556 - (26112 + i) + 1)) = 48902976612422062688524153175662 := by
  have hc : boundaryPieceBlock 66556 26112 125 203 314 = 48902976612422062688524153175662 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26236. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66556 - (25728 + i) + 1)) = 190471212230308191837429379843103 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26237 through 26239.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (26237 + i + 1) *
      refinedSplineSample (66556 - (26237 + i) + 1)) = 1190448409191254042263678197319 := by
  have hc : boundaryPieceBlock 66556 26237 3 203 313 = 1190448409191254042263678197319 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26239. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66556 - (25728 + i) + 1)) = 191661660639499445879693058040422 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26240 through 26364.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (26240 + i + 1) *
      refinedSplineSample (66556 - (26240 + i) + 1)) = 50295739666617485484424888334390 := by
  have hc : boundaryPieceBlock 66556 26240 125 204 313 = 50295739666617485484424888334390 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26364. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66556 - (25728 + i) + 1)) = 241957400306116931364117946374812 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26365 through 26367.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (26365 + i + 1) *
      refinedSplineSample (66556 - (26365 + i) + 1)) = 1223679622029197396135260128603 := by
  have hc : boundaryPieceBlock 66556 26365 3 204 312 = 1223679622029197396135260128603 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26367. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66556 - (25728 + i) + 1)) = 243181079928146128760253206503415 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26368 through 26492.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (26368 + i + 1) *
      refinedSplineSample (66556 - (26368 + i) + 1)) = 51672013038037204550817245055401 := by
  have hc : boundaryPieceBlock 66556 26368 125 205 312 = 51672013038037204550817245055401 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26492. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66556 - (25728 + i) + 1)) = 294853092966183333311070451558816 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26493 through 26495.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (26493 + i + 1) *
      refinedSplineSample (66556 - (26493 + i) + 1)) = 1256506842891860847266850130150 := by
  have hc : boundaryPieceBlock 66556 26493 3 205 311 = 1256506842891860847266850130150 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26495. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66556 - (25728 + i) + 1)) = 296109599809075194158337301688966 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26496 through 26620.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (26496 + i + 1) *
      refinedSplineSample (66556 - (26496 + i) + 1)) = 53031138533744683551938004297584 := by
  have hc : boundaryPieceBlock 66556 26496 125 206 311 = 53031138533744683551938004297584 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26620. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66556 - (25728 + i) + 1)) = 349140738342819877710275305986550 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26621 through 26623.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (26621 + i + 1) *
      refinedSplineSample (66556 - (26621 + i) + 1)) = 1288915554662765949431211974700 := by
  have hc : boundaryPieceBlock 66556 26621 3 206 310 = 1288915554662765949431211974700 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26623. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66556 - (25728 + i) + 1)) = 350429653897482643659706517961250 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26624 through 26748.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (26624 + i + 1) *
      refinedSplineSample (66556 - (26624 + i) + 1)) = 54372606016680881773675018151148 := by
  have hc : boundaryPieceBlock 66556 26624 125 207 310 = 54372606016680881773675018151148 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26748. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66556 - (25728 + i) + 1)) = 404802259914163525433381536112398 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26749 through 26751.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (26749 + i + 1) *
      refinedSplineSample (66556 - (26749 + i) + 1)) = 1320895828522885831229258512890 := by
  have hc : boundaryPieceBlock 66556 26749 3 207 309 = 1320895828522885831229258512890 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26751. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66556 - (25728 + i) + 1)) = 406123155742686411264610794625288 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 25728 through 26751.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_400 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66556 - (25728 + i) + 1)) = 406123155742686411264610794625288 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
