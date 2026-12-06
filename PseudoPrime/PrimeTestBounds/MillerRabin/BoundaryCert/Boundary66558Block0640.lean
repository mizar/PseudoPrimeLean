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
/-- Verify the signed convolution on indices 41088 through 41214.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66558 - (41088 + i) + 1)) = 40907038016371749231296617868645 := by
  have hc : boundaryPieceBlock 66558 41088 127 320 197 = 40907038016371749231296617868645 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41215 through 41215.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (41215 + i + 1) *
      refinedSplineSample (66558 - (41215 + i) + 1)) = 316196588693788888025327469280 := by
  have hc : boundaryPieceBlock 66558 41215 1 320 196 = 316196588693788888025327469280 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41215. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66558 - (41088 + i) + 1)) = 41223234605065538119321945337925 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41216 through 41342.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (41216 + i + 1) *
      refinedSplineSample (66558 - (41216 + i) + 1)) = 39404449041325551490874464865339 := by
  have hc : boundaryPieceBlock 66558 41216 127 321 196 = 39404449041325551490874464865339 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41342. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66558 - (41088 + i) + 1)) = 80627683646391089610196410203264 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41343 through 41343.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (41343 + i + 1) *
      refinedSplineSample (66558 - (41343 + i) + 1)) = 304337500032362941993079017734 := by
  have hc : boundaryPieceBlock 66558 41343 1 321 195 = 304337500032362941993079017734 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41343. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66558 - (41088 + i) + 1)) = 80932021146423452552189489220998 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41344 through 41470.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (41344 + i + 1) *
      refinedSplineSample (66558 - (41344 + i) + 1)) = 37895480887139385585820178473347 := by
  have hc : boundaryPieceBlock 66558 41344 127 322 195 = 37895480887139385585820178473347 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41470. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66558 - (41088 + i) + 1)) = 118827502033562838138009667694345 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41471 through 41471.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (41471 + i + 1) *
      refinedSplineSample (66558 - (41471 + i) + 1)) = 292436018734467027384782610240 := by
  have hc : boundaryPieceBlock 66558 41471 1 322 194 = 292436018734467027384782610240 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41471. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66558 - (41088 + i) + 1)) = 119119938052297305165394450304585 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41472 through 41598.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (41472 + i + 1) *
      refinedSplineSample (66558 - (41472 + i) + 1)) = 36382180090212432680618755913398 := by
  have hc : boundaryPieceBlock 66558 41472 127 323 194 = 36382180090212432680618755913398 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41598. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66558 - (41088 + i) + 1)) = 155502118142509737846013206217983 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41599 through 41599.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (41599 + i + 1) *
      refinedSplineSample (66558 - (41599 + i) + 1)) = 280508950809784879652755219485 := by
  have hc : boundaryPieceBlock 66558 41599 1 323 193 = 280508950809784879652755219485 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41599. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66558 - (41088 + i) + 1)) = 155782627093319522725665961437468 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41600 through 41726.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (41600 + i + 1) *
      refinedSplineSample (66558 - (41600 + i) + 1)) = 34866782702260947924513024257178 := by
  have hc : boundaryPieceBlock 66558 41600 127 324 193 = 34866782702260947924513024257178 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41726. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66558 - (41088 + i) + 1)) = 190649409795580470650178985694646 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41727 through 41727.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (41727 + i + 1) *
      refinedSplineSample (66558 - (41727 + i) + 1)) = 268574712052560446925467943952 := by
  have hc : boundaryPieceBlock 66558 41727 1 324 192 = 268574712052560446925467943952 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41727. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66558 - (41088 + i) + 1)) = 190917984507633031097104453638598 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41728 through 41854.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (41728 + i + 1) *
      refinedSplineSample (66558 - (41728 + i) + 1)) = 33351724651801630840190367663631 := by
  have hc : boundaryPieceBlock 66558 41728 127 325 192 = 33351724651801630840190367663631 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41854. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66558 - (41088 + i) + 1)) = 224269709159434661937294821302229 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41855 through 41855.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (41855 + i + 1) *
      refinedSplineSample (66558 - (41855 + i) + 1)) = 256653196611241561566863597490 := by
  have hc : boundaryPieceBlock 66558 41855 1 325 191 = 256653196611241561566863597490 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41855. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66558 - (41088 + i) + 1)) = 224526362356045903498861684899719 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41856 through 41982.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (41856 + i + 1) *
      refinedSplineSample (66558 - (41856 + i) + 1)) = 31839599822820031531986019468867 := by
  have hc : boundaryPieceBlock 66558 41856 127 326 191 = 31839599822820031531986019468867 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41982. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66558 - (41088 + i) + 1)) = 256365962178865935030847704368586 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41983 through 41983.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (41983 + i + 1) *
      refinedSplineSample (66558 - (41983 + i) + 1)) = 244765307772559678347568236450 := by
  have hc : boundaryPieceBlock 66558 41983 1 326 190 = 244765307772559678347568236450 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41983. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66558 - (41088 + i) + 1)) = 256610727486638494709195272605036 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41984 through 42110.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (41984 + i + 1) *
      refinedSplineSample (66558 - (41984 + i) + 1)) = 30333118432796223325066346360018 := by
  have hc : boundaryPieceBlock 66558 41984 127 327 190 = 30333118432796223325066346360018 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 42110. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66558 - (41088 + i) + 1)) = 286943845919434718034261618965054 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42111 through 42111.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (42111 + i + 1) *
      refinedSplineSample (66558 - (42111 + i) + 1)) = 232932815731224794751201546589 := by
  have hc : boundaryPieceBlock 66558 42111 1 327 189 = 232932815731224794751201546589 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 42111. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66558 - (41088 + i) + 1)) = 287176778735165942829012820511643 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 41088 through 42111.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_640 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66558 - (41088 + i) + 1)) = 287176778735165942829012820511643 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
