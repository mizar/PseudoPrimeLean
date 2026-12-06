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
/-- Verify the signed convolution on indices 27776 through 27902.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66558 - (27776 + i) + 1)) = 66666387503835196290439661737489 := by
  have hc : boundaryPieceBlock 66558 27776 127 216 301 = 66666387503835196290439661737489 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27903 through 27903.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (27903 + i + 1) *
      refinedSplineSample (66558 - (27903 + i) + 1)) = 529565833060364849963434454910 := by
  have hc : boundaryPieceBlock 66558 27903 1 216 300 = 529565833060364849963434454910 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 27903. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66558 - (27776 + i) + 1)) = 67195953336895561140403096192399 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27904 through 28030.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (27904 + i + 1) *
      refinedSplineSample (66558 - (27904 + i) + 1)) = 67836668958020281268911073817974 := by
  have hc : boundaryPieceBlock 66558 27904 127 217 300 = 67836668958020281268911073817974 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28030. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66558 - (27776 + i) + 1)) = 135032622294915842409314170010373 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28031 through 28031.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (28031 + i + 1) *
      refinedSplineSample (66558 - (28031 + i) + 1)) = 538701489235319740984563298440 := by
  have hc : boundaryPieceBlock 66558 28031 1 217 299 = 538701489235319740984563298440 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28031. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66558 - (27776 + i) + 1)) = 135571323784151162150298733308813 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28032 through 28158.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (28032 + i + 1) *
      refinedSplineSample (66558 - (28032 + i) + 1)) = 68986782774468569886795763201898 := by
  have hc : boundaryPieceBlock 66558 28032 127 218 299 = 68986782774468569886795763201898 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28158. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66558 - (27776 + i) + 1)) = 204558106558619732037094496510711 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28159 through 28159.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (28159 + i + 1) *
      refinedSplineSample (66558 - (28159 + i) + 1)) = 547677607436878056572935081700 := by
  have hc : boundaryPieceBlock 66558 28159 1 218 298 = 547677607436878056572935081700 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28159. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66558 - (27776 + i) + 1)) = 205105784166056610093667431592411 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28160 through 28286.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (28160 + i + 1) *
      refinedSplineSample (66558 - (28160 + i) + 1)) = 70116536896705664093816606926587 := by
  have hc : boundaryPieceBlock 66558 28160 127 219 298 = 70116536896705664093816606926587 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28286. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66558 - (27776 + i) + 1)) = 275222321062762274187484038518998 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28287 through 28287.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (28287 + i + 1) *
      refinedSplineSample (66558 - (28287 + i) + 1)) = 556492613513403099596384929545 := by
  have hc : boundaryPieceBlock 66558 28287 1 219 297 = 556492613513403099596384929545 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28287. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66558 - (27776 + i) + 1)) = 275778813676275677287080423448543 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28288 through 28414.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (28288 + i + 1) *
      refinedSplineSample (66558 - (28288 + i) + 1)) = 71225720972680919631265077373858 := by
  have hc : boundaryPieceBlock 66558 28288 127 220 297 = 71225720972680919631265077373858 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28414. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66558 - (27776 + i) + 1)) = 347004534648956596918345500822401 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28415 through 28415.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (28415 + i + 1) *
      refinedSplineSample (66558 - (28415 + i) + 1)) = 565144755755429259246873741244 := by
  have hc : boundaryPieceBlock 66558 28415 1 220 296 = 565144755755429259246873741244 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28415. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66558 - (27776 + i) + 1)) = 347569679404712026177592374563645 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28416 through 28542.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (28416 + i + 1) *
      refinedSplineSample (66558 - (28416 + i) + 1)) = 72314095851292658202741634385769 := by
  have hc : boundaryPieceBlock 66558 28416 127 221 296 = 72314095851292658202741634385769 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28542. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66558 - (27776 + i) + 1)) = 419883775256004684380334008949414 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28543 through 28543.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (28543 + i + 1) *
      refinedSplineSample (66558 - (28543 + i) + 1)) = 573632004814892068444851962649 := by
  have hc : boundaryPieceBlock 66558 28543 1 221 295 = 573632004814892068444851962649 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28543. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66558 - (27776 + i) + 1)) = 420457407260819576448778860912063 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28544 through 28670.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (28544 + i + 1) *
      refinedSplineSample (66558 - (28544 + i) + 1)) = 73381381618185073049245226837389 := by
  have hc : boundaryPieceBlock 66558 28544 127 222 295 = 73381381618185073049245226837389 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28670. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66558 - (27776 + i) + 1)) = 493838788879004649498024087749452 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28671 through 28671.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (28671 + i + 1) *
      refinedSplineSample (66558 - (28671 + i) + 1)) = 581951977030784202976705827048 := by
  have hc : boundaryPieceBlock 66558 28671 1 222 294 = 581951977030784202976705827048 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28671. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66558 - (27776 + i) + 1)) = 494420740856035433701000793576500 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28672 through 28798.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (28672 + i + 1) *
      refinedSplineSample (66558 - (28672 + i) + 1)) = 74427254018996040419118433420649 := by
  have hc : boundaryPieceBlock 66558 28672 127 223 294 = 74427254018996040419118433420649 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28798. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66558 - (27776 + i) + 1)) = 568847994875031474120119226997149 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28799 through 28799.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (28799 + i + 1) *
      refinedSplineSample (66558 - (28799 + i) + 1)) = 590101953242187144198267293107 := by
  have hc : boundaryPieceBlock 66558 28799 1 223 293 = 590101953242187144198267293107 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28799. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66558 - (27776 + i) + 1)) = 569438096828273661264317494290256 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 27776 through 28799.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_432 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66558 - (27776 + i) + 1)) = 569438096828273661264317494290256 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
