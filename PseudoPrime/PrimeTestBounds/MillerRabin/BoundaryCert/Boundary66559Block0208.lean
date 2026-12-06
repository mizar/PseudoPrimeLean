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

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26752 through 26879.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66559 - (26752 + i) + 1)) = 57047908068512102090041130053452 := by
  have hc : boundaryPieceBlock 66559 26752 128 208 309 = 57047908068512102090041130053452 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26880 through 27007.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (26880 + i + 1) *
      refinedSplineSample (66559 - (26880 + i) + 1)) = 58384319192205570944592985970584 := by
  have hc : boundaryPieceBlock 66559 26880 128 209 308 = 58384319192205570944592985970584 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27007. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66559 - (26752 + i) + 1)) = 115432227260717673034634116024036 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27008 through 27135.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (27008 + i + 1) *
      refinedSplineSample (66559 - (27008 + i) + 1)) = 59701668510079383184568779173571 := by
  have hc : boundaryPieceBlock 66559 27008 128 210 307 = 59701668510079383184568779173571 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27135. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66559 - (26752 + i) + 1)) = 175133895770797056219202895197607 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27136 through 27263.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (27136 + i + 1) *
      refinedSplineSample (66559 - (27136 + i) + 1)) = 60999748608827140853502174511937 := by
  have hc : boundaryPieceBlock 66559 27136 128 211 306 = 60999748608827140853502174511937 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27263. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66559 - (26752 + i) + 1)) = 236133644379624197072705069709544 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27264 through 27391.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (27264 + i + 1) *
      refinedSplineSample (66559 - (27264 + i) + 1)) = 62278423003816974941805644233719 := by
  have hc : boundaryPieceBlock 66559 27264 128 212 305 = 62278423003816974941805644233719 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27391. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66559 - (26752 + i) + 1)) = 298412067383441172014510713943263 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27392 through 27519.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (27392 + i + 1) *
      refinedSplineSample (66559 - (27392 + i) + 1)) = 63537553713474148193477914246442 := by
  have hc : boundaryPieceBlock 66559 27392 128 213 304 = 63537553713474148193477914246442 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27519. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66559 - (26752 + i) + 1)) = 361949621096915320207988628189705 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27520 through 27647.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (27520 + i + 1) *
      refinedSplineSample (66559 - (27520 + i) + 1)) = 64777000353379919423554417512413 := by
  have hc : boundaryPieceBlock 66559 27520 128 214 303 = 64777000353379919423554417512413 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27647. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66559 - (26752 + i) + 1)) = 426726621450295239631543045702118 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27648 through 27775.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (27648 + i + 1) *
      refinedSplineSample (66559 - (27648 + i) + 1)) = 65996622788066403408681939994466 := by
  have hc : boundaryPieceBlock 66559 27648 128 215 302 = 65996622788066403408681939994466 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27775. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66559 - (26752 + i) + 1)) = 492723244238361643040224985696584 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27776 through 27903.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66559 - (27776 + i) + 1)) = 67196262121717373475260337363056 := by
  have hc : boundaryPieceBlock 66559 27776 128 216 301 = 67196262121717373475260337363056 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27903. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66559 - (26752 + i) + 1)) = 559919506360079016515485323059640 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27904 through 28031.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (27904 + i + 1) *
      refinedSplineSample (66559 - (27904 + i) + 1)) = 68375753643597937918775707859345 := by
  have hc : boundaryPieceBlock 66559 27904 128 217 300 = 68375753643597937918775707859345 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 28031. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66559 - (26752 + i) + 1)) = 628295260003676954434261030918985 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28032 through 28159.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (28032 + i + 1) *
      refinedSplineSample (66559 - (28032 + i) + 1)) = 69534920282682739308255812493014 := by
  have hc : boundaryPieceBlock 66559 28032 128 218 299 = 69534920282682739308255812493014 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 28159. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66559 - (26752 + i) + 1)) = 697830180286359693742516843411999 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28160 through 28287.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (28160 + i + 1) *
      refinedSplineSample (66559 - (28160 + i) + 1)) = 70673568385718140603797925508885 := by
  have hc : boundaryPieceBlock 66559 28160 128 219 298 = 70673568385718140603797925508885 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 28287. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66559 - (26752 + i) + 1)) = 768503748672077834346314768920884 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28288 through 28415.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (28288 + i + 1) *
      refinedSplineSample (66559 - (28288 + i) + 1)) = 71791485827834399656269783564831 := by
  have hc : boundaryPieceBlock 66559 28288 128 220 297 = 71791485827834399656269783564831 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 28415. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66559 - (26752 + i) + 1)) = 840295234499912234002584552485715 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28416 through 28543.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (28416 + i + 1) *
      refinedSplineSample (66559 - (28416 + i) + 1)) = 72888431405555546111419719663328 := by
  have hc : boundaryPieceBlock 66559 28416 128 221 296 = 72888431405555546111419719663328 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 28543. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66559 - (26752 + i) + 1)) = 913183665905467780114004272149043 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28544 through 28671.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (28544 + i + 1) *
      refinedSplineSample (66559 - (28544 + i) + 1)) = 73964122799496108866931780000565 := by
  have hc : boundaryPieceBlock 66559 28544 128 222 295 = 73964122799496108866931780000565 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 28671. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66559 - (26752 + i) + 1)) = 987147788704963888980936052149608 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28672 through 28799.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (28672 + i + 1) *
      refinedSplineSample (66559 - (28672 + i) + 1)) = 75018233011870675061194861834923 := by
  have hc : boundaryPieceBlock 66559 28672 128 223 294 = 75018233011870675061194861834923 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 28799. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66559 - (26752 + i) + 1)) = 1062166021716834564042130913984531 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 26752 through 28799.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_208 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66559 - (26752 + i) + 1)) = 1062166021716834564042130913984531 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
