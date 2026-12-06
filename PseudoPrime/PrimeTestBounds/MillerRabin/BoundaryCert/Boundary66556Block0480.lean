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
/-- Verify the signed convolution on indices 30848 through 30972.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66556 - (30848 + i) + 1)) = 87068540260343086890901917732521 := by
  have hc : boundaryPieceBlock 66556 30848 125 240 277 = 87068540260343086890901917732521 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30973 through 30975.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (30973 + i + 1) *
      refinedSplineSample (66556 - (30973 + i) + 1)) = 2096574588316198335411965809716 := by
  have hc : boundaryPieceBlock 66556 30973 3 240 276 = 2096574588316198335411965809716 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 30975. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66556 - (30848 + i) + 1)) = 89165114848659285226313883542237 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30976 through 31100.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (30976 + i + 1) *
      refinedSplineSample (66556 - (30976 + i) + 1)) = 87636150410085270209367342573954 := by
  have hc : boundaryPieceBlock 66556 30976 125 241 276 = 87636150410085270209367342573954 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31100. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66556 - (30848 + i) + 1)) = 176801265258744555435681226116191 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31101 through 31103.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (31101 + i + 1) *
      refinedSplineSample (66556 - (31101 + i) + 1)) = 2109837521222442987362130111242 := by
  have hc : boundaryPieceBlock 66556 31101 3 241 275 = 2109837521222442987362130111242 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31103. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66556 - (30848 + i) + 1)) = 178911102779966998423043356227433 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31104 through 31228.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (31104 + i + 1) *
      refinedSplineSample (66556 - (31104 + i) + 1)) = 88173688009634959263658181665200 := by
  have hc : boundaryPieceBlock 66556 31104 125 242 275 = 88173688009634959263658181665200 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31228. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66556 - (30848 + i) + 1)) = 267084790789601957686701537892633 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31229 through 31231.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (31229 + i + 1) *
      refinedSplineSample (66556 - (31229 + i) + 1)) = 2122375227486556946613177794981 := by
  have hc : boundaryPieceBlock 66556 31229 3 242 274 = 2122375227486556946613177794981 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31231. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66556 - (30848 + i) + 1)) = 269207166017088514633314715687614 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31232 through 31356.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (31232 + i + 1) *
      refinedSplineSample (66556 - (31232 + i) + 1)) = 88680868154291460167974750818151 := by
  have hc : boundaryPieceBlock 66556 31232 125 243 274 = 88680868154291460167974750818151 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31356. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66556 - (30848 + i) + 1)) = 357888034171379974801289466505765 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31357 through 31359.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (31357 + i + 1) *
      refinedSplineSample (66556 - (31357 + i) + 1)) = 2134181138528121186245743489640 := by
  have hc : boundaryPieceBlock 66556 31357 3 243 273 = 2134181138528121186245743489640 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31359. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66556 - (30848 + i) + 1)) = 360022215309908095987535209995405 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31360 through 31484.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (31360 + i + 1) *
      refinedSplineSample (66556 - (31360 + i) + 1)) = 89157439281863449074519639588683 := by
  have hc : boundaryPieceBlock 66556 31360 125 244 273 = 89157439281863449074519639588683 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31484. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66556 - (30848 + i) + 1)) = 449179654591771545062054849584088 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31485 through 31487.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (31485 + i + 1) *
      refinedSplineSample (66556 - (31485 + i) + 1)) = 2145249739760136851255609266972 := by
  have hc : boundaryPieceBlock 66556 31485 3 244 272 = 2145249739760136851255609266972 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31487. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66556 - (30848 + i) + 1)) = 451324904331531681913310458851060 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31488 through 31612.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (31488 + i + 1) *
      refinedSplineSample (66556 - (31488 + i) + 1)) = 89603182594016665187246174186701 := by
  have hc : boundaryPieceBlock 66556 31488 125 245 272 = 89603182594016665187246174186701 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31612. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66556 - (30848 + i) + 1)) = 540928086925548347100556633037761 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31613 through 31615.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (31613 + i + 1) *
      refinedSplineSample (66556 - (31613 + i) + 1)) = 2155575962687348223913911014480 := by
  have hc : boundaryPieceBlock 66556 31613 3 245 271 = 2155575962687348223913911014480 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31615. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66556 - (30848 + i) + 1)) = 543083662888235695324470544052241 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31616 through 31740.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (31616 + i + 1) *
      refinedSplineSample (66556 - (31616 + i) + 1)) = 90017888373694158611328857102657 := by
  have hc : boundaryPieceBlock 66556 31616 125 246 271 = 90017888373694158611328857102657 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31740. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66556 - (30848 + i) + 1)) = 633101551261929853935799401154898 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31741 through 31743.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (31741 + i + 1) *
      refinedSplineSample (66556 - (31741 + i) + 1)) = 2165154845027401591174006551070 := by
  have hc : boundaryPieceBlock 66556 31741 3 246 270 = 2165154845027401591174006551070 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31743. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66556 - (30848 + i) + 1)) = 635266706106957255526973407705968 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31744 through 31868.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (31744 + i + 1) *
      refinedSplineSample (66556 - (31744 + i) + 1)) = 90401366990369845166728141064108 := by
  have hc : boundaryPieceBlock 66556 31744 125 247 270 = 90401366990369845166728141064108 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31868. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66556 - (30848 + i) + 1)) = 725668073097327100693701548770076 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31869 through 31871.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (31869 + i + 1) *
      refinedSplineSample (66556 - (31869 + i) + 1)) = 2173982306716616949391422621056 := by
  have hc : boundaryPieceBlock 66556 31869 3 247 269 = 2173982306716616949391422621056 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31871. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66556 - (30848 + i) + 1)) = 727842055404043717643092971391132 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 30848 through 31871.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_480 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66556 - (30848 + i) + 1)) = 727842055404043717643092971391132 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
