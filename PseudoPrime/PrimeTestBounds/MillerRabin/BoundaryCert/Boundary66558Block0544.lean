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
/-- Verify the signed convolution on indices 34944 through 35070.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66558 - (34944 + i) + 1)) = 91046693571475072572966227000256 := by
  have hc : boundaryPieceBlock 66558 34944 127 272 245 = 91046693571475072572966227000256 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35071 through 35071.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (35071 + i + 1) *
      refinedSplineSample (66558 - (35071 + i) + 1)) = 715161214517648902652305044200 := by
  have hc : boundaryPieceBlock 66558 35071 1 272 244 = 715161214517648902652305044200 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35071. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66558 - (34944 + i) + 1)) = 91761854785992721475618532044456 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35072 through 35198.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (35072 + i + 1) *
      refinedSplineSample (66558 - (35072 + i) + 1)) = 90593820341407876673319876576102 := by
  have hc : boundaryPieceBlock 66558 35072 127 273 244 = 90593820341407876673319876576102 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35198. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66558 - (34944 + i) + 1)) = 182355675127400598148938408620558 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35199 through 35199.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (35199 + i + 1) *
      refinedSplineSample (66558 - (35199 + i) + 1)) = 711471695131179967628336766892 := by
  have hc : boundaryPieceBlock 66558 35199 1 273 243 = 711471695131179967628336766892 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35199. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66558 - (34944 + i) + 1)) = 183067146822531778116566745387450 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35200 through 35326.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (35200 + i + 1) *
      refinedSplineSample (66558 - (35200 + i) + 1)) = 90109626280254594238884310914098 := by
  have hc : boundaryPieceBlock 66558 35200 127 274 243 = 90109626280254594238884310914098 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35326. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66558 - (34944 + i) + 1)) = 273176773102786372355451056301548 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35327 through 35327.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (35327 + i + 1) *
      refinedSplineSample (66558 - (35327 + i) + 1)) = 707536407170870817462082395872 := by
  have hc : boundaryPieceBlock 66558 35327 1 274 242 = 707536407170870817462082395872 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35327. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66558 - (34944 + i) + 1)) = 273884309509957243172913138697420 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35328 through 35454.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (35328 + i + 1) *
      refinedSplineSample (66558 - (35328 + i) + 1)) = 89594333586195669279905075384312 := by
  have hc : boundaryPieceBlock 66558 35328 127 275 242 = 89594333586195669279905075384312 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35454. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66558 - (34944 + i) + 1)) = 363478643096152912452818214081732 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35455 through 35455.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (35455 + i + 1) *
      refinedSplineSample (66558 - (35455 + i) + 1)) = 703357187448081553652815925200 := by
  have hc : boundaryPieceBlock 66558 35455 1 275 241 = 703357187448081553652815925200 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35455. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66558 - (34944 + i) + 1)) = 364182000283600994006471030006932 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35456 through 35582.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (35456 + i + 1) *
      refinedSplineSample (66558 - (35456 + i) + 1)) = 89048197697744986451769426477265 := by
  have hc : boundaryPieceBlock 66558 35456 127 276 241 = 89048197697744986451769426477265 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35582. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66558 - (34944 + i) + 1)) = 453230197981345980458240456484197 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35583 through 35583.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (35583 + i + 1) *
      refinedSplineSample (66558 - (35583 + i) + 1)) = 698936223822331469626245674970 := by
  have hc : boundaryPieceBlock 66558 35583 1 276 240 = 698936223822331469626245674970 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35583. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66558 - (34944 + i) + 1)) = 453929134205168311927866702159167 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35584 through 35710.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (35584 + i + 1) *
      refinedSplineSample (66558 - (35584 + i) + 1)) = 88471507727187224801821052235405 := by
  have hc : boundaryPieceBlock 66558 35584 127 277 240 = 88471507727187224801821052235405 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35710. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66558 - (34944 + i) + 1)) = 542400641932355536729687754394572 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35711 through 35711.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (35711 + i + 1) *
      refinedSplineSample (66558 - (35711 + i) + 1)) = 694275875054067403837207784177 := by
  have hc : boundaryPieceBlock 66558 35711 1 277 239 = 694275875054067403837207784177 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35711. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66558 - (34944 + i) + 1)) = 543094917807409604133524962178749 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35712 through 35838.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (35712 + i + 1) *
      refinedSplineSample (66558 - (35712 + i) + 1)) = 87864580134947844180299260293386 := by
  have hc : boundaryPieceBlock 66558 35712 127 278 239 = 87864580134947844180299260293386 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35838. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66558 - (34944 + i) + 1)) = 630959497942357448313824222472135 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35839 through 35839.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (35839 + i + 1) *
      refinedSplineSample (66558 - (35839 + i) + 1)) = 689378779165984113799151022057 := by
  have hc : boundaryPieceBlock 66558 35839 1 278 238 = 689378779165984113799151022057 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35839. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66558 - (34944 + i) + 1)) = 631648876721523432427623373494192 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35840 through 35966.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (35840 + i + 1) *
      refinedSplineSample (66558 - (35840 + i) + 1)) = 87227769491724267085129314360785 := by
  have hc : boundaryPieceBlock 66558 35840 127 279 238 = 87227769491724267085129314360785 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35966. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66558 - (34944 + i) + 1)) = 718876646213247699512752687854977 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 35967 through 35967.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (35967 + i + 1) *
      refinedSplineSample (66558 - (35967 + i) + 1)) = 684247893314485106947633844120 := by
  have hc : boundaryPieceBlock 66558 35967 1 279 237 = 684247893314485106947633844120 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 34944 through 35967. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66558 - (34944 + i) + 1)) = 719560894106562184619700321699097 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 34944 through 35967.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_544 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66558 - (34944 + i) + 1)) = 719560894106562184619700321699097 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
