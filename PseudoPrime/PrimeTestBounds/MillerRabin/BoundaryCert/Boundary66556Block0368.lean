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
/-- Verify the signed convolution on indices 23680 through 23804.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66556 - (23680 + i) + 1)) = 21226958417831087617988703753363 := by
  have hc : boundaryPieceBlock 66556 23680 125 184 333 = 21226958417831087617988703753363 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23805 through 23807.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (23805 + i + 1) *
      refinedSplineSample (66556 - (23805 + i) + 1)) = 526012175662122380764698759937 := by
  have hc : boundaryPieceBlock 66556 23805 3 184 332 = 526012175662122380764698759937 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 23807. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66556 - (23680 + i) + 1)) = 21752970593493209998753402513300 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23808 through 23932.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (23808 + i + 1) *
      refinedSplineSample (66556 - (23808 + i) + 1)) = 22615479735294568075781604139218 := by
  have hc : boundaryPieceBlock 66556 23808 125 185 332 = 22615479735294568075781604139218 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 23932. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66556 - (23680 + i) + 1)) = 44368450328787778074535006652518 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23933 through 23935.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (23933 + i + 1) *
      refinedSplineSample (66556 - (23933 + i) + 1)) = 559625415073478103861287182373 := by
  have hc : boundaryPieceBlock 66556 23933 3 185 331 = 559625415073478103861287182373 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 23935. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66556 - (23680 + i) + 1)) = 44928075743861256178396293834891 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23936 through 24060.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (23936 + i + 1) *
      refinedSplineSample (66556 - (23936 + i) + 1)) = 24027093070765207679653809238176 := by
  have hc : boundaryPieceBlock 66556 23936 125 186 331 = 24027093070765207679653809238176 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24060. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66556 - (23680 + i) + 1)) = 68955168814626463858050103073067 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24061 through 24063.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (24061 + i + 1) *
      refinedSplineSample (66556 - (24061 + i) + 1)) = 593757532737890005750467920876 := by
  have hc : boundaryPieceBlock 66556 24061 3 186 330 = 593757532737890005750467920876 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24063. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66556 - (23680 + i) + 1)) = 69548926347364353863800570993943 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24064 through 24188.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (24064 + i + 1) *
      refinedSplineSample (66556 - (24064 + i) + 1)) = 25458845279137908503334815828529 := by
  have hc : boundaryPieceBlock 66556 24064 125 187 330 = 25458845279137908503334815828529 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24188. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66556 - (23680 + i) + 1)) = 95007771626502262367135386822472 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24189 through 24191.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (24189 + i + 1) *
      refinedSplineSample (66556 - (24189 + i) + 1)) = 628337368181197028992548751255 := by
  have hc : boundaryPieceBlock 66556 24189 3 187 329 = 628337368181197028992548751255 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24191. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66556 - (23680 + i) + 1)) = 95636108994683459396127935573727 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24192 through 24316.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (24192 + i + 1) *
      refinedSplineSample (66556 - (24192 + i) + 1)) = 26907767896335999688721401608166 := by
  have hc : boundaryPieceBlock 66556 24192 125 188 329 = 26907767896335999688721401608166 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24316. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66556 - (23680 + i) + 1)) = 122543876891019459084849337181893 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24317 through 24319.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (24317 + i + 1) *
      refinedSplineSample (66556 - (24317 + i) + 1)) = 663293644001452988606189559322 := by
  have hc : boundaryPieceBlock 66556 24317 3 188 328 = 663293644001452988606189559322 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24319. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66556 - (23680 + i) + 1)) = 123207170535020912073455526741215 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24320 through 24444.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (24320 + i + 1) *
      refinedSplineSample (66556 - (24320 + i) + 1)) = 28370885736451262223267686381989 := by
  have hc : boundaryPieceBlock 66556 24320 125 189 328 = 28370885736451262223267686381989 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24444. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66556 - (23680 + i) + 1)) = 151578056271472174296723213123204 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24445 through 24447.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (24445 + i + 1) *
      refinedSplineSample (66556 - (24445 + i) + 1)) = 698554925308026548278502742693 := by
  have hc : boundaryPieceBlock 66556 24445 3 189 327 = 698554925308026548278502742693 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24447. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66556 - (23680 + i) + 1)) = 152276611196780200845001715865897 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24448 through 24572.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (24448 + i + 1) *
      refinedSplineSample (66556 - (24448 + i) + 1)) = 29845240528785467955523856475850 := by
  have hc : boundaryPieceBlock 66556 24448 125 190 327 = 29845240528785467955523856475850 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24572. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66556 - (23680 + i) + 1)) = 182121851725565668800525572341747 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24573 through 24575.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (24573 + i + 1) *
      refinedSplineSample (66556 - (24573 + i) + 1)) = 734050859785891112328072262832 := by
  have hc : boundaryPieceBlock 66556 24573 3 190 326 = 734050859785891112328072262832 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24575. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66556 - (23680 + i) + 1)) = 182855902585351559912853644604579 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24576 through 24700.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (24576 + i + 1) *
      refinedSplineSample (66556 - (24576 + i) + 1)) = 31327944979013349925187013392151 := by
  have hc : boundaryPieceBlock 66556 24576 125 191 326 = 31327944979013349925187013392151 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24700. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66556 - (23680 + i) + 1)) = 214183847564364909838040657996730 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24701 through 24703.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (24701 + i + 1) *
      refinedSplineSample (66556 - (24701 + i) + 1)) = 769713354188379984607384463740 := by
  have hc : boundaryPieceBlock 66556 24701 3 191 325 = 769713354188379984607384463740 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 23680 through 24703. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66556 - (23680 + i) + 1)) = 214953560918553289822648042460470 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 23680 through 24703.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_368 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66556 - (23680 + i) + 1)) = 214953560918553289822648042460470 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
