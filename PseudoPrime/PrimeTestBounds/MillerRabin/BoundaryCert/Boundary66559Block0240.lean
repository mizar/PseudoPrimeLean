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
/-- Verify the signed convolution on indices 30848 through 30975.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66559 - (30848 + i) + 1)) = 89173107442737604525001854826820 := by
  have hc : boundaryPieceBlock 66559 30848 128 240 277 = 89173107442737604525001854826820 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30976 through 31103.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (30976 + i + 1) *
      refinedSplineSample (66559 - (30976 + i) + 1)) = 89754337297951429320509433223526 := by
  have hc : boundaryPieceBlock 66559 30976 128 241 276 = 89754337297951429320509433223526 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31103. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66559 - (30848 + i) + 1)) = 178927444740689033845511288050346 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31104 through 31231.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (31104 + i + 1) *
      refinedSplineSample (66559 - (31104 + i) + 1)) = 90304772301424788787870553542494 := by
  have hc : boundaryPieceBlock 66559 31104 128 242 275 = 90304772301424788787870553542494 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31231. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66559 - (30848 + i) + 1)) = 269232217042113822633381841592840 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31232 through 31359.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (31232 + i + 1) *
      refinedSplineSample (66559 - (31232 + i) + 1)) = 90824121240971765779465042751580 := by
  have hc : boundaryPieceBlock 66559 31232 128 243 274 = 90824121240971765779465042751580 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31359. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66559 - (30848 + i) + 1)) = 360056338283085588412846884344420 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31360 through 31487.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (31360 + i + 1) *
      refinedSplineSample (66559 - (31360 + i) + 1)) = 91312126741796258438016431239089 := by
  have hc : boundaryPieceBlock 66559 31360 128 244 273 = 91312126741796258438016431239089 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31487. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66559 - (30848 + i) + 1)) = 451368465024881846850863315583509 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31488 through 31615.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (31488 + i + 1) *
      refinedSplineSample (66559 - (31488 + i) + 1)) = 91768564906252160120258782635199 := by
  have hc : boundaryPieceBlock 66559 31488 128 245 272 = 91768564906252160120258782635199 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31615. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66559 - (30848 + i) + 1)) = 543137029931134006971122098218708 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31616 through 31743.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (31616 + i + 1) *
      refinedSplineSample (66559 - (31616 + i) + 1)) = 92193220959756764817883617048218 := by
  have hc : boundaryPieceBlock 66559 31616 128 246 271 = 92193220959756764817883617048218 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31743. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66559 - (30848 + i) + 1)) = 635330250890890771789005715266926 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31744 through 31871.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (31744 + i + 1) *
      refinedSplineSample (66559 - (31744 + i) + 1)) = 92585900933609473218568653104741 := by
  have hc : boundaryPieceBlock 66559 31744 128 247 270 = 92585900933609473218568653104741 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31871. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66559 - (30848 + i) + 1)) = 727916151824500245007574368371667 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31872 through 31999.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66559 - (31872 + i) + 1)) = 92946449195810240470511707032691 := by
  have hc : boundaryPieceBlock 66559 31872 128 248 269 = 92946449195810240470511707032691 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31999. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66559 - (30848 + i) + 1)) = 820862601020310485478086075404358 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32000 through 32127.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (32000 + i + 1) *
      refinedSplineSample (66559 - (32000 + i) + 1)) = 93274724019137565294211901994491 := by
  have hc : boundaryPieceBlock 66559 32000 128 249 268 = 93274724019137565294211901994491 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 32127. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66559 - (30848 + i) + 1)) = 914137325039448050772297977398849 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32128 through 32255.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (32128 + i + 1) *
      refinedSplineSample (66559 - (32128 + i) + 1)) = 93570596354222043925518267472970 := by
  have hc : boundaryPieceBlock 66559 32128 128 250 267 = 93570596354222043925518267472970 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 32255. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66559 - (30848 + i) + 1)) = 1007707921393670094697816244871819 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32256 through 32383.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (32256 + i + 1) *
      refinedSplineSample (66559 - (32256 + i) + 1)) = 93833972650793418559065144384699 := by
  have hc : boundaryPieceBlock 66559 32256 128 251 266 = 93833972650793418559065144384699 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 32383. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66559 - (30848 + i) + 1)) = 1101541894044463513256881389256518 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32384 through 32511.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (32384 + i + 1) *
      refinedSplineSample (66559 - (32384 + i) + 1)) = 94064725597456070862406982139937 := by
  have hc : boundaryPieceBlock 66559 32384 128 252 265 = 94064725597456070862406982139937 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 32511. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66559 - (30848 + i) + 1)) = 1195606619641919584119288371396455 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32512 through 32639.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (32512 + i + 1) *
      refinedSplineSample (66559 - (32512 + i) + 1)) = 94262706601724421072432657747424 := by
  have hc : boundaryPieceBlock 66559 32512 128 253 264 = 94262706601724421072432657747424 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 32639. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66559 - (30848 + i) + 1)) = 1289869326243644005191721029143879 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32640 through 32767.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (32640 + i + 1) *
      refinedSplineSample (66559 - (32640 + i) + 1)) = 94427843302877635241125946683453 := by
  have hc : boundaryPieceBlock 66559 32640 128 254 263 = 94427843302877635241125946683453 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 32767. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66559 - (30848 + i) + 1)) = 1384297169546521640432846975827332 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 32768 through 32895.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (32768 + i + 1) *
      refinedSplineSample (66559 - (32768 + i) + 1)) = 94560096174930724360003023242860 := by
  have hc : boundaryPieceBlock 66559 32768 128 255 262 = 94560096174930724360003023242860 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 32895. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66559 - (30848 + i) + 1)) = 1478857265721452364792849999070192 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 30848 through 32895.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_240 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66559 - (30848 + i) + 1)) = 1478857265721452364792849999070192 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
