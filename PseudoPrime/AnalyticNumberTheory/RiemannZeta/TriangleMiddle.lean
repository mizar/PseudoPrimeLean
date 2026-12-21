/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleOrigin
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleGrid

/-! # Certified integration of the triangular modulus between one and twenty -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

set_option maxRecDepth 4096 in
-- The kernel unfolds one recursive sum and its rational Taylor evaluations per cell.
set_option maxHeartbeats 8000000 in
-- Check both integer totals in a single reduction of the block.
/-- Both moments on [1,2] use 288 cells of width 1/288.
The arithmetic check bounds both sums and includes their quadrature errors. -/
private theorem block1 : TriangleBlock 1 2 (652640 / 1000000) (223170 / 1000000) := by
  have h :=
    triangle_block_sound
      (show blockCheck 1 (1 / 288) 1 288 (652640 / 1000000) (223170 / 1000000) = true from by
        decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_one, Nat.cast_ofNat] at h ⊢
  exact h

set_option maxRecDepth 4096 in
-- The kernel unfolds one recursive sum and its rational Taylor evaluations per cell.
set_option maxHeartbeats 8000000 in
-- Check both integer totals in a single reduction of the block.
/-- Both moments on [2,4] use 288 cells of width 2/288.
The arithmetic check bounds both sums and includes their quadrature errors. -/
private theorem block2 : TriangleBlock 2 4 (544166 / 1000000) (555371 / 1000000) := by
  have h :=
    triangle_block_sound
      (show blockCheck 2 (2 / 288) 2 288 (544166 / 1000000) (555371 / 1000000) = true from by
        decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_one, Nat.cast_ofNat] at h ⊢
  exact h

set_option maxRecDepth 4096 in
-- The kernel unfolds one recursive sum and its rational Taylor evaluations per cell.
set_option maxHeartbeats 8000000 in
-- Check both integer totals in a single reduction of the block.
/-- Both moments on [4,8] use 288 cells of width 4/288.
The arithmetic check bounds both sums and includes their quadrature errors. -/
private theorem block4 : TriangleBlock 4 8 (277817 / 1000000) (463739 / 1000000) := by
  have h :=
    triangle_block_sound
      (show blockCheck 4 (4 / 288) 3 288 (277817 / 1000000) (463739 / 1000000) = true from by
        decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_one, Nat.cast_ofNat] at h ⊢
  exact h

set_option maxRecDepth 4096 in
-- The kernel unfolds one recursive sum and its rational Taylor evaluations per cell.
set_option maxHeartbeats 8000000 in
-- Check both integer totals in a single reduction of the block.
/-- Both moments on [8,16] use 288 cells of width 8/288.
The arithmetic check bounds both sums and includes their quadrature errors. -/
private theorem block8 : TriangleBlock 8 16 (125176 / 1000000) (298902 / 1000000) := by
  have h :=
    triangle_block_sound
      (show blockCheck 8 (8 / 288) 4 288 (125176 / 1000000) (298902 / 1000000) = true from by
        decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_one, Nat.cast_ofNat] at h ⊢
  exact h

set_option maxRecDepth 4096 in
-- The kernel unfolds one recursive sum and its rational Taylor evaluations per cell.
set_option maxHeartbeats 8000000 in
-- Check both integer totals in a single reduction of the block.
/-- Both moments on [16,20] use 72 cells of width 16/288.
The arithmetic check bounds both sums and includes their quadrature errors. -/
private theorem block16 : TriangleBlock 16 20 (25655 / 1000000) (73844 / 1000000) := by
  have h :=
    triangle_block_sound
      (show blockCheck 16 (16 / 288) 5 72 (25655 / 1000000) (73844 / 1000000) = true from by
        decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_one, Nat.cast_ofNat] at h ⊢
  exact h

/-- The five adjoining blocks certify both middle integrals with the
budgets used by the tail and origin comparison. The widths of
the first and last blocks differ by a factor of sixteen. -/
theorem triangle_middle : TriangleMiddle := by
  have h₂ :=
    triangle_block_add (by norm_num only) (by norm_num only) (by norm_num only) block1 block2
  have h₄ := triangle_block_add (by norm_num only) (by norm_num only) (by norm_num only) h₂ block4
  have h₈ := triangle_block_add (by norm_num only) (by norm_num only) (by norm_num only) h₄ block8
  have h := triangle_block_add (by norm_num only) (by norm_num only) (by norm_num only) h₈ block16
  unfold TriangleBlock at h
  rw [intervalIntegral.integral_of_le (by norm_num only : (1 : ℝ) ≤ 20),
    intervalIntegral.integral_of_le (by norm_num only : (1 : ℝ) ≤ 20)] at h
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
