/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpMidpoint

/-! # Grouped checking of centered phase samples -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The cyclic starting position of a row is a multiple of 32.
Consequently its 32 digits never cross the end of the packed word. -/
private theorem row_index_lt (r : ℕ) {i : ℕ} (hi : i < 32) : (2048 + 32 * r) % 4096 + i < 4096 := by
  rw [show 2048 + 32 * r = 32 * (64 + r) by rw [mul_add], show 4096 = 32 * 128 by decide,
    Nat.mul_mod_mul_left]
  have h : (64 + r) % 128 ≤ 127 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  linarith only [hi, h]

/-- The quotient and remainder of a sample index give its row and its
digit inside that row after the cyclic shift by half a block. -/
private theorem row_index (j : Fin 4096) :
    (j - 2048).val = (2048 + 32 * (j.val / 32)) % 4096 + j.val % 32 := by
  rw [show (j - 2048).val = (2048 + j.val) % 4096 by
      rw [Fin.val_sub]; rfl]
  have h := row_index_lt (j.val / 32) (Nat.mod_lt j.val (by decide : 0 < 32))
  exact
    (show ((2048 + 32 * (j.val / 32)) % 4096 + j.val % 32) % 4096 = (2048 + j.val) % 4096 by
          rw [Nat.mod_add_mod, Nat.add_assoc, Nat.div_add_mod]).symm.trans
      (Nat.mod_eq_of_lt h)

/-- Normalizing the signed distance to the row center costs at most
1/128, uniformly over the 4096 natural sample positions. -/
private theorem row_distance (j : Fin 4096) :
    |(↑((j.val : ℤ) - 2048) : ℝ) / 2048 - (chirpCenter (j.val / 32) : ℝ) / 2048| ≤ 1 / 128 := by
  have h := chirp_center_dist (r := j.val / 32) (Nat.mod_lt j.val (by decide : 0 < 32))
  rw [Nat.div_add_mod] at h
  have hr : |(↑((j.val : ℤ) - 2048 - chirpCenter (j.val / 32)) : ℝ)| ≤ 16 := by
    exact_mod_cast h
  rw [Int.cast_sub] at hr
  rw [← sub_div, abs_div, abs_of_pos (by norm_num only : (0 : ℝ) < 2048)]
  linarith only [hr]

/-- A successful 32-point group gives either the exact Horner test or a
joint norm bound from the full row or the selected digit. Both alternatives
use the same cyclic product words, kernel and input accuracy conditions. -/
theorem phase_of_chirp_groups {m : ℕ} {f : Fin m → Fin 4096} {w z : Fin m → ℂ}
    {a b : ℕ → Fin 4096 → ℤ} {c d : Fin 4096 → ℤ} {G t : ℕ} (hs : ChirpInputs f w z a b c d)
    (hz : ∀ i, (z i).re = 0) (hG : 18000 ≤ G) (hU : G ≤ 21000)
    (ht : 16384 / (G : ℝ) + 0.100 ≤ t / 1000) (u v : ChirpWord)
    (hu : ∀ i : Fin 4096, u.read i.val = c i) (hv : ∀ i : Fin 4096, v.read i.val = d i)
    (hc : ∀ r < 128, chirpGroup (chirpLayers a b c d 11) u v G t r = true) (j : Fin 4096)
    (hj : |(j.val : ℤ) - 2048| ≤ 2048) :
    |(∑ i,
            w i * Complex.exp (2 * Real.pi * ((j - 2048).val : ℂ) * (f i).val / 4096 * Complex.I) *
              Complex.exp (z i * (↑((↑((j.val : ℤ) - 2048) : ℝ) / 2048) : ℂ))).re| ≤
      t / 1000 := by
  have hr : j.val / 32 < 128 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 32)).mpr j.isLt
  have hi := Nat.mod_lt j.val (by decide : 0 < 32)
  rcases chirp_group_cases (hc _ hr) hi with h | h
  · refine (midpoint_sample hs hz hG hr (j - 2048) (row_distance j) ?_).trans ht
    rw [row_index]
    refine chirp_local_bound ?_ h hi
    exact fun i h' ↦ chirp_point_capacity hs hU hr ⟨_, row_index_lt _ h'⟩
  · rw [Nat.div_add_mod] at h
    exact chirp_integer_sample hs (j - 2048) _ hj t (chirp_word_sound a b c d u v hu hv t j h)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
