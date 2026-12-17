/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandApprox

/-! # Refine a certified chord to the direct split grid -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Integer numerator at subdivision t of coarse cell k.
The denominator is 32 times the common knot denominator. -/
def bandBlend (v : ℕ → ℤ) (k t : ℕ) : ℤ :=
  (32 - (t : ℤ)) * v k + t * v (k + 1)

/-- Interpolated integer numerator at the fine mesh index i. -/
def bandMesh (v : ℕ → ℤ) (i : ℕ) : ℤ :=
  bandBlend v (i / 32) (i % 32)

/-- At the last subdivision, the right endpoint agrees with
the first point of the next coarse cell. -/
theorem band_mesh_next (v : ℕ → ℤ) (i : ℕ) :
    bandMesh v (i + 1) = bandBlend v (i / 32) (i % 32 + 1) := by
  have h : i + 1 = 32 * (i / 32) + (i % 32 + 1) := by
    rw [← Nat.add_assoc, Nat.div_add_mod]
  rw [bandMesh, h, Nat.mul_add_div (by decide), Nat.mul_add_mod]
  rcases (Nat.succ_le_of_lt (Nat.mod_lt i (by decide : 0 < 32))).lt_or_eq with hl | he
  · rw [Nat.div_eq_of_lt hl, Nat.add_zero, Nat.mod_eq_of_lt hl]
  · change i % 32 + 1 = 32 at he
    rw [he, Nat.div_self (by decide), Nat.mod_self]
    simp only [bandBlend, Nat.cast_ofNat, Nat.cast_zero, sub_zero, zero_mul, add_zero,
      sub_self, zero_add]

private theorem blend_cast (v : ℕ → ℤ) (D k t : ℕ) :
    (bandBlend v k t : ℝ) / (32 * D) =
      bandLine (v k / (D : ℝ)) (v (k + 1) / (D : ℝ)) (t / 32) := by
  simp only [bandBlend, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat,
    Int.cast_natCast, bandLine]
  ring

/-- Real value of the integer test at fine index i. -/
noncomputable def bandFine (v : ℕ → ℤ) (D i : ℕ) : ℝ :=
  (bandMesh v i : ℝ) / (32 * D)

/-- Every intermediate knot is a convex combination of two coarse
knots and still has absolute value at most two. -/
theorem BandApprox.fine_abs {f : ℝ → ℝ} {v : ℕ → ℤ} {D : ℕ}
    (h : BandApprox f v D) (i : ℕ) : |bandFine v D i| ≤ 2 := by
  rw [bandFine, bandMesh, blend_cast]
  apply band_line_abs (h.bound _) (h.bound _)
  have ht : (↑(i % 32) : ℝ) ≤ 32 := by exact_mod_cast (Nat.mod_lt i (by decide : 0 < 32)).le
  exact ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num only), by linarith only [ht]⟩

/-- Interpolating two neighboring fine values recovers the original
coarse chord. Thus no additional approximation error is necessary. -/
theorem BandApprox.fine_error {f : ℝ → ℝ} {v : ℕ → ℤ} {D i : ℕ} {x : ℝ}
    (h : BandApprox f v D) (hi : i < 38720)
    (hu : 3200 * x - i ∈ Set.Icc (0 : ℝ) 1) :
    |f x - bandLine (bandFine v D i) (bandFine v D (i + 1)) (3200 * x - i)| ≤
      0.0000016 := by
  let u := ((↑(i % 32) : ℝ) + (3200 * x - i)) / 32
  have hk : i / 32 < 1210 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 32)).mpr hi
  have he : 32 * (↑(i / 32) : ℝ) + ↑(i % 32) = i := by exact_mod_cast Nat.div_add_mod i 32
  have ht : (↑(i % 32) : ℝ) + 1 ≤ 32 := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt i (by decide : 0 < 32))
  have hv : u ∈ Set.Icc (0 : ℝ) 1 := by
    unfold u
    constructor <;> linarith only [hu.1, hu.2, ht, Nat.cast_nonneg (α := ℝ) (i % 32)]
  have hh := h.error _ hk u hv
  rw [show ((↑(i / 32) : ℝ) + u) / 100 = x by unfold u; linarith only [he]] at hh
  rw [bandFine, bandFine, band_mesh_next, bandMesh, blend_cast, blend_cast, Nat.cast_succ]
  apply le_trans _ hh
  apply le_of_eq
  congr 2
  unfold bandLine u
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
