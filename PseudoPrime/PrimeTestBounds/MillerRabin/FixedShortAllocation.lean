/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortRounding
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortRounding

/-! # Scaled square roots and rounded direct weights -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin.DirectSplit

/-- For scale S and integer log enclosure [l,u], divide by the two
adjacent integers bracketing S times the square root of n. Round the
result outwards to enclose the scaled weight of this prime power. -/
def weightBounds (S n l u : ℕ) : ℕ × ℕ :=
  let d := Nat.sqrt (S ^ 2 * n)
  (2 * l * S / (d + 1), (2 * u * S) ⌈/⌉ d)

private theorem scaled_root (S n : ℕ) :
    let d := Nat.sqrt (S ^ 2 * n)
    (d : ℝ) ≤ S * Real.sqrt n ∧ S * Real.sqrt n ≤ (d : ℝ) + 1 := by
  intro d
  have he : S * Real.sqrt n = Real.sqrt (↑(S ^ 2 * n) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [he, Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), Real.sqrt_le_iff]
  refine ⟨?_, add_nonneg (Nat.cast_nonneg _) zero_le_one, ?_⟩
  · rw [sq]
    exact_mod_cast Nat.sqrt_le (S ^ 2 * n)
  · rw [sq ((d : ℝ) + 1)]
    exact_mod_cast (Nat.lt_succ_sqrt (S ^ 2 * n)).le

/-- An enclosure of the prime logarithm controls the full Mangoldt
weight, including the factor two, for every positive power. -/
theorem weight_bounds {S p e l u : ℕ} (hs : 0 < S) (hp : 0 < p)
    (hl : S * Real.log p ∈ Set.Icc (l : ℝ) (u : ℝ)) :
    let w := weightBounds S (p ^ e) l u
    S * directWeight p e ∈ Set.Icc (w.1 : ℝ) (w.2 : ℝ) := by
  intro w
  let d := Nat.sqrt (S ^ 2 * p ^ e)
  have hd : 0 < d := Nat.sqrt_pos.mpr (Nat.mul_pos (pow_pos hs _) (pow_pos hp _))
  have hS : (0 : ℝ) < S := Nat.cast_pos.mpr hs
  have hq := Real.sqrt_pos.mpr (Nat.cast_pos (α := ℝ) |>.mpr (pow_pos hp e))
  have h₁ : (w.1 : ℝ) * (d + 1 : ℝ) ≤ 2 * l * (S : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (2 * l * S) (d + 1)
  have h₂ : 2 * (u : ℝ) * S ≤ (w.2 : ℝ) * d := by exact_mod_cast gamma_ceil_mul (2 * u * S) hd
  have hb := scaled_root S (p ^ e)
  change (d : ℝ) ≤ _ ∧ _ ≤ (d : ℝ) + 1 at hb
  have he : (S * directWeight p e) * (S * Real.sqrt (↑(p ^ e) : ℝ)) = 2 * (S * Real.log p) * S := by
    rw [directWeight,
      show ∀ (x y z : ℝ), x * (2 * (y / z)) * (x * z) = 2 * (x * (y / z * z)) * x from fun x y z ↦
        by ring,
      div_mul_cancel₀ _ hq.ne']
  constructor
  · apply le_of_mul_le_mul_right _ (mul_pos hS hq)
    rw [he]
    exact
      (mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg w.1)).trans
        (h₁.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl.1 (by norm_num only)) hS.le))
  · apply le_of_mul_le_mul_right _ (mul_pos hS hq)
    rw [he]
    exact
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl.2 (by norm_num only)) hS.le).trans
        (h₂.trans (mul_le_mul_of_nonneg_left hb.1 (Nat.cast_nonneg w.2)))

/-- Split a scaled weight in [A,B] at the lower mesh coordinate L/S.
The final ceiling pays for movement to U/S. The two extra units cover
rounding the right endpoint down and assigning the residual to the left. -/
def allocate (S L U A B : ℕ) : DirectSplit :=
  let y := A * (L % S) / S
  ⟨L / S, A - y, y, B - A + 2 + (2 * A * (U - L)) ⌈/⌉ S⟩

/-- The explicit allocation meets all integer checks as soon as both
coordinate endpoints lie in the same cell below 12.1. -/
theorem allocate_checked {S L U A B : ℕ} (hs : 0 < S) (hab : A ≤ B) (hi : L / S < 38720)
    (hu : U ≤ S * (L / S + 1)) : Checked (allocate S L U A B) S L U A B (L % S) := by
  let y := A * (L % S) / S
  have hy : y ≤ A :=
    Nat.div_le_of_le_mul ((Nat.mul_le_mul_left A (Nat.mod_lt L hs).le).trans_eq (Nat.mul_comm A S))
  refine
    ⟨hi, Nat.div_add_mod L S, hu, Nat.sub_add_cancel hy, Nat.mul_div_le _ _,
      (Nat.lt_mul_div_succ _ hs).le, ?_⟩
  let t := 2 * A * (U - L)
  have he : (allocate S L U A B).err + A = B + 2 + t ⌈/⌉ S := by
    dsimp only [allocate, t]
    linear_combination Nat.sub_add_cancel hab
  rw [he, Nat.mul_add S (B + 2), Nat.mul_comm S (t ⌈/⌉ S)]
  exact Nat.add_le_add_left (gamma_ceil_mul t hs) _

/-- Compute both signed-prefix endpoint weights from the scaled interval
for log p and the exponent e, keeping the shared scale in every operation. -/
def ofLog (S p e l u : ℕ) : DirectSplit :=
  let w := weightBounds S (p ^ e) l u
  allocate S (3200 * e * l) (3200 * e * u) w.1 w.2

/-- Only logarithm and cell-location checks remain for a concrete record.
The root, the two divisions and the outward error follow from the formulas. -/
theorem of_log_valid {S p e l u : ℕ} (hs : 0 < S) (hp : 0 < p)
    (hl : S * Real.log p ∈ Set.Icc (l : ℝ) (u : ℝ)) (hi : 3200 * e * l / S < 38720)
    (hu : 3200 * e * u ≤ S * (3200 * e * l / S + 1)) : (ofLog S p e l u).Valid S p e := by
  have hw := weight_bounds (e := e) hs hp hl
  have hab := Nat.cast_le (α := ℝ) |>.mp (hw.1.trans hw.2)
  apply (allocate_checked hs hab hi hu).valid hs _ hw
  simp only [Nat.cast_mul, Nat.cast_ofNat, Set.mem_Icc]
  have hn : (0 : ℝ) ≤ 3200 * e := mul_nonneg (by norm_num only) (Nat.cast_nonneg e)
  constructor <;>
    linarith only [mul_le_mul_of_nonneg_left hl.1 hn, mul_le_mul_of_nonneg_left hl.2 hn]

end PseudoPrime.PrimeTestBounds.MillerRabin.DirectSplit
