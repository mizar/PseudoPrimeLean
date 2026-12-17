/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSplit

/-! # Outward rounding of the two direct endpoint weights -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin.DirectSplit

/-- If y rounds the right weight down and x receives the residual a-y,
the total error costs the weight uncertainty plus twice the rightward
displacement. Only the latter changes sign between the two endpoints. -/
private theorem round_error {x y a w u E : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (ha : a ≤ w)
    (hx : x + y = a) (hy : y ≤ a * u) (he : w - a + 2 * (a * u - y) ≤ E) :
    |x - w * (1 - u)| + |y - w * u| ≤ E := by
  have h₀ := mul_le_mul_of_nonneg_right ha hu.1
  have h₁ := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hu.2)
  rw [abs_of_nonpos (sub_nonpos.mpr (hy.trans h₀)), ← le_sub_iff_add_le, abs_le]
  constructor <;> linarith only [hx, hy, he, h₁]

/-- Cross-multiplied checks for a record b at scale S. L and U enclose
the scaled mesh coordinate, A and B the scaled weight. The residual t is
the left displacement in scale units, and y is its rounded share of A. -/
def Checked (b : DirectSplit) (S L U A B t : ℕ) : Prop :=
  b.i < 38720 ∧
    S * b.i + t = L ∧
    U ≤ S * (b.i + 1) ∧
    b.x + b.y = A ∧
    S * b.y ≤ A * t ∧ A * t ≤ S * (b.y + 1) ∧ S * (B + 2) + 2 * A * (U - L) ≤ S * (b.err + A)

private theorem right_error {S L U A B t y i E w u : ℝ} (hs : 0 < S) (ha : 0 ≤ A)
    (hl : L ≤ S * (u + i)) (hu : S * (u + i) ≤ U) (hw : w ≤ B) (ht : S * i + t = L)
    (hy : S * y ≤ A * t) (hy' : A * t ≤ S * (y + 1))
    (he : S * (B + 2) + 2 * A * (U - L) ≤ S * (E + A)) :
    y ≤ A * u ∧ w - A + 2 * (A * u - y) ≤ E := by
  constructor
  · apply le_of_mul_le_mul_left _ hs
    linarith only [hy, mul_le_mul_of_nonneg_left hl ha, congrArg (A * ·) ht]
  · apply le_of_mul_le_mul_left _ hs
    linarith only [hy', he, mul_le_mul_of_nonneg_left hu ha, congrArg (A * ·) ht,
      mul_le_mul_of_nonneg_left hw hs.le]

/-- The integer checks plus valid coordinate and weight enclosures prove
the exact real split. The lower coordinate may lie strictly before the
true position, so the error includes transport between adjacent nodes. -/
theorem Checked.valid {b : DirectSplit} {S L U A B t p e : ℕ} (h : b.Checked S L U A B t)
    (hs : 0 < S) (hp : S * (3200 * (e * Real.log p)) ∈ Set.Icc (L : ℝ) (U : ℝ))
    (hw : S * directWeight p e ∈ Set.Icc (A : ℝ) (B : ℝ)) : b.Valid S p e := by
  obtain ⟨hi, ht, hu, hx, hy, hy', he⟩ := h
  have hS : (0 : ℝ) < S := Nat.cast_pos.mpr hs
  have hLU : L ≤ U := Nat.cast_le.mp (hp.1.trans hp.2)
  have ht' : (S : ℝ) * b.i + t = L := by exact_mod_cast ht
  have hu' : (U : ℝ) ≤ S * ((b.i : ℝ) + 1) := by exact_mod_cast hu
  let u := 3200 * (e * Real.log p) - b.i
  have hpos : u ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [u]
    exact
      ⟨sub_nonneg.mpr
          (le_of_mul_le_mul_left (by linarith only [ht', hp.1, Nat.cast_nonneg (α := ℝ) t]) hS),
        sub_le_iff_le_add'.mpr (le_of_mul_le_mul_left (hp.2.trans hu') hS)⟩
  have hpoint : S * (u + b.i) ∈ Set.Icc (L : ℝ) (U : ℝ) := by
    rw [show u + b.i = 3200 * (e * Real.log p) by
        dsimp only [u]; ring]
    exact hp
  have he' : (S : ℝ) * (B + 2 : ℝ) + 2 * A * ((U : ℝ) - L) ≤ S * (b.err + (A : ℝ)) := by
    rw [← Nat.cast_sub hLU]
    exact_mod_cast he
  have hh :=
    right_error (y := b.y) hS (Nat.cast_nonneg A) hpoint.1 hpoint.2 hw.2 ht' (by exact_mod_cast hy)
      (by exact_mod_cast hy') he'
  exact ⟨hi, hpos, round_error hpos hw.1 (by exact_mod_cast hx) hh.1 hh.2⟩

end PseudoPrime.PrimeTestBounds.MillerRabin.DirectSplit
