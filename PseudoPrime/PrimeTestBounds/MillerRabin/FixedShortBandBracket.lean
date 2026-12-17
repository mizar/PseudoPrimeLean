/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandPolynomial

/-! # Rational bracketing of a low spectral root -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The low row has stride one, with paired equal heights of
magnitude at most one billion. Only the 800 right heights enter
the power sums. -/
def ShortRow.Paired (w : ShortRow) : Prop :=
  w.s = 1 ∧
    ∀ i : Fin 800,
      w.height (799 - i.val) = w.height (800 + i.val) ∧ |w.height (800 + i.val)| ≤ 10 ^ 9

private theorem band_44_error :
    3200 * 10 ^ 9 * ((8 : ℝ) ^ (2 * 44 + 1) / (Nat.factorial (2 * 44 + 1) : ℝ)) ≤
      ((1 / 10 ^ 40 : ℚ) : ℝ) := by
  have h :=
    (Rat.cast_le (K := ℝ)).mpr
      (by decide +kernel :
        3200 * 10 ^ 9 * ((8 : ℚ) ^ (2 * 44 + 1) / (Nat.factorial (2 * 44 + 1) : ℚ)) ≤ 1 / 10 ^ 40)
  push_cast at h ⊢
  exact h

/-- Certify the root on an exact rational interval by checking the
two sine polynomials with a common error allowance. No assumption on
the ordering of the zeros is used. -/
theorem ShortRow.Valid.band_root {w : ShortRow} (hw : w.Valid) (hl : w.s * w.n = 1600)
    (hp : w.Paired) (l r : ℚ) (ha : 0 < l) (hab : l ≤ r) (hb : r ≤ 1)
    (hx : 1 / 10 ^ 40 ≤ bandPolynomial w.height l 44)
    (hy : bandPolynomial w.height r 44 ≤ -(1 / 10 ^ 40)) :
    ∃ t ∈ Set.Icc (l : ℝ) (r : ℝ), (splineAngularFourier w.mainTest t).re = 0 := by
  have h0 : w.fine = fun i ↦ (w.height i : ℝ) := by
    funext i
    rw [ShortRow.fine, hp.1, Nat.div_one]
  have h1 (i : ℕ) (hi : i < 800) : w.fine (799 - i) = w.fine (800 + i) := by
    rw [h0]
    exact congrArg Int.cast (hp.2 ⟨i, hi⟩).1
  have h2 (i : ℕ) (hi : i < 800) : |w.fine (800 + i)| ≤ 10 ^ 9 := by
    simp only [h0, ← Int.cast_abs]
    have h : |w.height (800 + i)| ≤ 10 ^ 9 := (hp.2 ⟨i, hi⟩).2
    exact_mod_cast h
  have h3 := (Rat.cast_le (K := ℝ)).mpr hx
  have h4 := (Rat.cast_le (K := ℝ)).mpr hy
  rw [band_polynomial_eq, ← h0] at h3 h4
  rw [Rat.cast_neg] at h4
  obtain ⟨t, ht, hs⟩ :=
    band_cosine_root h2 (by decide : Even 44) (by decide) (Rat.cast_pos.mpr ha)
      (Rat.cast_le.mpr hab) (by exact_mod_cast hb) band_44_error h3 h4
  refine ⟨t, ht, ?_⟩
  rw [hw.band_square hl h1, hs, zero_pow (by decide : 2 ≠ 0), zero_div]

end PseudoPrime.PrimeTestBounds.MillerRabin
