/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcValue
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcSpan

/-! # Enclosing the signed comparison at an integer cut -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Evaluate the moving term with an independent half exponential e.
Holding e fixed makes the remaining dependence on t concave. The same
expression over rationals supplies the four corner checks. -/
def boxValue {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q r s Z e t : K) : K :=
  let x := p * t + r
  let y := q * t + s
  4 * e * (x - y - 2 * (p - q)) + 2 * Z * (x - y) -
    49 / 1000 * (|2 * p - x| + |2 * q - y|)

private theorem box_root {p q r s Z e t l h : ℝ} (hl : l ≤ e) (hh : e ≤ h) :
    min (boxValue p q r s Z l t) (boxValue p q r s Z h t) ≤ boxValue p q r s Z e t := by
  unfold boxValue
  dsimp only
  rcases le_total 0 (p * t + r - (q * t + s) - 2 * (p - q)) with hp | hp
  · apply le_trans (min_le_left _ _)
    linarith only [mul_le_mul_of_nonneg_right hl hp]
  apply le_trans (min_le_right _ _)
  linarith only [mul_le_mul_of_nonpos_right hh hp]

private theorem box_log {p q r s Z e a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
    min (boxValue p q r s Z e a) (boxValue p q r s Z e b) ≤ boxValue p q r s Z e t := by
  obtain ⟨u, v, hu, hv, hs, rfl⟩ := height_weights ha hb
  have hl := mul_le_mul_of_nonneg_left
    (min_le_left (boxValue p q r s Z e a) (boxValue p q r s Z e b)) hu
  have hr := mul_le_mul_of_nonneg_left
    (min_le_right (boxValue p q r s Z e a) (boxValue p q r s Z e b)) hv
  have hx := arc_abs hu hv hs p r a b
  have hy := arc_abs hu hv hs q s a b
  unfold boxValue at hl hr ⊢
  dsimp only at hl hr ⊢
  rw [show v = 1 - u by linarith only [hs]] at hr hx hy ⊢
  linarith only [hl, hr, hx, hy]

/-- Enclose the moving part from below at log m using two bounds for
log m and two for the square root. The four endpoint values suffice. -/
theorem arcValue_box {m : ℕ} (hm : 0 < m) {l h a b : ℝ}
    (hl : l ≤ Real.sqrt m) (hh : Real.sqrt m ≤ h)
    (ha : a ≤ Real.log m) (hb : Real.log m ≤ b) (p q r s Z : ℝ) :
    min (min (boxValue p q r s Z l a) (boxValue p q r s Z h a))
      (min (boxValue p q r s Z l b) (boxValue p q r s Z h b)) ≤
      arcValue p q r s Z (Real.log m) := by
  apply le_trans (min_le_min (box_root hl hh) (box_root hl hh))
  apply le_trans (box_log ha hb)
  unfold arcValue boxValue cellMain
  dsimp only
  rw [Real.exp_half, Real.exp_log (Nat.cast_pos.mpr hm),
    show (p - q) * Real.log m + (r - s) = p * Real.log m + r - (q * Real.log m + s) by ring]
  exact le_of_eq (by ring)

end PseudoPrime.PrimeTestBounds.MillerRabin
