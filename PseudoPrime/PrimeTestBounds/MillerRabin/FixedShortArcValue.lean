/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcMain

/-! # Interpolating the two slope penalties at a moving cutoff -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The part of the signed comparison that varies across one mesh
interval. The two affine weights have slopes p and q and intercepts r
and s. Z is the common lower bound on the corrected prime sum error. -/
noncomputable def arcValue (p q r s Z t : ℝ) : ℝ :=
  cellMain (p - q) t ((p - q) * t + (r - s)) +
    2 * Z * ((p - q) * t + (r - s)) -
    0.049 * (|2 * p - (p * t + r)| + |2 * q - (q * t + s)|)

private theorem arc_abs {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    (p r a d : ℝ) :
    |2 * p - (p * (u * a + v * d) + r)| ≤
      u * |2 * p - (p * a + r)| + v * |2 * p - (p * d + r)| := by
  rw [show 2 * p - (p * (u * a + v * d) + r) =
      u * (2 * p - (p * a + r)) + v * (2 * p - (p * d + r)) by
        rw [show v = 1 - u by linarith only [hs]]
        ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv])

/-- The moving signed comparison inherits the same interpolation
loss as the main term. The signed boundary is affine and the two
negative absolute values are concave along the chord. -/
theorem arcValue_chord {a d p q r s U u v : ℝ} (Z : ℝ) (had : a ≤ d) (hU : 0 ≤ U)
    (hc : ∀ t ∈ Set.Icc a d,
      Real.exp (t / 2) * ((p - q) * t + (r - s) + 2 * (p - q)) ≤ U)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1) :
    u * arcValue p q r s Z a + v * arcValue p q r s Z d - U * (d - a) ^ 2 / 8 ≤
      arcValue p q r s Z (u * a + v * d) := by
  have hm := cellMain_chord had hU hc hu hv hs
  have hl := arc_abs hu hv hs p r a d
  have hr := arc_abs hu hv hs q s a d
  unfold arcValue
  rw [show v = 1 - u by linarith only [hs]] at hm hl hr ⊢
  linarith only [hm, hl, hr]

/-- If the endpoint margins include the chord loss, linear interpolation
of the two log heights yields the strict margin on the entire interval.
The constant C collects the terms independent of the moving cut. -/
theorem arcValue_margin {a d p q r s Z U u v A B C : ℝ} (had : a ≤ d) (hU : 0 ≤ U)
    (hc : ∀ t ∈ Set.Icc a d,
      Real.exp (t / 2) * ((p - q) * t + (r - s) + 2 * (p - q)) ≤ U)
    (ha : 2 * A + U * (d - a) ^ 2 / 8 < C + arcValue p q r s Z a)
    (hd : 2 * B + U * (d - a) ^ 2 / 8 < C + arcValue p q r s Z d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1) :
    2 * (u * A + v * B) < C + arcValue p q r s Z (u * a + v * d) := by
  have h := arcValue_chord Z had hU hc hu hv hs
  rcases hu.eq_or_lt with he | he
  · rw [← he, zero_add] at hs
    rw [← he, hs, zero_mul, zero_mul, zero_add, zero_add, one_mul, one_mul]
    linarith only [hd, mul_nonneg hU (sq_nonneg (d - a))]
  have hl := mul_lt_mul_of_pos_left ha he
  have hr := mul_le_mul_of_nonneg_left hd.le hv
  rw [show v = 1 - u by linarith only [hs]] at h hr ⊢
  linarith only [hl, hr, h]

end PseudoPrime.PrimeTestBounds.MillerRabin
