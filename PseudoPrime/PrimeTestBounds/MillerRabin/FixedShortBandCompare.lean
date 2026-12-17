/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandBox

/-! # Integer checks for the normalized remainder -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Multiply two intervals with outward rounding at the spectral scale. -/
def bandMul := Analysis.roundedProduct bandScale

/-- Products retain both endpoints after directed rounding. -/
theorem band_mul {I J : Analysis.IntegerInterval} {x y : ℝ}
    (hx : I.Contains bandScale x) (hy : J.Contains bandScale y) :
    (bandMul I J).Contains bandScale (x * y) := by
  exact Analysis.roundedProduct_contains (by decide) hx hy

/-- Compare the two endpoints of the signed remainder against the
lower bound on the square. Horner evaluation reduces interval loss. -/
def bandCompare (C U V X : Analysis.IntegerInterval) : Bool :=
  let o := bandRound 1
  let q := U.add (bandMul V X)
  let s := o.add (bandMul X q)
  let p := bandMul V (s.add o)
  let r := bandMul (bandMul U q) ((bandMul (bandRound 2) s).add o)
  let m := bandMul C (p.add r.neg)
  let b := bandMul s s
  decide (-b.lower ≤ m.lower ∧ m.upper ≤ b.lower)

private theorem band_abs {M B : Analysis.IntegerInterval} {m b : ℝ}
    (hm : M.Contains bandScale m) (hb : B.Contains bandScale b)
    (h : -B.lower ≤ M.lower ∧ M.upper ≤ B.lower) : |m| ≤ b := by
  have hg : 0 ≤ (bandScale : ℝ) := by norm_num only [bandScale]
  apply le_trans _ hb.1
  rw [abs_le, ← neg_div, ← Int.cast_neg]
  exact ⟨(div_le_div_of_nonneg_right (Int.cast_le.mpr h.1) hg).trans hm.1,
    hm.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr h.2) hg)⟩

/-- A successful interval comparison proves the remainder bound on
the entire cell, including the selected root. -/
theorem band_compare {C U V X : Analysis.IntegerInterval} {c u v x : ℝ}
    (hc : C.Contains bandScale c) (hu : U.Contains bandScale u)
    (hv : V.Contains bandScale v) (hx : X.Contains bandScale x)
    (hp : 0 < c) (h : bandCompare C U V X) :
    let s := 1 + u * x + v * x ^ 2
    c * |v * (s + 1) - u * (u + v * x) * (2 * s + 1)| ≤ s ^ 2 := by
  have ho := band_round 1
  have ht := band_round 2
  rw [Rat.cast_one] at ho
  rw [Rat.cast_ofNat] at ht
  have hq := Analysis.IntegerInterval.add_contains hu (band_mul hv hx)
  have hs := Analysis.IntegerInterval.add_contains ho (band_mul hx hq)
  have hl := band_mul hv (Analysis.IntegerInterval.add_contains hs ho)
  have hr := band_mul (band_mul hu hq)
    (Analysis.IntegerInterval.add_contains (band_mul ht hs) ho)
  have hm := band_mul hc (Analysis.IntegerInterval.add_contains hl
    (Analysis.IntegerInterval.neg_contains hr))
  have hh := band_abs hm (band_mul hs hs) (of_decide_eq_true h)
  rw [abs_mul, abs_of_pos hp, ← sub_eq_add_neg, ← pow_two] at hh
  rw [show 1 + x * (u + v * x) = 1 + u * x + v * x ^ 2 by ring] at hh
  exact hh

end PseudoPrime.PrimeTestBounds.MillerRabin
