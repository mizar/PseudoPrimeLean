/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Chebyshev lower bounds from fixed-point endpoint comparisons -/

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- A squared comparison of natural-number ticks bounds the real deficit at `b`.
The positive denominator `q` scales the lower value `w`, and `c / d` is the
coefficient of the square-root error. This is the endpoint test for a grid. -/
public theorem sqrt_deficit_le_of_ticks {q w b c d : ℕ} (hq : 0 < q) (hc : 0 < c) (hd : 0 < d)
    (hcheck : d ^ 2 * (b * q - w) ^ 2 ≤ c ^ 2 * b * q ^ 2) :
    (b : ℝ) - ((c : ℝ) / d) * Real.sqrt b ≤ (w : ℝ) / q := by
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hcr : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hdr : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  by_cases hw : b * q ≤ w
  · have hw' : (b : ℝ) * q ≤ w := by simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hw
    have h := (le_div_iff₀ hqr).mpr hw'
    exact (sub_le_self _ (mul_nonneg (div_nonneg hcr.le hdr.le) (Real.sqrt_nonneg _))).trans h
  have hw' : w ≤ b * q := (lt_of_not_ge hw).le
  have hs : (d : ℝ) ^ 2 * ((b : ℝ) * q - w) ^ 2 ≤ (c : ℝ) ^ 2 * (b : ℝ) * (q : ℝ) ^ 2 := by
    have hcast := (Nat.cast_le (α := ℝ)).mpr hcheck
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hw'] using hcast
  have hr : (d : ℝ) * ((b : ℝ) * q - w) / ((c : ℝ) * q) ≤ Real.sqrt b := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos (mul_pos hcr hqr) 2)).mpr (by nlinarith only [hs])
  have h := (div_le_iff₀ (mul_pos hcr hqr)).mp hr
  have hscaled : (b : ℝ) * q - w ≤ (c * Real.sqrt b * q) / d :=
    (le_div_iff₀ hdr).mpr (by nlinarith only [h])
  apply (le_div_iff₀ hqr).mpr
  rw [sub_mul, div_mul_eq_mul_div, div_mul_eq_mul_div]
  linarith only [hscaled]

/-- The square-root deficit target increases to the right of `x` when the
coefficient is at most `2 * sqrt x`. -/
private theorem sqrt_deficit_mono {x y c : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hc : c ≤ 2 * Real.sqrt x) :
    x - c * Real.sqrt x ≤ y - c * Real.sqrt y := by
  have hs := Real.sqrt_le_sqrt hy
  have hbound : c ≤ Real.sqrt y + Real.sqrt x := by linarith only [hs, hc]
  have hp := mul_le_mul_of_nonneg_right hbound (sub_nonneg.mpr hs)
  nlinarith only [hp, Real.sq_sqrt hx, Real.sq_sqrt (hx.trans hy)]

/-- A squared coefficient test at an integer `u ≤ x` ensures the deficit target
is increasing from `x` to `b`. A successful crossing at `b` then transfers the
Chebyshev lower value at `a` to any `x` in `[a,b]`. -/
public theorem psi_lower_of_sqrt_ticks_wide {x : ℝ} {a b q w c d u : ℕ} (hu : (u : ℝ) ≤ x)
    (ha : (a : ℝ) ≤ x) (hb : x ≤ (b : ℝ)) (hq : 0 < q) (hc : 0 < c) (hd : 0 < d)
    (hcoef : c ^ 2 ≤ 4 * d ^ 2 * u) (hpsi : (w : ℝ) / q ≤ Chebyshev.psi a)
    (hcheck : d ^ 2 * (b * q - w) ^ 2 ≤ c ^ 2 * b * q ^ 2) :
    x - (c : ℝ) / d * Real.sqrt x ≤ Chebyshev.psi x := by
  have hx := (Nat.cast_nonneg u).trans hu
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hcast : (c : ℝ) ^ 2 ≤ 4 * (d : ℝ) ^ 2 * u := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hcoef
  have hroot : (c : ℝ) / (2 * d) ≤ Real.sqrt x := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow]
    apply (div_le_iff₀ (pow_pos (mul_pos (by norm_num only) hd₀) 2)).mpr
    have h :=
      mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 4) (sq_nonneg (d : ℝ)))
    nlinarith only [hcast.trans h]
  have hcap : (c : ℝ) / d ≤ 2 * Real.sqrt x := by
    apply (div_le_iff₀ hd₀).mpr
    have h := (div_le_iff₀ (mul_pos (by norm_num only) hd₀)).mp hroot
    nlinarith only [h]
  exact
    (sqrt_deficit_mono hx hb hcap).trans
      ((sqrt_deficit_le_of_ticks hq hc hd hcheck).trans (hpsi.trans (Chebyshev.psi_mono ha)))

/-- A Chebyshev lower value at `a` and a successful deficit test at `b`
give the lower estimate at each `x ≥ 1` in `[a, b]`. Monotonicity moves the
right-endpoint target and the left-endpoint bound to the same point. -/
public theorem psi_lower_of_sqrt_ticks {x : ℝ} {a b q w c d : ℕ} (hx : 1 ≤ x) (ha : (a : ℝ) ≤ x)
    (hb : x ≤ (b : ℝ)) (hq : 0 < q) (hc : 0 < c) (hd : 0 < d) (hcap : (c : ℝ) / d ≤ 2)
    (hpsi : (w : ℝ) / q ≤ Chebyshev.psi a) (hcheck : d ^ 2 * (b * q - w) ^ 2 ≤ c ^ 2 * b * q ^ 2) :
    x - (c : ℝ) / d * Real.sqrt x ≤ Chebyshev.psi x := by
  have hs : 1 ≤ Real.sqrt x := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hx
  have hbound : (c : ℝ) / d ≤ 2 * Real.sqrt x := by linarith only [hs, hcap]
  exact
    (sqrt_deficit_mono ((by norm_num only : (0 : ℝ) ≤ 1).trans hx) hb hbound).trans
      ((sqrt_deficit_le_of_ticks hq hc hd hcheck).trans (hpsi.trans (Chebyshev.psi_mono ha)))

end PseudoPrime.AnalyticNumberTheory.Arithmetic
