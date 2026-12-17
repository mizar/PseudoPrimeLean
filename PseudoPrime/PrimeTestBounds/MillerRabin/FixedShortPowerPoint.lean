/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowerCredit
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidBoundary
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoxSpan

/-! # Bounds for individual covered prime powers -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The grid index and a rational lower bound for the weight of
a covered prime power. The grid locates the two neighboring test values. -/
def PowerPoint (n k : ℕ) (q : ℚ) : Prop :=
  n.minFac ≤ 2000 ∧
    Real.log n ∈ Set.Icc ((k : ℝ) / 100) (((k : ℝ) + 1) / 100) ∧
    0 ≤ q ∧ (q : ℝ) ≤ 8 * (ArithmeticFunction.vonMangoldt n / Real.sqrt n)

/-- Certify a power using rational logarithm intervals for the base
and the power, and a rational upper bound for its square root. -/
theorem power_point (p e n k i j : ℕ) (q l d : ℚ) (hp : Nat.Prime p) (he : e ≠ 0) (hen : n = p ^ e)
    (hm : n.minFac ≤ 2000) (hl : Analysis.rationalLogIntervalCheck p i 32 l 10 = true)
    (hk : Analysis.rationalLogIntervalCheck n j 32 (k / 100) ((k + 1) / 100) = true) (hd : 0 ≤ d)
    (hs : (n : ℚ) ≤ d ^ 2) (hq : 0 ≤ q) (hw : q * d ≤ 8 * l) : PowerPoint n k q := by
  have ht := Analysis.rationalLogIntervalCheck_sound hk
  have ha := (Analysis.rationalLogIntervalCheck_sound hl).1
  push_cast at ht ha
  refine ⟨hm, ht, hq, ?_⟩
  have hn : 0 < n := hen.symm ▸ pow_pos hp.pos e
  have hm' : ArithmeticFunction.vonMangoldt n = Real.log p := by
    rw [hen, ArithmeticFunction.vonMangoldt_apply_pow he,
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  rw [hm', ← mul_div_assoc, le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))]
  have hd' : Real.sqrt n ≤ (d : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨Rat.cast_nonneg.mpr hd, by exact_mod_cast hs⟩
  exact
    (mul_le_mul_of_nonneg_left hd' (Rat.cast_nonneg.mpr hq)).trans
      (le_trans (by exact_mod_cast hw : (q : ℝ) * d ≤ 8 * l)
        (mul_le_mul_of_nonneg_left ha (by norm_num only)))

/-- Bound the test from below throughout a grid cell by checking the
same rational number against both normalized lag values. -/
theorem ShortRow.Valid.test_floor {w : ShortRow} (hw : w.Valid) {k : ℕ} {x : ℝ} {r : ℚ}
    (hk : k < w.s * w.n) (hx : x ∈ Set.Icc ((k : ℝ) / 100) (((k : ℝ) + 1) / 100))
    (ha : r * w.W ≤ w.lag k) (hb : r * w.W ≤ w.lag (k + 1)) : (r : ℝ) ≤ w.test x := by
  have hp : 0 < (w.W : ℝ) := Nat.cast_pos.mpr hw.positive
  have hl : (r : ℝ) ≤ w.node k := (le_div_iff₀ hp).mpr (by exact_mod_cast ha)
  have hu : (r : ℝ) ≤ w.node (k + 1) := (le_div_iff₀ hp).mpr (by exact_mod_cast hb)
  have ht :=
    cellSpline_line (by norm_num only : (0 : ℝ) < 1 / 100) hk (a := x) (b := x)
      (by linarith only [hx.1]) (by linarith only [hx.2]) w.node
      (show x ∈ Set.Icc x x from ⟨le_rfl, le_rfl⟩)
  rw [ShortRow.test, ht]
  have h1 : 0 ≤ 100 * x - k := by linarith only [hx.1]
  have h2 : 0 ≤ 1 - (100 * x - k) := by linarith only [hx.2]
  linarith only [mul_le_mul_of_nonneg_left hl h2, mul_le_mul_of_nonneg_left hu h1]

/-- Multiply the weight and interpolation bounds to recover this
power's guaranteed extra contribution to the signed comparison. -/
theorem PowerPoint.credit {n k : ℕ} {q : ℚ} (h : PowerPoint n k q) {w : ShortRow} (hw : w.Valid)
    (hk : k < w.s * w.n) (r : ℚ) (ha : r * w.W ≤ w.lag k) (hb : r * w.W ≤ w.lag (k + 1)) :
    ((q * r : ℚ) : ℝ) ≤ powerCredit w.test n := by
  rw [powerCredit, ite_eq_left h.1, Rat.cast_mul]
  exact
    (mul_le_mul_of_nonneg_left ((hw.test_floor hk h.2.1 ha hb).trans (le_max_right _ _))
          (Rat.cast_nonneg.mpr h.2.2.1)).trans
      (mul_le_mul_of_nonneg_right h.2.2.2 (le_max_left _ _))

end PseudoPrime.PrimeTestBounds.MillerRabin
