/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighMillion
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.Band3500
import PseudoPrime.Analysis.NumericalLogBounds

/-! # Corrected boundary terms for the fixed logarithmic cutoffs -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The finite joint sieve gives the starting tick for the fixed cutoffs.
One million is not a prime power, so the outgoing state already includes
every contribution through this closed endpoint. -/
theorem fixedShort_million_tick : (999586518104918955 : ℝ) ≤ 10 ^ 12 * Chebyshev.psi 1000000 := by
  have h :=
    (AnalyticNumberTheory.JointChebyshev.high_million
        AnalyticNumberTheory.JointChebyshev.prefix3500.1).1
  have hp :
    AnalyticNumberTheory.JointChebyshev.Prefix 999999 999586518104918955 999593238652839812
      1102422326452684 1102435268224133 :=
    h.2
  have hn : ¬IsPrimePow (999999 + 1 : ℕ) := by decide +kernel
  have ht :=
    (AnalyticNumberTheory.JointChebyshev.prefix_other hp hn (fun hc ↦ hn hc.isPrimePow)).psiLo
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_add, Nat.cast_one] at ht
  norm_num only
  exact ht

/-- Integer comparisons bracketing a signed square-root term at an integer m.
For a nonnegative multiplier use the lower endpoint, otherwise the upper one.
The scale of both the psi tick A and the root tick r is ten to the twelfth. -/
@[expose]
def correctedTickCheck (m A r : ℕ) (z : ℤ) : Prop :=
  (if 0 ≤ z then r ^ 2 ≤ 10 ^ 24 * m else 10 ^ 24 * (m + 1) ≤ r ^ 2) ∧
    0 ≤ 1000 * ((A : ℤ) - m * 10 ^ 12) + 837 * 10 ^ 12 + z * r

/-- The sign-dependent square comparison gives a common lower estimate
for the product at every real point of the closed unit interval. -/
private theorem corrected_root {m A r : ℕ} {z : ℤ} (h : correctedTickCheck m A r z) {x : ℝ}
    (hl : (m : ℝ) ≤ x) (hu : x ≤ (m : ℝ) + 1) : (z : ℝ) * r ≤ z * (10 ^ 12 * Real.sqrt x) := by
  have hx := (Nat.cast_nonneg m).trans hl
  have hs : (10 ^ 12 * Real.sqrt x) ^ 2 = 10 ^ 24 * x := by
    rw [mul_pow, Real.sq_sqrt hx]
    ring
  have hr := h.1
  split at hr
  next hz =>
    have he : (r : ℝ) ^ 2 ≤ 10 ^ 24 * (m : ℝ) := by exact_mod_cast hr
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hz)
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num only) (Real.sqrt_nonneg _))
    rw [hs]
    exact he.trans (mul_le_mul_of_nonneg_left hl (by norm_num only))
  next hz =>
    have he : 10 ^ 24 * ((m : ℝ) + 1) ≤ (r : ℝ) ^ 2 := by exact_mod_cast hr
    apply mul_le_mul_of_nonpos_left _ (by exact_mod_cast (lt_of_not_ge hz).le)
    apply le_of_sq_le_sq _ (Nat.cast_nonneg r)
    rw [hs]
    exact (mul_le_mul_of_nonneg_left hu (by norm_num only)).trans he

/-- A lower psi tick at m and a signed integer check give the corrected
boundary estimate throughout the unit interval above m. Retaining log(2π)
pays for the step from m to m+1 and leaves the offset 837/1000. -/
theorem correctedTickCheck.sound {m A r : ℕ} {z : ℤ} (h : correctedTickCheck m A r z)
    (ha : (A : ℝ) ≤ 10 ^ 12 * Chebyshev.psi m) {x : ℝ} (hx : 0 < x) (hl : (m : ℝ) ≤ x)
    (hu : x ≤ (m : ℝ) + 1) :
    -(z : ℝ) / 1000 ≤ (Chebyshev.psi x - x + Real.log (2 * Real.pi)) / Real.sqrt x := by
  have he : 0 ≤ 1000 * ((A : ℝ) - m * 10 ^ 12) + 837 * 10 ^ 12 + (z : ℝ) * r := by
    have hh := Int.cast_nonneg (R := ℝ) h.2
    simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
      Int.cast_pow] using hh
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hx)).2
  linarith only [he, corrected_root h hl hu, ha, Chebyshev.psi_mono hl, Analysis.log_two_mul_pi_gt,
    hu]

end PseudoPrime.PrimeTestBounds.MillerRabin
