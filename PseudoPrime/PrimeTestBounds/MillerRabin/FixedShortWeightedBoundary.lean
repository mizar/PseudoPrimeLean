/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SharpFinite
import PseudoPrime.Analysis.NumericalLogBounds

/-! # The signed boundary term at an interpolated cutoff -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Interpolating the two unknown-trace minima cannot exceed the passed
weight at the same point. Both endpoint gaps are nonnegative, so this also
works across a sign change of the kernel. -/
theorem signed_interpolation_le {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (x y : ℝ) :
    (1 - s) * min (3 * x) (-x) + s * min (3 * y) (-y) ≤ 3 * ((1 - s) * x + s * y) := by
  apply
    (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hu))
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hs)).trans_eq
  ring

/-- Below one million the finite sieve bounds the absolute error throughout
the whole unit interval. The positive constant log(2π) only raises the lower
bound, so the same signed comparison applies at both early cutoffs. -/
theorem correctedBoundary_small {m : ℕ} (hl : 1423 ≤ m) (hu : m < 1000000) :
    CorrectedBoundary m 716 := by
  intro x ha hb
  have h1 : 1423 ≤ x := (by exact_mod_cast hl : (1423 : ℝ) ≤ m).trans ha
  have h2 : x ≤ 1000000 := hb.trans (by exact_mod_cast Nat.succ_le_of_lt hu)
  have hp : 0 < x := by linarith only [h1]
  have he := (abs_le.mp (AnalyticNumberTheory.JointChebyshev.psi_716_million h1 h2)).1
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hp)).mpr
  rw [Int.cast_ofNat]
  linarith only [he, Analysis.log_two_mul_pi_gt]

/-- The two fixed cutoffs above exp(12.1) and below one million use the
same finite lower bound, without a hypothesis on the fractional cutoff. -/
theorem correctedBoundary_early : CorrectedBoundary 179931 716 ∧ CorrectedBoundary 999989 716 := by
  exact
    ⟨correctedBoundary_small (by decide) (by decide),
      correctedBoundary_small (by decide) (by decide)⟩

/-- The corrected logarithmic error used in both boundary terms of partial
summation. The factor exp(-t/2) normalizes the error at x = exp t. -/
@[expose]
noncomputable def correctedPsiError (t : ℝ) : ℝ :=
  Real.exp (-t / 2) * (Chebyshev.psi (Real.exp t) - Real.exp t + Real.log (2 * Real.pi))

/-- A closed unit-interval certificate supplies the signed lower bound at
every admissible logarithmic cutoff. Use the exponential representation
of the square root to translate the normalization. -/
theorem CorrectedBoundary.at_log {m : ℕ} {z : ℤ} (h : CorrectedBoundary m z) (hm : 0 < m) {t : ℝ}
    (hl : Real.log m ≤ t) (hu : t ≤ Real.log ((m : ℝ) + 1)) :
    -(z : ℝ) / 1000 ≤ correctedPsiError t := by
  have ha : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hb := add_pos ha zero_lt_one
  have ht := h (Real.exp t) ((Real.log_le_iff_le_exp ha).mp hl) ((Real.le_log_iff_exp_le hb).mp hu)
  rw [← Real.exp_half, div_eq_mul_inv _ (Real.exp (t / 2)), mul_comm _ (Real.exp _)⁻¹, ←
    Real.exp_neg, ← neg_div] at ht
  exact ht

/-- At an interpolated fixed cutoff, the two partial-summation endpoint
terms have a nonnegative combined coefficient. Multiply the certified
lower error by this gap even when the stored signed tick is negative. -/
theorem CorrectedBoundary.weighted {m : ℕ} {z : ℤ} (h : CorrectedBoundary m z) (hm : 0 < m) {t : ℝ}
    (hl : Real.log m ≤ t) (hu : t ≤ Real.log ((m : ℝ) + 1)) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (x y : ℝ) :
    let v := 3 * ((1 - s) * x + s * y)
    let w := (1 - s) * min (3 * x) (-x) + s * min (3 * y) (-y)
    2 * (-(z : ℝ) / 1000) * (v - w) ≤ 2 * correctedPsiError t * (v - w) := by
  exact
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.at_log hm hl hu) (by norm_num only))
      (sub_nonneg.mpr (signed_interpolation_le hs hs' x y))

end PseudoPrime.PrimeTestBounds.MillerRabin
