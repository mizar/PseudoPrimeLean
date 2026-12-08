/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope

/-! # Averaging prime-power sums for the three UKT characters -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The arithmetic sum with a paired Dirichlet-series coefficient and a real test. -/
noncomputable def splinePairedArithmetic (a : ℕ → ℂ) (f : ℝ → ℝ) : ℂ :=
  ∑' n : ℕ, (a (n + 1) + star (a (n + 1))) * (f (Real.log (n + 1)) : ℂ) / (Real.sqrt (n + 1) : ℂ)

/-- For an absolutely summable real Mangoldt weight, the real part of
the paired Dirichlet arithmetic sum is twice the unshifted sum. -/
theorem spline_dirichlet_arithmetic_re_summable {q : ℕ} (χ : DirichletCharacter ℂ q) {f : ℝ → ℝ}
    (hF :
      Summable
        (fun m : ℕ ↦
          (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * ((χ m).re * f (Real.log m)))) :
    (splinePairedArithmetic (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) f).re =
      2 *
        (∑' m : ℕ,
          (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * ((χ m).re * f (Real.log m))) := by
  let F (m : ℕ) : ℝ :=
    (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * ((χ m).re * f (Real.log m))
  change Summable F at hF
  have h0 : F 0 = 0 := by simp only [F, Nat.cast_zero, Real.sqrt_zero, div_zero, zero_mul]
  have hShift : ∑' m : ℕ, F (m + 1) = ∑' m : ℕ, F m := by
    have h := hF.tsum_eq_zero_add
    rw [h0, zero_add] at h
    exact h.symm
  have hPair (z : ℂ) : z + star z = ((2 * z.re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.star_def, Complex.add_re, Complex.conj_re, Complex.ofReal_re, two_mul]
    · simp only [Complex.star_def, Complex.add_im, Complex.conj_im, Complex.ofReal_im,
        add_neg_cancel]
  have hEq :
    splinePairedArithmetic (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) f =
      ∑' n : ℕ, ((2 * F (n + 1) : ℝ) : ℂ) := by
    unfold splinePairedArithmetic
    apply tsum_congr
    intro n
    rw [hPair]
    simp only [F, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      ← Complex.ofReal_mul, ← Complex.ofReal_div]
    apply congrArg Complex.ofReal
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  rw [hEq, ← Complex.ofReal_tsum, Complex.ofReal_re, tsum_mul_left, hShift]

/-- The real part of a paired Dirichlet arithmetic sum is twice the
unshifted Mangoldt sum weighted by the character's real part. -/
theorem spline_dirichlet_arithmetic_re {q : ℕ} (χ : DirichletCharacter ℂ q) {f : ℝ → ℝ} {R : ℝ}
    (hR : ∀ x, R < |x| → f x = 0) :
    (splinePairedArithmetic (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) f).re =
      2 *
        (∑' m : ℕ,
          (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * ((χ m).re * f (Real.log m))) := by
  apply spline_dirichlet_arithmetic_re_summable
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp R)
  apply summable_of_ne_finset_zero (s := Finset.range N)
  intro m hm
  have hExp : Real.exp R < (m : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr (le_of_not_gt fun h ↦ hm (Finset.mem_range.mpr h)))
  have hLog : R < Real.log m := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hExp
  simp only [hR _ (hLog.trans_le (le_abs_self _)), mul_zero]

/-- Average the three paired arithmetic terms at their original moduli.
A common finite logarithmic support justifies addition of the three sums. -/
theorem spline_pair_arithmetic_average {p q r : ℕ} (hp : Odd p) (hq : Odd q) (hr : Odd r)
    {f : ℝ → ℝ} {R : ℝ} (hR : ∀ x, R < |x| → f x = 0) :
    let A {d : ℕ} (χ : DirichletCharacter ℂ d) :=
      (splinePairedArithmetic (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) f).re
    2 *
        (∑' m : ℕ,
          (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
            (splinePairTrace hp hq hr m * f (Real.log m))) =
      (A (NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)) +
          A (NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)) +
          A (NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr))) /
        3 := by
  let F (a : ℕ → ℝ) (m : ℕ) :=
    (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * (a m * f (Real.log m))
  have hs (a : ℕ → ℝ) : Summable (F a) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp R)
    apply summable_of_ne_finset_zero (s := Finset.range N)
    intro m hm
    have hExp : Real.exp R < (m : ℝ) :=
      hN.trans_le (Nat.cast_le.mpr (le_of_not_gt fun h ↦ hm (Finset.mem_range.mpr h)))
    have hLog : R < Real.log m := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hExp
    simp only [F, hR _ (hLog.trans_le (le_abs_self _)), mul_zero]
  let a (m : ℕ) := (NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq) m).re
  let b (m : ℕ) := (NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr) m).re
  let c (m : ℕ) := (NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr) m).re
  have h (m : ℕ) : F (splinePairTrace hp hq hr) m = (F a m + F b m + F c m) / 3 := by
    simp only [F, splinePairTrace, a, b, c]
    ring
  dsimp only
  simp only [spline_dirichlet_arithmetic_re _ hR]
  change
    2 * (∑' m, F (splinePairTrace hp hq hr) m) =
      (2 * (∑' m, F a m) + 2 * (∑' m, F b m) + 2 * (∑' m, F c m)) / 3
  rw [tsum_congr h, tsum_div_const]
  change 2 * ((∑' m, ((F a + F b) m + F c m)) / 3) = _
  have hsum := ((hs a).add (hs b)).tsum_add (hs c)
  have hab := (hs a).tsum_add (hs b)
  simp only [Pi.add_apply] at hsum ⊢
  rw [hsum, hab]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
