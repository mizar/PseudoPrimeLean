/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TruncatedSelbergPrimorial
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The common half-unit gain in the Selberg denominator -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The sieve product at integer cutoff z includes every prime at
most z. Modulus one keeps the AGP coprime denominator available. -/
@[expose]
def windowPrimorial (z : ℕ) : ℕ :=
  (NumberTheory.PrimeProducts.primeSetLECoprime z 1).prod id

/-- The truncated reciprocal totient sum is the Selberg denominator
for both choices of the window cutoff. -/
@[expose]
noncomputable def windowSelberg (z : ℕ) : ℝ :=
  AGP.selbergTruncatedTotientSum (windowPrimorial z) z

/-- The window primorial is squarefree, as required by the inverse
weight and the exact diagonal main term. -/
theorem window_primorial_squarefree (z : ℕ) : Squarefree (windowPrimorial z) := by
  exact (NumberTheory.PrimeProducts.primeProductLECoprime_data z 1).1

/-- At seven the harmonic sum already exceeds log eight plus one half.
Monotonicity of the lower Euler sequence propagates the gain. -/
theorem harmonic_half {z : ℕ} (hz : 7 ≤ z) : Real.log ((z : ℝ) + 1) + 1 / 2 ≤ (harmonic z : ℝ) := by
  have h := Real.strictMono_eulerMascheroniSeq.monotone hz
  have he : harmonic 7 = 363 / 140 := by
    norm_num only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat,
      Nat.cast_one, Nat.cast_zero]
  have hl : Real.log (7 + 1) = 3 * Real.log 2 := by
    rw [show (7 : ℝ) + 1 = 2 ^ 3 by norm_num only, Real.log_pow, Nat.cast_ofNat]
  rw [Real.eulerMascheroniSeq, Real.eulerMascheroniSeq, he, Nat.cast_ofNat, hl] at h
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  linarith only [h, Real.log_two_lt_d9]

/-- For log cutoff u with exp u at least seven, rounding the cutoff
down still gives the full denominator u + 1/2 by harmonic comparison. -/
theorem window_selberg_lower {u : ℝ} (hu : 7 ≤ Real.exp u) :
    u + 1 / 2 ≤ windowSelberg ⌊Real.exp u⌋₊ := by
  have hz : 7 ≤ ⌊Real.exp u⌋₊ :=
    Nat.le_floor
      (by
        rw [Nat.cast_ofNat]; exact hu)
  have h := AGP.selbergTotient_coprime_ge_harmonic ⌊Real.exp u⌋₊ 1 one_pos
  rw [Nat.totient_one, Nat.cast_one, div_one, one_mul] at h
  have hl := Real.log_le_log (Real.exp_pos u) (Nat.lt_floor_add_one (Real.exp u)).le
  rw [Real.log_exp] at hl
  exact (add_le_add_left hl _).trans ((harmonic_half hz).trans h)

/-- The medium cutoff yields exactly the coefficient needed for the
main term after multiplication by the log height. -/
theorem medium_selberg_lower {L : ℝ} (hl : 43 ≤ L) :
    (1 / 4 + 0.5 / L) * L ≤ windowSelberg ⌊Real.exp (L / 4)⌋₊ := by
  have hp : 0 < L := by linarith only [hl]
  rw [add_mul, div_mul_cancel₀ _ hp.ne']
  exact
    le_trans (by linarith only : 1 / 4 * L + 0.5 ≤ L / 4 + 1 / 2)
      (window_selberg_lower (by linarith only [hl, Real.add_one_le_exp (L / 4)]))

/-- At the high cutoff the same half-unit gain replaces ten by
nine and a half in the denominator of the normalized sieve. -/
theorem high_selberg_lower {L : ℝ} (hl : 280 ≤ L) :
    (2 / 7 + -9.5 / L) * L ≤ windowSelberg ⌊Real.exp (2 / 7 * L - 10)⌋₊ := by
  have hp : 0 < L := by linarith only [hl]
  rw [add_mul, div_mul_cancel₀ _ hp.ne']
  exact
    le_trans (by linarith only : 2 / 7 * L + -9.5 ≤ 2 / 7 * L - 10 + 1 / 2)
      (window_selberg_lower (by linarith only [hl, Real.add_one_le_exp (2 / 7 * L - 10)]))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
