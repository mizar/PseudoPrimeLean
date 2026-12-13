/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Gamma.MangoldtWeight
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.SignedMangoldtSummability

/-! # Summability of the signed Gamma Euler weight

Finite resolvent coefficients may be combined before taking the infinite Mangoldt sum.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Gamma

/-- Claim: the actual signed Mangoldt Euler weight is summable.
Proof: apply the list theorem to the certified resolvent scales.
Role: permit the signed infinite Euler comparison and finite prefix subtraction. -/
theorem summable_gammaResolventMangoldtWeight : Summable gammaResolventMangoldtWeight := by
  exact
    Arithmetic.summable_finiteSignedMangoldtWeight gammaResolventCoefficients
      (List.forall_iff_forall_mem.mp gammaResolvent_scales_gt_half)

/-- Input: real character values bounded in absolute value by one.
Claim: their signed Mangoldt Euler series is summable.
Proof: apply summability of a bounded twist to the combined Mangoldt weight.
Role: justify the left side of the signed infinite Poisson comparison. -/
theorem summable_gamma_signed_euler (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) :
    Summable (fun n ↦ -c n * gammaResolventMangoldtWeight n) := by
  exact
    Analysis.summable_signed_weight gammaResolventMangoldtWeight c
      summable_gammaResolventMangoldtWeight hc

/-- Input: a finite prefix and real values bounded by one in absolute value.
Claim: the signed infinite series is bounded by total mass minus twice the prefix,
with the prefix correction retained exactly.
Proof: apply the paired prefix bound to the summable nonnegative Gamma weight.
Role: the infinite Euler-side input for the signed Poisson prefix bound. -/
theorem gamma_signed_euler_tsum_prefix_le (B : Finset ℕ) (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) :
    (∑' n : ℕ, -c n * gammaResolventMangoldtWeight n) ≤
      (∑' n : ℕ, gammaResolventMangoldtWeight n) - 2 * (∑ n ∈ B, gammaResolventMangoldtWeight n) +
        ∑ n ∈ B, (1 - c n) * gammaResolventMangoldtWeight n := by
  exact
    Analysis.signed_weight_prefix_le gammaResolventMangoldtWeight c
      summable_gammaResolventMangoldtWeight gammaResolventMangoldtWeight_nonneg hc B

/-- Input: any complex Dirichlet character and a finite prefix.
Claim: its real signed Euler sum obeys the infinite prefix bound with local correction.
Proof: real parts have absolute value at most the character norm, which is at most one.
Role: connect the infinite comparison directly to characters in the Poisson identity. -/
theorem gamma_character_signed_euler_prefix_le {q : ℕ} (χ : DirichletCharacter ℂ q) (B : Finset ℕ) :
    (∑' n : ℕ, -(χ n).re * gammaResolventMangoldtWeight n) ≤
      (∑' n : ℕ, gammaResolventMangoldtWeight n) - 2 * (∑ n ∈ B, gammaResolventMangoldtWeight n) +
        ∑ n ∈ B, (1 - (χ n).re) * gammaResolventMangoldtWeight n := by
  exact
    gamma_signed_euler_tsum_prefix_le B (fun n ↦ (χ n).re)
      (fun n ↦ (Complex.abs_re_le_norm (χ n)).trans (χ.norm_le_one n))

end PseudoPrime.AnalyticNumberTheory.Gamma
