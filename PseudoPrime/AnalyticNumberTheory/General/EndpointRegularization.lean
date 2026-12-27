/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.General.EntireHadamard
public import PseudoPrime.AnalyticNumberTheory.General.EntireOrder

/-!
# Endpoint regularization and logarithmic zero expansions

Remove integral orders at zero and one before applying the entire centered
Hadamard identity. The recovered logarithmic derivative keeps both endpoint
terms, including negative orders when the original function has endpoint zeros.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.General

/-- At a point away from zero and one where L is differentiable and nonzero,
multiplication by (s(1-s))^r adds r/s+r/(s-1) to its logarithmic derivative.
The integer r allows poles and endpoint zeros to be treated with the same formula.
This is the endpoint correction used in the logarithmic explicit formula. -/
theorem logDeriv_endpointRegularization {L : ℂ → ℂ} {s : ℂ} (r : ℤ) (hs : s ≠ 0) (h1 : s ≠ 1)
    (hL : L s ≠ 0) (hd : DifferentiableAt ℂ L s) :
    logDeriv (fun z ↦ (z * (1 - z)) ^ r * L z) s =
      (r : ℂ) * (1 / s + 1 / (s - 1)) + logDeriv L s := by
  have hp : s * (1 - s) ≠ 0 := mul_ne_zero hs (sub_ne_zero.mpr h1.symm)
  have hb : DifferentiableAt ℂ (fun z : ℂ ↦ z * (1 - z)) s :=
    differentiableAt_id.mul ((differentiableAt_const (c := (1 : ℂ))).sub differentiableAt_id)
  rw [logDeriv_fun_mul (f := fun z : ℂ ↦ (z * (1 - z)) ^ r) (g := L) s (zpow_ne_zero r hp) hL
      (hb.zpow (Or.inl hp)) hd,
    logDeriv_fun_zpow hb]
  congr 1
  rw [logDeriv_fun_mul (f := fun z : ℂ ↦ z) (g := fun z ↦ 1 - z) s hs (sub_ne_zero.mpr h1.symm)
      differentiableAt_id ((differentiableAt_const (c := (1 : ℂ))).sub differentiableAt_id)]
  rw [logDeriv_id', logDeriv_apply, ((hasDerivAt_id' s).const_sub (1 : ℂ)).deriv]
  rw [show (1 - s : ℂ) = -(s - 1) from (neg_sub s 1).symm, neg_div_neg_eq]

/-- Away from zero and one, a regularization identity implies equality of
logarithmic derivatives. Restrict the pointwise identity to a neighborhood that
avoids both endpoints, then use locality of derivatives. No value of the
meromorphic function at its poles is prescribed; F has its own endpoint values. -/
theorem logDeriv_eq_of_endpointRegularization {L F : ℂ → ℂ} (r : ℤ)
    (hreg : ∀ z, z ≠ 0 → z ≠ 1 → F z = (z * (1 - z)) ^ r * L z) {s : ℂ} (hs : s ≠ 0) (h1 : s ≠ 1) :
    logDeriv F s = logDeriv (fun z ↦ (z * (1 - z)) ^ r * L z) s := by
  have he : F =ᶠ[nhds s] (fun z ↦ (z * (1 - z)) ^ r * L z) := by
    filter_upwards [eventually_ne_nhds hs, eventually_ne_nhds h1] with z hz0 hz1
    exact hreg z hz0 hz1
  simp only [logDeriv_apply, he.deriv_eq, he.eq_of_nhds]

end PseudoPrime.AnalyticNumberTheory.General
