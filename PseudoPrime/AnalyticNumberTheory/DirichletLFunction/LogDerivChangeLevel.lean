/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PseudoPrime.AnalyticNumberTheory.Arithmetic.PrimeFactors
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.PrimitiveZeroTransfer

/-! # Finite Euler corrections to the Dirichlet logarithmic derivative -/

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

/-- The derivative of the local factor at a positive prime is its twisted
power times the complex logarithm of that prime. -/
private theorem euler_factor_hasDeriv {q p : ℕ} (χ : DirichletCharacter ℂ q) (hp : p.Prime)
    (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ 1 - χ p * (p : ℂ) ^ (-z)) (χ p * (p : ℂ) ^ (-s) * Complex.log p) s := by
  have hh :=
    ((hasDerivAt_id s).neg.const_cpow (c := (p : ℂ))
          (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero))).const_mul
      (χ p)
  convert (hasDerivAt_const s (1 : ℂ)).sub hh using 1
  · rfl
  · change _ = 0 - χ p * ((p : ℂ) ^ (-s) * Complex.log p * -1)
    ring

/-- On the closed half-plane `Re s ≥ 1`, the twisted prime power has
norm at most one half, since the prime is at least two. -/
private theorem euler_factor_norm_half {q p : ℕ} (χ : DirichletCharacter ℂ q) (hp : p.Prime) {s : ℂ}
    (hs : 1 ≤ s.re) : ‖χ p * (p : ℂ) ^ (-s)‖ ≤ (2 : ℝ)⁻¹ := by
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₀ : (0 : ℝ) < p := zero_lt_two.trans_le hp₂
  rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp₀, Complex.neg_re]
  calc
    _ ≤ 1 * (p : ℝ) ^ (-s.re) :=
      mul_le_mul_of_nonneg_right (χ.norm_le_one p) (Real.rpow_nonneg hp₀.le _)
    _ ≤ (p : ℝ)⁻¹ := by
      rw [one_mul, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hp₂) (neg_le_neg hs)
    _ ≤ _ := (inv_le_inv₀ hp₀ zero_lt_two).mpr hp₂

/-- At a prime `p`, the logarithmic derivative of the local Euler factor
has norm at most `log p` on `Re s ≥ 1`. The norm of the twisted power is
at most the norm of one minus that power. -/
public theorem norm_logDeriv_euler_factor_le {q p : ℕ} (χ : DirichletCharacter ℂ q) (hp : p.Prime)
    {s : ℂ} (hs : 1 ≤ s.re) : ‖logDeriv (fun z : ℂ ↦ 1 - χ p * (p : ℂ) ^ (-z)) s‖ ≤ Real.log p := by
  let z := χ p * (p : ℂ) ^ (-s)
  have hz : ‖z‖ ≤ (2 : ℝ)⁻¹ := euler_factor_norm_half χ hp hs
  have hlow := norm_sub_norm_le (1 : ℂ) z
  rw [norm_one] at hlow
  have hden : 0 < ‖1 - z‖ := by linarith only [hlow, hz]
  have hlog : ‖Complex.log (p : ℂ)‖ = Real.log p := by
    rw [← Complex.natCast_log, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le))]
  rw [logDeriv_apply, (euler_factor_hasDeriv χ hp s).deriv, norm_div, norm_mul, hlog]
  change ‖z‖ * Real.log p / ‖1 - z‖ ≤ Real.log p
  apply (div_le_iff₀ hden).mpr
  rw [mul_comm ‖z‖]
  exact
    mul_le_mul_of_nonneg_left (by linarith only [hlow, hz])
      (Real.log_nonneg (by exact_mod_cast hp.one_le))

/-- To the right of one, inducing a Dirichlet character from level `q` to a
multiple `n` adds the sum of the logarithmic derivatives of the finite
Euler factors. Differentiate the change-of-level identity on the open half-plane. -/
public theorem logDeriv_changeLevel {q n : ℕ} [NeZero q] [NeZero n] (hqn : q ∣ n)
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    logDeriv (χ.changeLevel hqn).LFunction s =
      logDeriv χ.LFunction s +
        ∑ p ∈ n.primeFactors, logDeriv (fun z : ℂ ↦ 1 - χ p * (p : ℂ) ^ (-z)) s := by
  let F (p : ℕ) (z : ℂ) := 1 - χ p * (p : ℂ) ^ (-z)
  have hne {z : ℂ} (hz : 1 < z.re) : z ≠ 1 := fun e ↦ by
    rw [e, Complex.one_re] at hz
    exact (lt_irrefl _ hz)
  have hEq :
    (χ.changeLevel hqn).LFunction =ᶠ[nhds s] fun z ↦
      χ.LFunction z * ∏ p ∈ n.primeFactors, F p z := by
    have hU : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hU.mem_nhds (show s ∈ {z : ℂ | 1 < z.re} from hs)] with z hz
    exact DirichletCharacter.LFunction_changeLevel hqn χ (Or.inr (hne hz))
  have hF (p : ℕ) (hp : p ∈ n.primeFactors) : DifferentiableAt ℂ (F p) s :=
    (euler_factor_hasDeriv χ (Nat.prime_of_mem_primeFactors hp) s).differentiableAt
  have hFn (p : ℕ) (hp : p ∈ n.primeFactors) : F p s ≠ 0 :=
    dirichletLFactor_ne_zero_of_re_pos χ (Nat.prime_of_mem_primeFactors hp) (zero_lt_one.trans hs)
  rw [(logDeriv_congr_nhds hEq).eq_of_nhds,
    logDeriv_fun_mul s (χ.LFunction_ne_zero_of_one_le_re (Or.inr (hne hs)) hs.le)
      (Finset.prod_ne_zero_iff.mpr hFn) (χ.differentiableAt_LFunction s (Or.inl (hne hs)))
      (DifferentiableAt.fun_finsetProd hF),
    logDeriv_fun_prod hFn hF]

/-- For a positive level `q` dividing a positive level `n`, the correction
to the Dirichlet logarithmic derivative on `Re s > 1` has norm at most
`log (n / q)`. Primes outside the level quotient contribute zero and
the logarithms of its distinct prime divisors sum to at most this budget. -/
public theorem norm_logDeriv_changeLevel_sub_le {q n : ℕ} [NeZero q] [NeZero n] (hqn : q ∣ n)
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    ‖logDeriv (χ.changeLevel hqn).LFunction s - logDeriv χ.LFunction s‖ ≤ Real.log (n / q : ℕ) := by
  rw [logDeriv_changeLevel hqn χ hs, add_sub_cancel_left]
  have hquot : n / q ≠ 0 :=
    Nat.ne_of_gt
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hqn)
        (Nat.pos_of_ne_zero (NeZero.ne q)))
  have hsub := Nat.primeFactors_mono (Nat.div_dvd_of_dvd hqn) (NeZero.ne n)
  have hvanish (p : ℕ) (hp : p ∈ n.primeFactors) (h : p ∉ (n / q).primeFactors) :
    logDeriv (fun z : ℂ ↦ 1 - χ p * (p : ℂ) ^ (-z)) s = 0 := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd : p ∣ (n / q) * q := (Nat.div_mul_cancel hqn).symm ▸ Nat.dvd_of_mem_primeFactors hp
    have hq : p ∣ q :=
      (hpp.dvd_mul.mp hd).resolve_left (fun hh ↦ h (Nat.mem_primeFactors.mpr ⟨hpp, hh, hquot⟩))
    have hz : χ (p : ZMod q) = 0 :=
      MulChar.map_nonunit χ ((ZMod.isUnit_prime_iff_not_dvd hpp).not.mpr (not_not_intro hq))
    simp only [hz, zero_mul, sub_zero, logDeriv_const, Pi.zero_apply]
  rw [← Finset.sum_subset hsub hvanish]
  exact
    (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun p hp ↦
            norm_logDeriv_euler_factor_le χ (Nat.prime_of_mem_primeFactors hp) hs.le).trans
        (Arithmetic.sum_log_primeFactors_le_log hquot))

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
