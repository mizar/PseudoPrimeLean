/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PseudoPrime.AnalyticNumberTheory.DirichletL.PrimeSupportComparison
import PseudoPrime.NumberTheory.DirichletCharacter

/-! # Transfer of conductor-dependent real-zero estimates at odd prime powers -/

namespace PseudoPrime.AnalyticNumberTheory.DirichletL

/-- An estimate for positive real zeros of primitive quadratic characters
at the base prime transfers to nonprincipal quadratic characters at every
positive power of that prime. Equality of the ordinary L-functions transfers
the zero, and exact conductor computation identifies the primitive level. -/
public theorem real_zero_le_of_prime_gap {p k : ℕ} {χ : DirichletCharacter ℂ (p ^ (k + 1))}
    (hp : p.Prime) (ho : Odd p) (hχ : χ.IsQuadratic) (hn : χ ≠ 1) {β B : ℝ} (hβ : 0 < β)
    (hprime :
      letI : NeZero p := ⟨hp.ne_zero⟩
      ∀ ψ : DirichletCharacter ℂ p,
        ψ.IsPrimitive →
          ψ.IsQuadratic → ∀ b : ℝ, 0 < b → DirichletCharacter.LFunction ψ (b : ℂ) = 0 → b ≤ B)
    (hz :
      letI : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      DirichletCharacter.LFunction χ (β : ℂ) = 0) :
    β ≤ B := by
  let : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hc := NumberTheory.quadratic_conductor_prime hp ho hχ hn
  let boundAt (d : ℕ) : Prop :=
    ∀ [NeZero d] (ψ : DirichletCharacter ℂ d),
      ψ.IsPrimitive →
        ψ.IsQuadratic → ∀ b : ℝ, 0 < b → DirichletCharacter.LFunction ψ (b : ℂ) = 0 → b ≤ B
  have hp' : boundAt p := by
    intro _
    exact hprime
  have ht : boundAt χ.conductor := by
    rw [hc]
    exact @hp'
  have hz' := (L_eq_primitive_quadratic_prime_power hp ho hχ hn (β : ℂ)).symm.trans hz
  exact
    ht (ψ := χ.primitiveCharacter) χ.primitiveCharacter_isPrimitive
      (NumberTheory.isQuadratic_primitiveCharacter χ hχ) β hβ hz'

/-- For any real constant, using the prime conductor in an inverse-root,
inverse-log-square distance bound improves the prime-square expression
by the factor `4 * sqrt p`. The hypothesis `1 < p` permits cancellation. -/
public theorem prime_square_gap_ratio {p C : ℝ} (hp : 1 < p) :
    C / (Real.sqrt p * Real.log p ^ 2) =
      (4 * Real.sqrt p) * (C / (Real.sqrt (p ^ 2) * Real.log (p ^ 2) ^ 2)) := by
  have hp0 := zero_lt_one.trans hp
  have hs := Real.sqrt_pos.2 hp0
  rw [Real.sqrt_sq hp0.le, Real.log_pow, Nat.cast_ofNat]
  have hden : p * (2 * Real.log p) ^ 2 = (4 * Real.sqrt p) * (Real.sqrt p * Real.log p ^ 2) := by
    rw [← mul_assoc, mul_assoc 4, ← sq, Real.sq_sqrt hp0.le]
    ring
  rw [hden, div_mul_eq_div_div_swap C (4 * Real.sqrt p),
    mul_div_cancel₀ _ (mul_pos (by norm_num only : (0 : ℝ) < 4) hs).ne']

/-- A primitive quadratic real-zero estimate with constant `C` at odd prime
level gives the same distance bound at every positive power of that prime.
For `C = 40` this is the conductor substitution used in Campbell's argument. -/
public theorem real_zero_gap_prime_power {p k : ℕ} {χ : DirichletCharacter ℂ (p ^ (k + 1))}
    (hp : p.Prime) (ho : Odd p) (hχ : χ.IsQuadratic) (hn : χ ≠ 1) {β C : ℝ} (hβ : 0 < β)
    (hprime :
      letI : NeZero p := ⟨hp.ne_zero⟩
      ∀ ψ : DirichletCharacter ℂ p,
        ψ.IsPrimitive →
          ψ.IsQuadratic →
          ∀ b : ℝ,
            0 < b →
              DirichletCharacter.LFunction ψ (b : ℂ) = 0 →
              b ≤ 1 - C / (Real.sqrt p * Real.log p ^ 2))
    (hz :
      letI : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      DirichletCharacter.LFunction χ (β : ℂ) = 0) :
    β ≤ 1 - C / (Real.sqrt p * Real.log p ^ 2) := by
  exact real_zero_le_of_prime_gap hp ho hχ hn hβ hprime hz

end PseudoPrime.AnalyticNumberTheory.DirichletL
