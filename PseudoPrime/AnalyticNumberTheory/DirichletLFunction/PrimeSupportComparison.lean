/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.ConductorPrimeSupport

/-! # Correction-free comparison with the primitive Dirichlet L-function -/

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

/-- If the level and conductor have the same prime divisors, each Euler
factor in the change-of-level formula equals one. The nonprincipal hypothesis
allows evaluation at every complex argument, including one. -/
public theorem L_eq_primitive_of_primeSupport {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hn : χ ≠ 1) (hS : Arithmetic.ConductorPrimeSupport χ) (s : ℂ) :
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    DirichletCharacter.LFunction χ s = DirichletCharacter.LFunction χ.primitiveCharacter s := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hp : χ.primitiveCharacter ≠ 1 := by
    intro h
    apply hn
    rw [← DirichletCharacter.changeLevel_primitiveCharacter χ]
    exact (DirichletCharacter.changeLevel_eq_one_iff χ.conductor_dvd_level).mpr h
  have he :=
    DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter (s := s)
      (Or.inl hp)
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at he
  have hprod : ∏ r ∈ q.primeFactors, (1 - χ.primitiveCharacter r * (r : ℂ) ^ (-s)) = 1 := by
    apply Finset.prod_eq_one
    intro r hr
    obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
    have hnc := Nat.Prime.not_coprime_iff_dvd.mpr ⟨r, hrp, dvd_rfl, hS r hrp hrd⟩
    have hz :=
      (DirichletCharacter.apply_eq_zero_iff χ.primitiveCharacter (r : ℤ)).mpr
        (by simpa only [Nat.isCoprime_iff_coprime] using hnc)
    rw [Int.cast_natCast] at hz
    rw [hz, zero_mul, sub_zero]
  rw [he, hprod, mul_one]

/-- A nonprincipal quadratic character of odd prime-power level has the same
ordinary L-function as its primitive character, whose conductor is the base prime. -/
public theorem L_eq_primitive_quadratic_prime_power {p k : ℕ}
    {χ : DirichletCharacter ℂ (p ^ (k + 1))} (hp : p.Prime) (ho : Odd p) (hχ : χ.IsQuadratic)
    (hn : χ ≠ 1) (s : ℂ) :
    letI : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    DirichletCharacter.LFunction χ s = DirichletCharacter.LFunction χ.primitiveCharacter s := by
  let : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact
    L_eq_primitive_of_primeSupport hn (Arithmetic.primeSupport_quadratic_prime_power hp ho hχ hn) s

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
