/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.DirichletCharacter.Basic

/-! # Extra nonunit losses under triviality outside an ambient modulus -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- If a character is one at primes coprime to an ambient N through b, it is one
at any n<=b coprime to N with nonzero Mangoldt value. The character level q is independent.
Reduce to a positive prime power. This transfers restricted witness nonexistence. -/
theorem character_eq_one_of_ambient_mangoldt {q N n : ℕ} (χ : DirichletCharacter ℂ q) {b : ℝ}
    (hsmall : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ b → Nat.Coprime p N → χ p = 1) (hn : (n : ℝ) ≤ b)
    (hcop : Nat.Coprime n N) (hΛ : ArithmeticFunction.vonMangoldt n ≠ 0) : χ n = 1 := by
  obtain ⟨p, r, hp, hr, rfl⟩ :=
    (isPrimePow_nat_iff (n := n)).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
  have hpb : (p : ℝ) ≤ b := (show (p : ℝ) ≤ (p ^ r : ℕ) by exact_mod_cast Nat.le_pow hr).trans hn
  have hpc := hcop.of_dvd_left (dvd_pow_self p hr.ne')
  simp only [Nat.cast_pow, map_pow, hsmall p hp hpb hpc, one_pow]

end PseudoPrime.AnalyticNumberTheory.Arithmetic
