/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Weighted von Mangoldt sums

Generic finite weighted sums built from the von Mangoldt function and Dirichlet characters,
together with the elementary reindexing and estimation lemmas for finite sums over prime powers
that these weighted sums reduce to.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- The logarithmically weighted von Mangoldt summand `Λ(n) log(x / n)`. -/
noncomputable def logWeightedMangoldtTerm (x : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * Real.log (x / n)

/-- Sum `Λ(n) log(x/n)` over positive natural indices through `⌊x⌋₊`.
This finite real sum is the arithmetic side of the logarithmic explicit formula. -/
noncomputable def logWeightedMangoldtSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, logWeightedMangoldtTerm x n

/-- The reciprocal weight `Λ(n) / n * (1 - n / x)`. -/
noncomputable def reciprocalWeightedMangoldtTerm (x : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n / n * (1 - n / x)

/-- Sum `Λ(n)/n * (1 - n/x)` over positive natural indices through `⌊x⌋₊`.
This finite real sum is the arithmetic side of the reciprocal explicit formula. -/
noncomputable def reciprocalWeightedMangoldtSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, reciprocalWeightedMangoldtTerm x n

/-- The complex logarithmically weighted von Mangoldt summand attached to a character. -/
noncomputable def characterLogWeightedTerm {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ℂ :=
  (logWeightedMangoldtTerm x n : ℂ) * χ n

/-- The finite character sum `Σ_{0 < n ≤ x} Λ(n) * log(x/n) * χ(n)`. -/
noncomputable def characterLogWeightedSum {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, characterLogWeightedTerm x χ n

/-- The complex reciprocal weighted Mangoldt summand attached to a character. -/
noncomputable def characterReciprocalWeightedTerm {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q)
    (n : ℕ) : ℂ :=
  (reciprocalWeightedMangoldtTerm x n : ℂ) * χ n

/-- The finite character sum `Σ_{0 < n ≤ x} Λ(n)/n * (1 - n/x) * χ(n)`. -/
noncomputable def characterReciprocalWeightedSum {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, characterReciprocalWeightedTerm x χ n

/-- Outside the prime powers, the logarithmically weighted summand vanishes. -/
theorem logMangoldtTerm_eq_zero_of_not_primePow {x : ℝ} {n : ℕ} (hn : ¬IsPrimePow n) :
    logWeightedMangoldtTerm x n = 0 := by
  rw [logWeightedMangoldtTerm, ArithmeticFunction.vonMangoldt_apply]
  simp only [hn, ↓reduceIte, zero_mul]

/-- On a nontrivial power of a prime, the logarithmic summand has an explicit affine form. -/
theorem logWeightedMangoldtTerm_prime_pow {x : ℝ} {p k : ℕ} (hx : x ≠ 0) (hp : p.Prime)
    (hk : k ≠ 0) :
    logWeightedMangoldtTerm x (p ^ k) = Real.log p * (Real.log x - k * Real.log p) := by
  have hpk0 : ((p ^ k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast pow_ne_zero k hp.ne_zero
  rw [logWeightedMangoldtTerm, ArithmeticFunction.vonMangoldt_apply_pow hk,
    ArithmeticFunction.vonMangoldt_apply_prime hp, Real.log_div hx hpk0, Nat.cast_pow, Real.log_pow]

end PseudoPrime.AnalyticNumberTheory.Arithmetic
