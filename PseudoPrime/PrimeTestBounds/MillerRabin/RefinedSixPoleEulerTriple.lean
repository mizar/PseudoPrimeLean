/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleEulerDerivatives

/-! # Three-character refined Euler prefix comparison -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For three characters whose real values sum to at least minus one at every
index and to three on the nonzero Mangoldt support of a finite prefix, four
times that prefix is bounded by the total refined Euler mass plus the three
signed Euler series. Nonnegative complementary terms and absolute convergence
justify retaining the full signed prefix. -/
theorem refined_six_euler_three_prefix {p q r : ℕ} (a : DirichletCharacter ℂ p)
    (b : DirichletCharacter ℂ q) (c : DirichletCharacter ℂ r) (s : Finset ℕ)
    (ht : ∀ n : ℕ, -1 ≤ (a n).re + (b n).re + (c n).re)
    (hp : ∀ n ∈ s, ArithmeticFunction.vonMangoldt n ≠ 0 → (a n).re + (b n).re + (c n).re = 3) :
    4 * (∑ n ∈ s, ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n) ≤
      ∑' n : ℕ,
        (ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n +
          ((a n).re * (ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n) +
            (b n).re * (ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n) +
            (c n).re * (ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n))) := by
  have hsA := refined_six_euler_signed_summable a
  have hsB := refined_six_euler_signed_summable b
  have hsC := refined_six_euler_signed_summable c
  have h :=
    (refined_six_euler_weight_summable.add ((hsA.add hsB).add hsC)).sum_le_tsum s
      (fun n _ ↦ by
        have hw : 0 ≤ ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n :=
          mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n))
            (refined_six_euler_weight_nonneg_all n)
        have hsign := mul_le_mul_of_nonneg_right (ht n) hw
        nlinarith only [hsign])
  have he :
    (∑ n ∈ s,
        (ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n +
          ((a n).re * (ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n) +
            (b n).re * (ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n) +
            (c n).re * (ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n)))) =
      4 * (∑ n ∈ s, ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hz : ArithmeticFunction.vonMangoldt n = 0
    · simp only [hz, zero_mul, add_zero, mul_zero]
    · have hsign :=
        congrArg (fun z : ℝ ↦ z * (ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n))
          (hp n hn hz)
      nlinarith only [hsign]
  rw [he] at h
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
