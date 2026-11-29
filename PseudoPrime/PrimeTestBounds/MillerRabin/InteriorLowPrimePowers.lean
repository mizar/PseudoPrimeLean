/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorLowAbel

/-! # The prime powers in the low Abel interval -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The Mangoldt value at 4 in the finite expansion. -/
private theorem mangoldt_4 : ArithmeticFunction.vonMangoldt 4 = Real.log (2 : ℝ) := by
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ArithmeticFunction.vonMangoldt_apply_pow (by decide),
    ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 2)]
  rw [Nat.cast_ofNat]

/-- The Mangoldt value at 6 in the finite expansion. -/
private theorem mangoldt_6 : ArithmeticFunction.vonMangoldt 6 = 0 := by
  exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (by decide +kernel)

/-- The Mangoldt value at 8 in the finite expansion. -/
private theorem mangoldt_8 : ArithmeticFunction.vonMangoldt 8 = Real.log (2 : ℝ) := by
  rw [show (8 : ℕ) = 2 ^ 3 by decide, ArithmeticFunction.vonMangoldt_apply_pow (by decide),
    ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 2)]
  rw [Nat.cast_ofNat]

/-- The Mangoldt value at 9 in the finite expansion. -/
private theorem mangoldt_9 : ArithmeticFunction.vonMangoldt 9 = Real.log (3 : ℝ) := by
  rw [show (9 : ℕ) = 3 ^ 2 by decide, ArithmeticFunction.vonMangoldt_apply_pow (by decide),
    ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 3)]
  rw [Nat.cast_ofNat]

/-- The Mangoldt value at 10 in the finite expansion. -/
private theorem mangoldt_10 : ArithmeticFunction.vonMangoldt 10 = 0 := by
  exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (by decide +kernel)

/-- The Mangoldt value at 12 in the finite expansion. -/
private theorem mangoldt_12 : ArithmeticFunction.vonMangoldt 12 = 0 := by
  exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (by decide +kernel)

/-- The Mangoldt value at 14 in the finite expansion. -/
private theorem mangoldt_14 : ArithmeticFunction.vonMangoldt 14 = 0 := by
  exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (by decide +kernel)

/-- The Mangoldt value at 15 in the finite expansion. -/
private theorem mangoldt_15 : ArithmeticFunction.vonMangoldt 15 = 0 := by
  exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (by decide +kernel)

/-- The Mangoldt value at 16 in the finite expansion. -/
private theorem mangoldt_16 : ArithmeticFunction.vonMangoldt 16 = Real.log (2 : ℝ) := by
  rw [show (16 : ℕ) = 2 ^ 4 by decide, ArithmeticFunction.vonMangoldt_apply_pow (by decide),
    ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 2)]
  rw [Nat.cast_ofNat]

/-- For any weight, the Mangoldt sum through 17 consists of the eleven prime
powers in the interval. The final term will cancel against the Abel boundary. -/
public theorem interior_mangoldt_sum (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Ioc (1 : ℕ) 17, f n * ArithmeticFunction.vonMangoldt n) =
      f 2 * Real.log 2 + f 3 * Real.log 3 + f 4 * Real.log 2 + f 5 * Real.log 5 + f 7 * Real.log 7 +
        f 8 * Real.log 2 +
        f 9 * Real.log 3 +
        f 11 * Real.log 11 +
        f 13 * Real.log 13 +
        f 16 * Real.log 2 +
        f 17 * Real.log 17 := by
  have hs : Finset.Ioc (1 : ℕ) 17 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17} := by
    decide
  rw [hs]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, mul_zero, zero_add,
    ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 2),
    ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 3), mangoldt_4,
    ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 5), mangoldt_6,
    ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 7), mangoldt_8, mangoldt_9,
    mangoldt_10, ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 11), mangoldt_12,
    ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 13), mangoldt_14, mangoldt_15,
    mangoldt_16, ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 17),
    Nat.cast_ofNat]
  ring

/-- Subtracting the upper boundary from the Mangoldt sum leaves the ten
prime powers below 17. The weight at the endpoint cancels exactly. -/
public theorem interior_low_boundary_sub (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Ioc (1 : ℕ) 17, f n * ArithmeticFunction.vonMangoldt n) -
        f 17 * Chebyshev.psi 17 =
      (f 2 - f 17) * Real.log 2 + (f 3 - f 17) * Real.log 3 + (f 4 - f 17) * Real.log 2 +
        (f 5 - f 17) * Real.log 5 +
        (f 7 - f 17) * Real.log 7 +
        (f 8 - f 17) * Real.log 2 +
        (f 9 - f 17) * Real.log 3 +
        (f 11 - f 17) * Real.log 11 +
        (f 13 - f 17) * Real.log 13 +
        (f 16 - f 17) * Real.log 2 := by
  have hfloor : ⌊(17 : ℝ)⌋₊ = 17 := by norm_num only [Nat.floor_ofNat]
  have hs : Finset.Ioc (0 : ℕ) 17 = insert 1 (Finset.Ioc 1 17) := by decide
  have hpsi :
    Chebyshev.psi 17 =
      ∑ n ∈ Finset.Ioc (1 : ℕ) 17, (fun _ : ℕ ↦ (1 : ℝ)) n * ArithmeticFunction.vonMangoldt n := by
    rw [Chebyshev.psi, hfloor, hs, Finset.sum_insert (by decide)]
    simp only [ArithmeticFunction.vonMangoldt_apply_one, zero_add, one_mul]
  rw [hpsi, interior_mangoldt_sum f, interior_mangoldt_sum (fun _ ↦ 1)]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
