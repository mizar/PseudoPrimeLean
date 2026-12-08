/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleEulerPrefix1000

/-! # Finite Euler inputs at the next two uniform Korselt cutoffs -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Convert a checked lower sum on selected prime powers to a lower bound
on the full Euler prefix using nonnegativity outside those prime powers. -/
private theorem lower_of_atoms {X : ℕ} {P : ℚ} {t : Finset ℕ} (ht : t ⊆ Finset.Ioc 0 X)
    (hc : t ⊆ refinedEulerPrefixSet)
    (hsum : P ≤ ∑ k ∈ t, refinedEulerAtomLower k (refinedEulerData k)) :
    (P : ℝ) ≤ ∑ k ∈ Finset.Ioc 0 X, ArithmeticFunction.vonMangoldt k * refinedSixEulerWeight k := by
  have hs :=
    refined_euler_prefix_sound t refinedEulerData (fun n hn ↦ refined_euler_prefix_check n (hc hn))
  exact
    ((Rat.cast_le (K := ℝ)).mpr hsum).trans
      (hs.trans
        (Finset.sum_le_sum_of_subset_of_nonneg ht
          (fun n _ _ ↦
            mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n))
              (refined_six_euler_weight_nonneg_all n))))

/-- The certified Euler atoms through 46 supply the lower finite Euler sum. -/
public theorem uniform_euler_lower46 :
    (16792 / 10000 : ℝ) ≤
      ∑ n ∈ Finset.Ioc 0 46, ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n := by
  let t : Finset ℕ := {2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43}
  have h :=
    lower_of_atoms (X := 46) (P := 16792 / 10000) (t := t) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  simpa only [Rat.cast_ofNat, Rat.cast_div] using h

/-- The certified Euler atoms through 52 supply the lower finite Euler sum. -/
public theorem uniform_euler_lower52 :
    (17324 / 10000 : ℝ) ≤
      ∑ n ∈ Finset.Ioc 0 52, ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n := by
  let t : Finset ℕ :=
    {2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49}
  have h :=
    lower_of_atoms (X := 52) (P := 17324 / 10000) (t := t) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  simpa only [Rat.cast_ofNat, Rat.cast_div] using h

/-- The certified Euler atoms through 66 give the finite Euler lower bound. -/
public theorem uniform_euler_lower66 :
    (18258 / 10000 : ℝ) ≤
      ∑ n ∈ Finset.Ioc 0 66, ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n := by
  let t : Finset ℕ :=
    {2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27,
      29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64}
  have h :=
    lower_of_atoms (X := 66) (P := 18258 / 10000) (t := t) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  simpa only [Rat.cast_ofNat, Rat.cast_div] using h

/-- The certified Euler atoms through 72 give the finite Euler lower bound. -/
public theorem uniform_euler_lower72 :
    (18754 / 10000 : ℝ) ≤
      ∑ n ∈ Finset.Ioc 0 72, ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n := by
  let t : Finset ℕ :=
    {2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27,
      29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71}
  have h :=
    lower_of_atoms (X := 72) (P := 18754 / 10000) (t := t) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  simpa only [Rat.cast_ofNat, Rat.cast_div] using h

/-- The certified Euler atoms through 82 give the finite Euler lower bound. -/
public theorem uniform_euler_lower82 :
    (19257 / 10000 : ℝ) ≤
      ∑ n ∈ Finset.Ioc 0 82, ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n := by
  let t : Finset ℕ :=
    {2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27,
      29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73,
      79, 81}
  have h :=
    lower_of_atoms (X := 82) (P := 19257 / 10000) (t := t) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  simpa only [Rat.cast_ofNat, Rat.cast_div] using h

/-- The certified Euler atoms through 96 give the finite Euler lower bound. -/
public theorem uniform_euler_lower96 :
    (19654 / 10000 : ℝ) ≤
      ∑ n ∈ Finset.Ioc 0 96, ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n := by
  let t : Finset ℕ :=
    {2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27,
      29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73,
      79, 81, 83, 89}
  have h :=
    lower_of_atoms (X := 96) (P := 19654 / 10000) (t := t) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  simpa only [Rat.cast_ofNat, Rat.cast_div] using h

/-- The certified Euler atoms through 97 give the finite Euler lower bound. -/
public theorem uniform_euler_lower97 :
    (19829 / 10000 : ℝ) ≤
      ∑ n ∈ Finset.Ioc 0 97, ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n := by
  let t : Finset ℕ :=
    {2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27,
      29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73,
      79, 81, 83, 89, 97}
  have h :=
    lower_of_atoms (X := 97) (P := 19829 / 10000) (t := t) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  simpa only [Rat.cast_ofNat, Rat.cast_div] using h

/-- The certified Euler atoms through 136 give the finite Euler input. -/
public theorem uniform_euler_lower136 :
    (21019 / 10000 : ℝ) ≤
      ∑ n ∈ Finset.Ioc 0 136, ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n := by
  let t : Finset ℕ :=
    {2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29,
      31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73, 79, 81,
      83, 89, 97, 101, 103, 107, 109, 113, 121, 125, 127, 128, 131}
  have h :=
    lower_of_atoms (X := 136) (P := 21019 / 10000) (t := t) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  simpa only [Rat.cast_ofNat, Rat.cast_div] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
