/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import Mathlib.Data.Nat.PadicValNat
import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.MaxPowDiv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Miller–Rabin primality criterion challenges

This file states four primality criteria for Lake's comparator. They use the
base-nine logarithmic cutoff, the Gaussian-corrected cutoff, the quadratic cutoff with
coefficient `0.27006127589021`, and the quarter-square cutoff for `log n ≤ 679.09025`.
The comparator checks each criterion against the solution using the strong test below.
-/

@[expose] public section

namespace ComparatorChallenges.PrimeMillerRabinWitness

/-- The strong Miller–Rabin probable-prime condition for a natural input `n` and base `a`.
With `(s, d) = Nat.maxPowDvdDiv 2 (n - 1)`, it asserts that `a^d = 1` in `ZMod n`, or that
`a^(2^j * d) = -1` for some `j < s`. The proposition is defined for all natural inputs and
expresses the base test used by the prime-base criteria below. -/
def IsStrongMillerRabinProbablePrime (n a : ℕ) : Prop :=
  let (s, d) := Nat.maxPowDvdDiv 2 (n - 1)
  (a : ZMod n) ^ d = 1 ∨ ∃ j : ℕ, j < s ∧ (a : ZMod n) ^ (2 ^ j * d) = -1

/-- An odd natural number at most one is not prime. Oddness gives positivity, so the
input is one. This settles the small odd case before the Miller–Rabin criteria. -/
theorem not_prime_of_le_one_of_odd {n : ℕ} (hn : n ≤ 1) (ho : Odd n) : ¬n.Prime := by
  rw [Nat.le_antisymm hn ho.pos]
  exact Nat.not_prime_one

/-- An even natural number is prime exactly when it equals two. Use primality of two
and the parity characterization of primes to settle the even case. -/
theorem eq_two_iff_prime_of_even {n : ℕ} (he : Even n) : n = 2 ↔ n.Prime := by
  exact ⟨fun h ↦ h.symm ▸ Nat.prime_two, fun hp ↦ hp.even_iff.mp he⟩

/-- If a power with exponent `2^s * d` is one in a field, the initial power is one or
an earlier square root is minus one. Induction gives the two strong-test branches. -/
private theorem strong_of_pow_eq_one {F : Type*} [Field F] (x : F) (d s : ℕ)
    (h : x ^ (2 ^ s * d) = 1) : x ^ d = 1 ∨ ∃ j < s, x ^ (2 ^ j * d) = -1 := by
  induction s with
  | zero => exact Or.inl (by simpa only [pow_zero, one_mul] using h)
  | succ s ih =>
    rw [pow_succ', Nat.mul_assoc, Nat.mul_comm 2, pow_mul, pow_two] at h
    rcases mul_self_eq_one_iff.mp h with h1 | hneg
    · exact (ih h1).imp_right fun ⟨j, hj, hj'⟩ ↦ ⟨j, Nat.lt_succ_of_lt hj, hj'⟩
    · exact Or.inr ⟨s, Nat.lt_succ_self s, hneg⟩

/-- A prime modulus passes the strong test at any coprime base. Fermat's theorem
and descent through the repeated squares give the result used for bases below the prime. -/
theorem strongMillerRabin_of_prime_of_coprime {n a : ℕ} (hn : n.Prime) (hcop : Nat.Coprime n a) :
    IsStrongMillerRabinProbablePrime n a := by
  let _ : Fact n.Prime := ⟨hn⟩
  have hne : (a : ZMod n) ≠ 0 := fun h ↦
    hn.coprime_iff_not_dvd.mp hcop ((ZMod.natCast_eq_zero_iff a n).mp h)
  apply strong_of_pow_eq_one (a : ZMod n) (Nat.divMaxPow (n - 1) 2) (padicValNat 2 (n - 1))
  rw [Nat.mul_comm, Nat.divMaxPow_mul_pow_padicValNat]
  exact ZMod.pow_card_sub_one_eq_one hne

/-- A positive base below a prime modulus is coprime to it. Divisibility would force
the base to be at least the modulus, contradicting the bound used in the strong test. -/
theorem coprime_of_prime_of_pos_of_lt {n a : ℕ} (hn : n.Prime) (ha : 0 < a) (han : a < n) :
    Nat.Coprime n a := by exact hn.coprime_iff_not_dvd.mpr fun h ↦ han.not_ge (Nat.le_of_dvd ha h)

/-- Every prime passes the strong Miller–Rabin test at every base strictly between
zero and the prime. The range gives coprimality, so the prime acceptance theorem applies. -/
theorem strongMillerRabin_of_prime_of_lt {n a : ℕ} (hn : n.Prime) (ha : 0 < a) (han : a < n) :
    IsStrongMillerRabinProbablePrime n a := by
  exact strongMillerRabin_of_prime_of_coprime hn (coprime_of_prime_of_pos_of_lt hn ha han)

/-- An odd natural number `n > 1` is prime if and only if it passes the strong
Miller–Rabin test for every prime base at most `2 * (logb 9 n)^2`. The comparator checks this
base-nine cutoff against the solution. -/
theorem prime_millerRabin_log_nine_criterion {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    (∀ p : ℕ,
        p.Prime → (p : ℝ) ≤ (2 * ((Real.logb 9 n) ^ 2)) → IsStrongMillerRabinProbablePrime n p) ↔
      n.Prime := by
  sorry

/-- An odd natural number `n > 1` is prime exactly when it passes the strong Miller–Rabin test
for every prime base at most `max 2 (max (L^2 / 4) ((9090 / 33659) * L^2 -
(53 / 4) * L * exp (-(L / 11000)^2)))`, where `L = log n`.
The library proof joins the uniform Korselt triple ranges before combining
them with the nonuniform and small-input bounds. -/
theorem prime_millerRabin_027007_gaussian_criterion {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤
            (max 2
              (max ((1 / 4 : ℝ) * ((Real.log n) ^ 2))
                ((9090 / 33659 : ℝ) * ((Real.log n) ^ 2) -
                  (53 / 4 : ℝ) * (Real.log n) * (Real.exp (-((Real.log n) / 11000) ^ 2))))) →
          IsStrongMillerRabinProbablePrime n p) ↔
      n.Prime := by
  sorry

/-- An odd natural number `n > 1` is prime exactly
when it passes the strong Miller–Rabin test for every prime base up to
`max 2 (0.27006127589021 * (log n)^2)`. The solution combines the refined
global witness with the quarter-square bound for small inputs. -/
theorem prime_millerRabin_027006127589021_criterion {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (0.27006127589021 * Real.log n ^ 2) →
          IsStrongMillerRabinProbablePrime n p) ↔
      n.Prime := by
  sorry

/-- An odd input greater than one with
logarithm at most 679.09025 is prime exactly when it passes the strong test
for every prime base through the quarter-square cutoff or two. -/
theorem prime_millerRabin_025_L67909025_criterion {n : ℕ} (hn : 1 < n)
    (hln : Real.log n ≤ 679.09025) (ho : Odd n) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 ((1 / 4 : ℝ) * Real.log n ^ 2) → IsStrongMillerRabinProbablePrime n p) ↔
      n.Prime := by
  sorry

/-- For odd n greater than one, put L = log n. Primality is equivalent to
passing all prime bases through max 2 (L² max 0.16 (0.2713 − (2.888 / L) log (1 + L / 5.569))).
The solution applies the all-range library criterion with Dirichlet GRH. -/
theorem prime_millerRabin_fixedShort_criterion {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤
            max 2
              (Real.log n ^ 2 *
                max 0.16 (0.2713 - 2.888 / Real.log n * Real.log (1 + Real.log n / 5.569))) →
          IsStrongMillerRabinProbablePrime n p) ↔
      n.Prime := by
  sorry

end ComparatorChallenges.PrimeMillerRabinWitness
