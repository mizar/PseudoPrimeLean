/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures
import PseudoPrime.AnalyticNumberTheory.GRH.EquivalentForms
import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortFinal
import PseudoPrime.PrimeTestBounds.MillerRabin.LogNineBridge
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStair679
import PseudoPrime.PrimeTestBounds.MillerRabin.Gaussian027007
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedGapClosure
import PseudoPrime.PrimeTest.MillerRabin.Decomposition
import PseudoPrime.PrimeTest.MillerRabin.Prime
public import Mathlib.Data.Nat.MaxPowDiv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Comparator solution: reproduce the challenge statements and use the library proof. -/

@[expose] public section

namespace ComparatorChallenges.PrimeMillerRabinWitness

/-- OAI's theorem gives GRH for every primitive Dirichlet character, including modulus one.
The equivalence identifies its trivial zeros with those used by all five library criteria. -/
private theorem grh : PseudoPrime.AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis :=
  PseudoPrime.AnalyticNumberTheory.GRH.oai_grh_iff_grh.mp
    OAI.NumberTheory.GRH.generalized_riemann_hypothesis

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

/-- A prime `n` passes the strong Miller–Rabin test for every base `a` with `¬ n ∣ a`.
Primality gives coprimality, so the library's prime acceptance theorem applies. -/
theorem strongMillerRabin_of_prime_of_not_dvd {n a : ℕ} (hn : n.Prime) (ha : ¬n ∣ a) :
    IsStrongMillerRabinProbablePrime n a := by
  have hcop : Nat.Coprime a n := (hn.coprime_iff_not_dvd.mpr ha).symm
  exact
    PseudoPrime.PrimeTest.strongMillerRabinWithBase_eq_true_iff_pass.mp
      (PseudoPrime.PrimeTest.strongMillerRabinWithBase_of_prime hn hcop)

/-- An odd natural number `n > 1` is prime if and only if it passes the strong
Miller–Rabin test for every prime base at most `2 * (logb 9 n)^2`. Apply the library's base-nine
criterion using OAI's proof of GRH. -/
theorem prime_millerRabin_log_nine_criterion {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    (∀ p : ℕ,
        p.Prime → (p : ℝ) ≤ (2 * ((Real.logb 9 n) ^ 2)) → IsStrongMillerRabinProbablePrime n p) ↔
      n.Prime := by
  exact PseudoPrime.PrimeTestBounds.MillerRabin.prime_millerRabin_log_nine_criterion grh hn ho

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
  exact
    PseudoPrime.PrimeTestBounds.MillerRabin.prime_millerRabin_027007_gaussian_criterion grh hn ho

/-- An odd natural number `n > 1` is prime exactly
when it passes the strong Miller–Rabin test for every prime base up to
`max 2 (0.27006127589021 * (log n)^2)`. Apply the refined library criterion
with GRH supplied by OAI. -/
theorem prime_millerRabin_027006127589021_criterion {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (0.27006127589021 * Real.log n ^ 2) →
          IsStrongMillerRabinProbablePrime n p) ↔
      n.Prime := by
  exact PseudoPrime.PrimeTestBounds.MillerRabin.refined_prime_criterion_27006127589021 grh hn ho

/-- An odd input greater than one with
logarithm at most 679.09025 is prime exactly when it passes the strong test
for every prime base through the quarter-square cutoff or two. The certified
UKT extension and the non-UKT bound give the composite direction. -/
theorem prime_millerRabin_025_L67909025_criterion {n : ℕ} (hn : 1 < n)
    (hln : Real.log n ≤ 679.09025) (ho : Odd n) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 ((1 / 4 : ℝ) * Real.log n ^ 2) → IsStrongMillerRabinProbablePrime n p) ↔
      n.Prime := by
  exact
    PseudoPrime.PrimeTestBounds.MillerRabin.prime_millerRabin_025_L67909025_criterion grh hn hln ho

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
  exact PseudoPrime.PrimeTestBounds.MillerRabin.fixedShort_criterion hn ho grh

end ComparatorChallenges.PrimeMillerRabinWitness
