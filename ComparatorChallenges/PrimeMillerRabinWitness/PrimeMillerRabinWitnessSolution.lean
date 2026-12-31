/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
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

/-- If an integer greater than one is below two to the power k, then
its natural logarithm is at most k times a rational upper bound for log 2.
Use the error bound in log_two_near_10 to round log 2 up to ten decimal places. -/
private theorem log_le_of_lt_two_pow {n k : ℕ} (hn : 1 < n) (hk : n < 2 ^ k) :
    Real.log n ≤ (k : ℝ) * 0.6931471807 := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  have hk' : (n : ℝ) ≤ 2 ^ k := by exact_mod_cast hk.le
  have h := Real.log_le_log hn' hk'
  rw [Real.log_pow] at h
  have htwo : Real.log 2 ≤ 0.6931471807 := by linarith only [(abs_le.mp Real.log_two_near_10).2]
  exact h.trans (mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg k))

/-- If n < 2^k, every base under the refined real cutoff lies under the integer cutoff.
Multiply by 10^9 before taking the natural quotient to preserve the rounded upper bound. -/
private theorem base_le_bit_cutoff {n k p : ℕ} (hn : 1 < n) (hk : n < 2 ^ k)
    (hp : (p : ℝ) ≤ 0.27006127589021 * Real.log n ^ 2) : p ≤ k * k * 129751754 / 10 ^ 9 := by
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn.le)
  have hs := pow_le_pow_left₀ hlog (log_le_of_lt_two_pow hn hk) 2
  have he : (p : ℝ) * 10 ^ 9 ≤ (k : ℝ) * k * 129751754 := by
    linarith only [hp, hs, sq_nonneg (k : ℝ)]
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (by exact_mod_cast he)

/-- Twice the power of two dominates the square of its exponent plus two.
At the induction step the slack in the doubled bound grows by (k - 1)^2. -/
private theorem bit_square_bound (k : ℕ) : (k : ℤ) ^ 2 + 2 ≤ 2 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.cast_succ, pow_succ (2 : ℤ)]
    linarith only [ih, sq_nonneg ((k : ℤ) - 1)]

/-- If the preceding power of two is below n, the integer cutoff is smaller
than n. The estimate uses only integer arithmetic, including the last division. -/
private theorem bit_bound_lt {n k : ℕ} (hk : 2 ^ (k - 1) < n) : k * k * 129751754 / 10 ^ 9 < n := by
  have hs : k * k + 2 ≤ 2 * 2 ^ k := by
    have h := bit_square_bound k
    rw [sq] at h
    exact_mod_cast h
  have he := Nat.pow_le_pow_right Nat.zero_lt_two (show k ≤ k - 1 + 1 from le_tsub_add)
  rw [pow_succ] at he
  exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by linarith only [hs, he, hk])

/-- Both branches of the integer cutoff lie below the modulus for odd n
greater than one when the preceding power of two is below n. -/
private theorem bit_cutoff_lt {n k : ℕ} (hn : 1 < n) (hk1 : 2 ^ (k - 1) < n) (ho : Odd n) :
    max 2 (k * k * 129751754 / 10 ^ 9) < n := by
  have h2 : 2 < n := lt_of_le_of_ne (show 2 ≤ n from hn) (ho.ne_two_of_dvd_nat dvd_rfl).symm
  exact max_lt h2 (bit_bound_lt hk1)

/-- For odd n with 2^(k-1) < n < 2^k, primality is equivalent
to passing every prime base up to max 2 (129751754*k^2/10^9) with natural division.
The refined logarithmic criterion supplies the forward direction. The bit-length
hypothesis keeps all tested bases below n for the prime acceptance direction. -/
theorem prime_millerRabin_criterion_of_lt_two_pow {n k : ℕ} (hk1 : 2 ^ (k - 1) < n) (hk : n < 2 ^ k)
    (ho : Odd n) :
    (∀ p : ℕ,
        p.Prime → p ≤ max 2 (k * k * 129751754 / 10 ^ 9) → IsStrongMillerRabinProbablePrime n p) ↔
      n.Prime := by
  have hn : 1 < n := Nat.one_le_two_pow.trans_lt hk1
  constructor
  · intro h
    apply (prime_millerRabin_027006127589021_criterion hn ho).mp
    intro p hp hb
    apply h p hp
    rcases le_max_iff.mp hb with h2 | hlog
    · exact le_max_of_le_left (by exact_mod_cast h2)
    · exact le_max_of_le_right (base_le_bit_cutoff hn hk hlog)
  · intro h p hp hb
    exact
      strongMillerRabin_of_prime_of_not_dvd h
        (Nat.not_dvd_of_pos_of_lt hp.pos (hb.trans_lt (bit_cutoff_lt hn hk1 ho)))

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
