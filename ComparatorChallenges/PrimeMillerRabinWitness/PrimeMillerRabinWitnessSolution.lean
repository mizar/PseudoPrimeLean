/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures
import PseudoPrime.AnalyticNumberTheory.GRH.EquivalentForms
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedGapClosure
public import Mathlib.Data.Nat.MaxPowDiv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Miller–Rabin primality criterion with GRH supplied by OAI -/

@[expose] public section

namespace ComparatorChallenges.PrimeMillerRabinWitness

/-- OAI's theorem gives GRH for every primitive Dirichlet character, including modulus one.
The equivalence identifies its trivial zeros with those used by the library criterion. -/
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

end ComparatorChallenges.PrimeMillerRabinWitness
