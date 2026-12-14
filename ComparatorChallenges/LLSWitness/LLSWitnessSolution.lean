/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures
import PseudoPrime.AnalyticNumberTheory.GRH.EquivalentForms
import PseudoPrime.LLS.Part1FromThree
import PseudoPrime.LLS.CharacterPart2FromFive
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # LLS subgroup and character witness solutions -/

@[expose] public section

namespace ComparatorChallenges.LLSWitness

/-- Convert OAI’s theorem for primitive characters to the GRH formulation used by both
library witness bounds, including the character of modulus one. -/
private theorem grh : PseudoPrime.AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis :=
  PseudoPrime.AnalyticNumberTheory.GRH.oai_grh_iff_grh.mp
    OAI.NumberTheory.GRH.generalized_riemann_hypothesis

/-- The logarithmic weight of the distinct prime factors of a natural number. This finite sum
appears in the original LLS auxiliary term and is fixed as part of the challenge statement. -/
noncomputable def primeFactorLogSum (q : ℕ) : ℝ :=
  ∑ p ∈ q.primeFactors, Real.log p / (p - 1)

/-- The nonnegative auxiliary term in the original LLS bound, defined from the logarithm and
the prime-factor weight of the modulus. It determines the correction term below. -/
noncomputable def llsAuxiliaryTerm (q : ℕ) : ℝ :=
  max 0 (2 * Real.log (Real.log q) - 8 / 5 - primeFactorLogSum q)

/-- The original LLS nonnegative correction term for a natural modulus. Its squared sum with
the logarithm gives the subgroup witness cutoff in the first proposition. -/
noncomputable def llsCorrectionTerm (q : ℕ) : ℝ :=
  max 0
    (2 * Real.log (Real.log q) + 3 +
        2 * q.primeFactors.card * (Real.log (Real.log q)) ^ 2 / Real.log q -
      2 * llsAuxiliaryTerm q)

/-- For each modulus at least three and each proper subgroup of its unit group,
there is a prime not dividing the modulus whose unit residue is outside the subgroup and is at
most the original LLS cutoff. This is the extended S1 challenge. -/
def LLSSubgroupWitnessBound : Prop :=
  ∀ (q : ℕ) [NeZero q],
    3 ≤ q →
      ∀ H : Subgroup (ZMod q)ˣ,
        H ≠ ⊤ →
          ∃ p : ℕ,
            p.Prime ∧
              ¬p ∣ q ∧
              ∃ u : (ZMod q)ˣ,
                u ∉ H ∧
                  (u : ZMod q) = (p : ZMod q) ∧ (p : ℝ) ≤ (Real.log q + llsCorrectionTerm q) ^ 2

/-- A nonprincipal complex character at any modulus at least five has a prime with
value different from one at most the squared logarithm of the modulus. The value zero is allowed;
this proposition does not assert that the prime is coprime to the modulus. -/
def LLSCharacterWitnessBound : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ ≠ 1 → 5 ≤ q → ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ (Real.log q) ^ 2 ∧ χ p ≠ 1

/-- The extended subgroup witness bound follows from the library S1 theorem. -/
theorem lls_subgroup_witness_bound : LLSSubgroupWitnessBound := fun q _ hq H hH ↦
  PseudoPrime.LLS.llsTheorem11S1_from_three_of_grh grh q hq H hH

/-- The nonprincipal-character witness bound follows from the library S2 theorem. -/
theorem lls_character_witness_bound : LLSCharacterWitnessBound := fun q _ χ hne hq ↦
  PseudoPrime.LLS.exists_prime_not_one_le_log_sq_from_five (q := q) χ hne hq grh

end ComparatorChallenges.LLSWitness
