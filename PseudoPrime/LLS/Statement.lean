/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.GRH.Definition
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# Small-prime exclusion in Theorem 1.1 of Lamzouri, Li and Soundararajan

The proposition `llsTheorem11S2` states the bound for proper subgroups when no prime below
the cutoff divides the modulus. Its proof supplies the analytic hypotheses separately.
-/

@[expose] public section

namespace PseudoPrime.LLS

/--
The small-prime-exclusion branch of the original proper-subgroup statement.  The premise records
that every prime strictly below `(log q)²` does not divide `q`. The conclusion supplies a prime
at or below that cutoff whose residue is outside the image of the given subgroup in `ZMod q`.
It does not require the residue to be a unit: a prime divisor at the equality endpoint is allowed.
-/
def llsTheorem11S2 : Prop :=
  ∀ (q : ℕ) [NeZero q],
    3000 ≤ q →
      (∀ p : ℕ, p.Prime → (p : ℝ) < (Real.log q) ^ 2 → ¬p ∣ q) →
      ∀ H : Subgroup (ZMod q)ˣ,
        H ≠ ⊤ →
          ∃ ℓ : ℕ,
            ℓ.Prime ∧
              (ℓ : ℝ) ≤ (Real.log q) ^ 2 ∧ ¬∃ u : (ZMod q)ˣ, u ∈ H ∧ (u : ZMod q) = (ℓ : ZMod q)

end PseudoPrime.LLS
