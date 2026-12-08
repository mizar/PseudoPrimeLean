/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Proper passing subgroups at a small divisor -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Every passing base has a unit image in the chosen proper subgroup. -/
def ProperPassSubgroup (n m : ℕ) : Prop :=
  ∃ H : Subgroup (ZMod m)ˣ,
    H ≠ ⊤ ∧
      ∀ a : ℕ,
        PrimeTest.StrongMillerRabinPass n (a : ZMod n) →
          ∃ u : (ZMod m)ˣ, u ∈ H ∧ (u : ZMod m) = (a : ZMod m)

/-- The input has a positive divisor at logarithm at most half the input
logarithm, with a proper subgroup containing the passing images. -/
def HalfLogPassData (n : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ∣ n ∧ Real.log m ≤ Real.log n / 2 ∧ ProperPassSubgroup n m

end PseudoPrime.PrimeTestBounds.MillerRabin
