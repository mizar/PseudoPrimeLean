/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring

/-! # Casting rational moments to real sums -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Casting a list of rational node terms to reals commutes with its finite sum.
Input: a finite list of Gaussian/Gamma resolvent nodes and a moment order.
Claim: the real reflected moment is the cast of its exact rational counterpart.
Proof: induct on the list and cast each term with exact ring-hom identities.
Role: transfer the finite rational moment checks to the real exponential certificate. -/
theorem list_real_sum_eq_cast_rat_sum (l : List (ℚ × ℚ)) (n : ℕ) :
    (l.map (fun ab ↦ (ab.2 : ℝ) * (7 - (ab.1 : ℝ)) ^ n)).sum =
      ((l.map (fun ab ↦ ab.2 * ((7 : ℚ) - ab.1) ^ n)).sum : ℝ) := by
  induction l with
  | nil => norm_num only [List.map_nil, List.sum_nil, Rat.cast_zero]
  | cons ab l ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add]
    have hterm : (ab.2 : ℝ) * (7 - (ab.1 : ℝ)) ^ n = ((ab.2 * ((7 : ℚ) - ab.1) ^ n : ℚ) : ℝ) := by
      norm_num only [Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_ofNat]
    rw [hterm, ih]

end PseudoPrime.Analysis
