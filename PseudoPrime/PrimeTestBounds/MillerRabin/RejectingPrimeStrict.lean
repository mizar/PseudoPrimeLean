/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime
public import PseudoPrime.NumberTheory.Transcendental.Lindemann.RealLog

/-! # Strict Miller–Rabin witness bounds at rational coefficients -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A nonzero rational multiple of the square of the logarithm of a natural
number at least two is different from every natural number. An equality would
give the transcendental logarithm a quadratic polynomial over the rationals. -/
public theorem rat_log_sq_ne_nat {n : ℕ} (hn : 2 ≤ n) {c : ℚ} (hc : c ≠ 0) (p : ℕ) :
    (c : ℝ) * Real.log n ^ 2 ≠ (p : ℝ) := by
  intro he
  let q : Polynomial ℚ := Polynomial.monomial 2 c - Polynomial.C (p : ℚ)
  have hq : q ≠ 0 := by
    intro hz
    have ht := congrArg (fun f : Polynomial ℚ ↦ f.coeff 2) hz
    exact
      hc
        (by
          simpa only [q, Polynomial.coeff_sub, Polynomial.coeff_monomial_same, Polynomial.coeff_C,
            Nat.reduceEqDiff, ite_false, sub_zero, Polynomial.coeff_zero] using ht)
  apply PseudoPrime.Transcendence.transcendental_log_nat hn
  refine ⟨q, hq, ?_⟩
  simp only [q, map_sub, Polynomial.aeval_monomial, Polynomial.aeval_C]
  change (c : ℝ) * Real.log n ^ 2 - ((p : ℚ) : ℝ) = 0
  rw [Rat.cast_natCast, he, sub_self]

/-- For a nonzero rational coefficient, a rejecting prime within the quadratic
logarithmic cutoff belongs to its strict interior. -/
public theorem HasRejectingPrime.exists_strict_rat {n : ℕ} (hn : 2 ≤ n) {c : ℚ} (hc : c ≠ 0)
    (h : HasRejectingPrime n ((c : ℝ) * Real.log n ^ 2)) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < (c : ℝ) * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  obtain ⟨p, hp, hcut, hreject⟩ := h
  exact ⟨p, hp, lt_of_le_of_ne hcut (rat_log_sq_ne_nat hn hc p).symm, hreject⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
