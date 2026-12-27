/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime
public import PseudoPrime.NumberTheory.Lindemann.RealLog

/-! # Strict Miller–Rabin witness bounds at rational coefficients -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A nonzero rational multiple of the square of the logarithm of a natural
number at least two differs from every natural number. Dividing an equality
by the coefficient would express the square as a rational number. -/
public theorem rat_log_sq_ne_nat {n : ℕ} (hn : 2 ≤ n) {c : ℚ} (hc : c ≠ 0) (p : ℕ) :
    (c : ℝ) * Real.log n ^ 2 ≠ (p : ℝ) := by
  intro he
  apply (NumberTheory.Lindemann.irrational_log_sq_nat hn).ne_rat ((p : ℚ) / c)
  rw [Rat.cast_div, Rat.cast_natCast, eq_div_iff (Rat.cast_ne_zero.mpr hc), mul_comm]
  exact he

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
