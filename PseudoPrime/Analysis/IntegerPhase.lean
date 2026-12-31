/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.GridSquares

/-! # Integer evaluation of a range-reduced complex phase -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- For 0 ≤ j ≤ 19, the weight is 19! M^(19-j) / j!, where
M = 2^14 * 10^24. It clears denominators for both Taylor polynomials. -/
def phaseWeight (j : ℕ) : ℤ :=
  ↑(Nat.factorial 19 / Nat.factorial j * (2 ^ 14 * 10 ^ 24) ^ (19 - j) : ℕ)

/-- Numerators of the real and imaginary parts at -x/M, in Horner form
with step -x². Both use phaseWeight 0 as denominator. -/
def phaseNumerators (x : ℤ) : ℤ × ℤ :=
  let v := x * x
  (phaseWeight 0 -
      v *
        (phaseWeight 2 -
          v *
            (phaseWeight 4 -
              v *
                (phaseWeight 6 -
                  v *
                    (phaseWeight 8 -
                      v *
                        (phaseWeight 10 -
                          v *
                            (phaseWeight 12 -
                              v *
                                (phaseWeight 14 -
                                  v * (phaseWeight 16 - v * (phaseWeight 18))))))))),
    -x *
      (phaseWeight 1 -
        v *
          (phaseWeight 3 -
            v *
              (phaseWeight 5 -
                v *
                  (phaseWeight 7 -
                    v *
                      (phaseWeight 9 -
                        v *
                          (phaseWeight 11 -
                            v *
                              (phaseWeight 13 -
                                v *
                                  (phaseWeight 15 -
                                    v * (phaseWeight 17 - v * (phaseWeight 19)))))))))))

set_option maxHeartbeats 3000000 in
-- Expanding twenty factorials and both degree-19 polynomials exceeds the default budget.
/-- Expanding the finite sum and comparing polynomial coefficients
identifies the integer numerators with the degree-19 phase Taylor sum. -/
theorem phase_numerators_eq (x : ℤ) :
    gridPair (Nat.factorial 19 * (2 ^ 14 * 10 ^ 24) ^ 19) (phaseNumerators x) =
      rationalPhaseTaylor (-(x : ℚ) / (2 ^ 14 * 10 ^ 24)) 20 := by
  apply Prod.ext <;>
    simp only [gridPair, phaseNumerators, phaseWeight, rationalPhaseTaylor, Finset.sum_range_succ,
      Finset.sum_range_zero, rationalComplexScale, rationalComplexPow, rationalComplexMul,
      Prod.fst_add, Prod.snd_add, mul_zero, zero_mul, zero_add, add_zero, zero_sub, Nat.factorial,
      Int.cast_natCast, Int.cast_mul, Int.cast_sub, Int.cast_neg] <;>
    norm_num only [Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow] <;>
    ring

/-- Given the numerator x of a negative phase -x/10^24, evaluate the
twenty-term polynomial at the reduced angle, then square fourteen times.
The output coordinates are in units of 10^(-21). -/
def phaseGrid (x : ℕ) : ℤ × ℤ :=
  gridSquares (10 ^ 21)
    (gridRescale (Nat.factorial 19 * (2 ^ 14 * 10 ^ 24) ^ 19) (10 ^ 21) (phaseNumerators x)) 14

/-- At every integer phase numerator x, the fast evaluator computes the
same rational approximation by the polynomial and rounding identities. -/
theorem phase_grid_eq (x : ℕ) :
    gridPair (10 ^ 21) (phaseGrid x) =
      rationalScaledPhase (10 ^ 21) (-(x : ℚ) / 10 ^ 24) 20 14 := by
  rw [phaseGrid, grid_squares_eq (by decide), grid_rescale_eq, phase_numerators_eq,
    Int.cast_natCast, rationalScaledPhase, div_div, mul_comm ((10 : ℚ) ^ 24)]

end PseudoPrime.Analysis
