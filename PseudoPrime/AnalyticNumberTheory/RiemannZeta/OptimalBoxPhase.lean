/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.IntegerPhase
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBoxWeights

/-! # Integer phases at variable scaling depth -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For 0 ≤ j ≤ 19, the weight is 19! M^(19-j) / j!, where
M = 2^17 * 10^24. It clears denominators for both Taylor polynomials. -/
def boxPhaseWeight (j : ℕ) : ℤ :=
  ↑(boxNatWeight j)

/-- Numerators of the real and imaginary parts at -x/M, in Horner form
with step -x². Both use boxPhaseWeight 0 as denominator. -/
def boxNumerators (x : ℤ) : ℤ × ℤ :=
  let v := x * x
  (boxPhaseWeight 0 -
      v *
        (boxPhaseWeight 2 -
          v *
            (boxPhaseWeight 4 -
              v *
                (boxPhaseWeight 6 -
                  v *
                    (boxPhaseWeight 8 -
                      v *
                        (boxPhaseWeight 10 -
                          v *
                            (boxPhaseWeight 12 -
                              v *
                                (boxPhaseWeight 14 -
                                  v * (boxPhaseWeight 16 - v * (boxPhaseWeight 18))))))))),
    -x *
      (boxPhaseWeight 1 -
        v *
          (boxPhaseWeight 3 -
            v *
              (boxPhaseWeight 5 -
                v *
                  (boxPhaseWeight 7 -
                    v *
                      (boxPhaseWeight 9 -
                        v *
                          (boxPhaseWeight 11 -
                            v *
                              (boxPhaseWeight 13 -
                                v *
                                  (boxPhaseWeight 15 -
                                    v * (boxPhaseWeight 17 - v * (boxPhaseWeight 19)))))))))))

set_option maxHeartbeats 3000000 in
-- Expanding twenty factorials and both degree-19 polynomials exceeds the default budget.
/-- Expanding the finite sum and comparing polynomial coefficients
identifies the integer numerators with the degree-19 phase Taylor sum. -/
theorem box_numerators_eq (x : ℤ) :
    Analysis.gridPair (Nat.factorial 19 * (2 ^ 17 * 10 ^ 24) ^ 19) (boxNumerators x) =
      Analysis.rationalPhaseTaylor (-(x : ℚ) / (2 ^ 17 * 10 ^ 24)) 20 := by
  apply Prod.ext <;>
    simp only [Analysis.gridPair, boxNumerators, boxPhaseWeight, boxNatWeight,
      Analysis.rationalPhaseTaylor, Finset.sum_range_succ, Finset.sum_range_zero,
      Analysis.rationalComplexScale, Analysis.rationalComplexPow, Analysis.rationalComplexMul,
      Prod.fst_add, Prod.snd_add, mul_zero, zero_mul, zero_add, add_zero, zero_sub, Nat.factorial,
      Int.cast_natCast, Int.cast_mul, Int.cast_sub, Int.cast_neg] <;>
    norm_num only [Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow] <;>
    ring

/-- Given the numerator x of a negative phase -x/10^24, evaluate the
polynomial at -x/(2^m * 10^24) by multiplying x by 2^(17-m), then square m times.
The output coordinates are in units of 10^(-21). -/
def boxPhaseGrid (m : ℕ) (x : ℕ) : ℤ × ℤ :=
  Analysis.gridSquares (10 ^ 21)
    (Analysis.gridRescale (Nat.factorial 19 * (2 ^ 17 * 10 ^ 24) ^ 19) (10 ^ 21)
      (boxNumerators (↑(x * 2 ^ (17 - m)))))
    m

/-- For m ≤ 17 and any phase numerator x, the fast evaluator computes the
same rational approximation by the polynomial and rounding identities. -/
theorem box_phase_grid_eq (m : ℕ) (hm : m ≤ 17) (x : ℕ) :
    Analysis.gridPair (10 ^ 21) (boxPhaseGrid m x) =
      Analysis.rationalScaledPhase (10 ^ 21) (-(x : ℚ) / 10 ^ 24) 20 m := by
  rw [boxPhaseGrid, Analysis.grid_squares_eq (by decide), Analysis.grid_rescale_eq,
    box_numerators_eq, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Analysis.rationalScaledPhase, div_div]
  have h : (2 : ℚ) ^ 17 = 2 ^ (17 - m) * 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hm]
  rw [h, mul_assoc, ← neg_mul, mul_comm (-(x : ℚ)),
    mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num only : (2 : ℚ) ≠ 0)), mul_comm ((2 : ℚ) ^ m)]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
