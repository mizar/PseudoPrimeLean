/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.NumberTheory.Heilbronn.DivisorPowerBounds

/-! # Symbolic double-exponential bounds for factorial coefficients -/

public section

namespace PseudoPrime.NumberTheory.Heilbronn

/-- Every natural factorial is at most 2^(r²). Bound r by 2^r before
raising to r; no factorial is evaluated. This controls the two factorials
in the explicit quotient-growth coefficient. -/
theorem factorial_le_two_pow_square (r : ℕ) : r.factorial ≤ 2 ^ (r * r) := by
  calc
    _ ≤ r ^ r := Nat.factorial_le_pow r
    _ ≤ (2 ^ r) ^ r := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := r)).le r
    _ = _ := (pow_mul 2 r r).symm

/-- Bound the factorial using the binary length of its argument. Since
`r < 2^(log2 r + 1)`, the elementary estimate `r! ≤ r^r` gives an exponent
`r (log2 r + 1)` instead of `r^2`. This sharper input reduces the exponent
in the quotient coefficient bound. -/
theorem factorial_le_two_pow_log (r : ℕ) : r.factorial ≤ 2 ^ (r * (Nat.log2 r + 1)) := by
  have hlog : r < 2 ^ (Nat.log2 r + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two r
  have hpow : r ^ r ≤ (2 ^ (Nat.log2 r + 1)) ^ r := Nat.pow_le_pow_left hlog.le r
  calc
    r.factorial ≤ r ^ r := Nat.factorial_le_pow r
    _ ≤ (2 ^ (Nat.log2 r + 1)) ^ r := hpow
    _ = 2 ^ ((Nat.log2 r + 1) * r) := by rw [← pow_mul]
    _ = 2 ^ (r * (Nat.log2 r + 1)) := by rw [Nat.mul_comm]

/-- Starting at `a` with a valid bound and `d ≤ 2*a`, propagate the coefficient
bound to every `r ≥ a`. The polynomial grows by at most four per step, as does
the power of two with exponent `2*r - d`. The three ranges use offsets 0, 1 and 2. -/
private theorem coefficient_quadratic_shift {a d r : ℕ} (hd : d ≤ 2 * a)
    (ha : 5 * a ^ 2 + 5 * a + 4 ≤ 2 ^ (2 * a - d)) (hr : a ≤ r) :
    5 * r ^ 2 + 5 * r + 4 ≤ 2 ^ (2 * r - d) := by
  induction r, hr using Nat.le_induction with
  | base => exact ha
  | succ n hn
    ih =>
    rw [Nat.mul_succ 2 n, Nat.sub_add_comm (hd.trans (Nat.mul_le_mul_left 2 hn)), pow_add]
    nlinarith only [ih, Nat.zero_le n]

/-- For r≥4, the polynomial 5r²+5r+4 is at most 4^r. Induct from four
and use that its next value is at most four times its current value.
This absorbs all polynomial factors in the quotient coefficient exponent. -/
theorem coefficient_quadratic_le_four_pow {r : ℕ} (hr : 4 ≤ r) : 5 * r ^ 2 + 5 * r + 4 ≤ 4 ^ r := by
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  exact coefficient_quadratic_shift (d := 0) (Nat.zero_le _) (by decide) hr

/-- For r≥4, the quotient-coefficient polynomial is at most 2^(2r-1).
Induct from four and use that the next polynomial value is at most four
times the current one. -/
theorem coefficient_quadratic_le_half_four_pow {r : ℕ} (hr : 4 ≤ r) :
    5 * r ^ 2 + 5 * r + 4 ≤ 2 ^ (2 * r - 1) := by
  exact coefficient_quadratic_shift (d := 1) (by decide) (by decide) hr

/-- For r≥7, the quotient-coefficient polynomial is at most 2^(2r-2).
Induct from seven and use the factor-four growth of the polynomial. -/
theorem coefficient_quadratic_le_quarter_four_pow {r : ℕ} (hr : 7 ≤ r) :
    5 * r ^ 2 + 5 * r + 4 ≤ 2 ^ (2 * r - 2) := by
  exact coefficient_quadratic_shift (d := 2) (by decide) (by decide) hr

/-- For r≥4, the explicit quotient coefficient Q_r is at most 2^(2^(4r)).
Keep the factorials and powers symbolic, bound factorials by powers of two,
and absorb the resulting quadratic in 2^(2r). This is the magnitude bound
needed for a concrete finite-fiber prime threshold. -/
theorem quotientPowerBoundConstant_le_double_exp {r : ℕ} (hr : 4 ≤ r) :
    quotientPowerBoundConstant r ≤ 2 ^ (2 ^ (4 * r)) := by
  have hf := factorial_le_two_pow_square r
  have hf2 := factorial_le_two_pow_square (2 * r)
  have hbase : (2 * r).factorial * 2 ^ (2 * r) ≤ 2 ^ (4 * r ^ 2 + 2 * r) := by
    calc
      _ ≤ 2 ^ ((2 * r) * (2 * r)) * 2 ^ (2 * r) := Nat.mul_le_mul_right _ hf2
      _ = _ := by
        rw [← pow_add]; congr 1; ring
  have hdiv : divisorPowerBoundConstant (2 * r) ≤ 2 ^ ((4 * r ^ 2 + 2 * r) * 2 ^ (2 * r)) := by
    have hexp : 2 ^ (2 * r - 1) ≤ 2 ^ (2 * r) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _)
    calc
      _ ≤ ((2 * r).factorial * 2 ^ (2 * r)) ^ (2 ^ (2 * r - 1)) :=
        divisorPowerBoundConstant_le_half (2 * r)
      _ ≤ (2 ^ (4 * r ^ 2 + 2 * r)) ^ (2 ^ (2 * r - 1)) := Nat.pow_le_pow_left hbase _
      _ = 2 ^ ((4 * r ^ 2 + 2 * r) * 2 ^ (2 * r - 1)) := by rw [pow_mul]
      _ ≤ 2 ^ ((4 * r ^ 2 + 2 * r) * 2 ^ (2 * r)) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left _ hexp)
  have h8 : (8 : ℕ) ^ r = 2 ^ (3 * r) := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num only, ← pow_mul]
  have hfront : 8 ^ r * (9 * r.factorial) ≤ 2 ^ (3 * r + 4 + r ^ 2) := by
    rw [h8]
    calc
      _ ≤ 2 ^ (3 * r) * (2 ^ 4 * 2 ^ (r * r)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (by norm_num only : 9 ≤ (2 : ℕ) ^ 4) hf)
      _ = _ := by
        rw [← pow_add, ← pow_add]; congr 1; ring
  have hQ :
    quotientPowerBoundConstant r ≤
      2 ^ ((3 * r + 4 + r ^ 2) + (4 * r ^ 2 + 2 * r) * 2 ^ (2 * r)) := by
    exact (Nat.mul_le_mul hfront hdiv).trans_eq (pow_add 2 _ _).symm
  have hquad : (3 * r + 4 + r ^ 2) + (4 * r ^ 2 + 2 * r) ≤ 2 ^ (2 * r) := by
    have h := coefficient_quadratic_le_four_pow hr
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num only, ← pow_mul] at h
    nlinarith only [h]
  have hT : 1 ≤ (2 : ℕ) ^ (2 * r) := Nat.one_le_pow _ _ (by decide)
  have hA := Nat.mul_le_mul_left (3 * r + 4 + r ^ 2) hT
  have hexp : (3 * r + 4 + r ^ 2) + (4 * r ^ 2 + 2 * r) * 2 ^ (2 * r) ≤ 2 ^ (4 * r) := by
    calc
      _ ≤ ((3 * r + 4 + r ^ 2) + (4 * r ^ 2 + 2 * r)) * 2 ^ (2 * r) := by nlinarith only [hA]
      _ ≤ 2 ^ (2 * r) * 2 ^ (2 * r) := Nat.mul_le_mul_right _ hquad
      _ = _ := by
        rw [← pow_add]; congr 1; ring
  exact hQ.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hexp)

/-- If the small-prime exponent is at most `2^e`, use binary lengths for both
factorials to bound the quotient coefficient. The first summand in the exponent
accounts for the prefactor and the second for the divisor bound. -/
private theorem quotient_log_factors {r e : ℕ} (he : divisorPowerBoundExponent (2 * r) ≤ 2 ^ e) :
    quotientPowerBoundConstant r ≤
      2 ^
        (3 * r + 4 + r * (Nat.log2 r + 1) + (2 * r * (Nat.log2 (2 * r) + 1) + 2 * r) * 2 ^ e) := by
  have hfront : 8 ^ r * (9 * r.factorial) ≤ 2 ^ (3 * r + 4 + r * (Nat.log2 r + 1)) := by
    rw [pow_add, pow_add, pow_mul, ← Nat.mul_assoc]
    exact
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by decide : 9 ≤ 2 ^ 4)) (factorial_le_two_pow_log r)
  rw [pow_add, pow_mul]
  apply Nat.mul_le_mul hfront
  rw [pow_add]
  exact
    (Nat.pow_le_pow_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos Nat.zero_lt_two))
          he).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (factorial_le_two_pow_log _)) _)

/-- If `A ≤ 2^e`, absorb `A` into one extra copy of `2^e` and use the binary length
of `P` to bound the sum. This keeps the divisor contribution symbolic. -/
private theorem absorb_binary_length {A e : ℕ} (h : A ≤ 2 ^ e) (P : ℕ) :
    A + P * 2 ^ e ≤ 2 ^ (e + 1 + Nat.log2 P) := by
  have hp : P + 1 ≤ 2 ^ (Nat.log2 P + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two P
  calc
    _ ≤ 2 ^ e + P * 2 ^ e := Nat.add_le_add_right h _
    _ = (P + 1) * 2 ^ e := by ring
    _ ≤ 2 ^ (Nat.log2 P + 1) * 2 ^ e := Nat.mul_le_mul_right _ hp
    _ = _ := by
      rw [← pow_add]; congr 1; ring

/-- For positive `r`, a bound of `2^e` on the prime count exponent and on
the quadratic majorant gives a double exponential bound. Bound the binary length
of `r` by `r` to absorb the prefactor for both the half and quarter ranges. -/
private theorem quotient_log_bound {r e : ℕ} (hr : 0 < r)
    (he : divisorPowerBoundExponent (2 * r) ≤ 2 ^ e) (hq : 5 * r ^ 2 + 5 * r + 4 ≤ 2 ^ e) :
    quotientPowerBoundConstant r ≤
      2 ^ (2 ^ (e + 1 + Nat.log2 (2 * r * (Nat.log2 (2 * r) + 1) + 2 * r))) := by
  have hlog : Nat.log2 r + 1 ≤ r := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_lt_self 2 hr.ne'
  have hfront : 3 * r + 4 + r * (Nat.log2 r + 1) ≤ 2 ^ e := by
    nlinarith only [Nat.mul_le_mul_left r hlog, hq, Nat.zero_le r]
  exact
    (quotient_log_factors he).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (absorb_binary_length hfront _))

/-- Bound the quotient coefficient using logarithmic factorial estimates and the
half-sized set of small prime factors. -/
theorem quotientPowerBoundConstant_le_double_exp_log {r : ℕ} (hr : 4 ≤ r) :
    quotientPowerBoundConstant r ≤
      2 ^ (2 ^ (2 * r + Nat.log2 (2 * r * (Nat.log2 (2 * r) + 1) + 2 * r))) := by
  have h :=
    quotient_log_bound ((by decide : 0 < 4).trans_le hr) (divisorPowerBoundExponent_le_half _)
      (coefficient_quadratic_le_half_four_pow hr)
  rw [Nat.sub_add_cancel ((by decide : 1 ≤ 2 * 4).trans (Nat.mul_le_mul_left 2 hr))] at h
  exact h

/-- For r≥7, retain the quarter-sized prime range in the divisor factor and
save one unit in the double-exponential exponent of the quotient coefficient. -/
theorem quotientConstant_le_double_exp_quarter {r : ℕ} (hr : 7 ≤ r) :
    quotientPowerBoundConstant r ≤
      2 ^ (2 ^ (2 * r - 1 + Nat.log2 (2 * r * (Nat.log2 (2 * r) + 1) + 2 * r))) := by
  have ht : 14 ≤ 2 * r := Nat.mul_le_mul_left 2 hr
  have he : divisorPowerBoundExponent (2 * r) ≤ 2 ^ (2 * r - 2) := by
    rw [divisorPowerBoundExponent, ite_eq_left ht]
  have h :=
    quotient_log_bound ((by decide : 0 < 7).trans_le hr) he
      (coefficient_quadratic_le_quarter_four_pow hr)
  rw [← Nat.sub_sub (2 * r) 1 1,
    Nat.sub_add_cancel (Nat.le_sub_of_add_le ((by decide : 1 + 1 ≤ 14).trans ht))] at h
  exact h

end PseudoPrime.NumberTheory.Heilbronn
