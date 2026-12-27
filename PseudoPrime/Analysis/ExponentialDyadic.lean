/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Exponential enclosures for the K131 numerical bounds

The dyadic inclusion tactic in Lean 4.35 handles rational arithmetic. For an exponential
with argument in `[-16,16]`, first enclose the Taylor sum and remainder at one sixteenth
of the argument. Raising the enclosure to the sixteenth power restores the argument.
-/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The Taylor polynomial for the exponential at a rational argument `q`, with `n` terms.
Its rational value can be rounded outwards before evaluating a large expression. -/
def expPartial (q : ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, q ^ k / (k.factorial : ℚ)

/-- The rational remainder bound in `Real.exp_bound`, used for `|q| ≤ 1` and `0 < n`. -/
def expRemainder (q : ℚ) (n : ℕ) : ℚ :=
  |q| ^ n * ((n.succ : ℚ) / (n.factorial * n))

/-- On the unit interval the rational Taylor enclosure follows by casting the finite
sum and the remainder estimate to the reals. -/
private theorem exp_partial_bound {q : ℚ} (hq : |q| ≤ 1) {n : ℕ} (hn : 0 < n) :
    |Real.exp q - (expPartial q n : ℝ)| ≤ (expRemainder q n : ℝ) := by
  have h : |(q : ℝ)| ≤ 1 := by
    simpa only [Rat.cast_abs, Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hq
  simp only [expPartial, expRemainder, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_abs,
    Rat.cast_div, Rat.cast_natCast]
  exact Real.exp_bound h hn

/-- Enclose the exponential of `q` by rounding both rational bounds at precision `prec`.
For inputs outside the Taylor bound the interval is unbounded. -/
def expUnitBox (q : ℚ) (prec : ℕ) : Inclusion.Interval Dyadic :=
  if |q| ≤ 1 then
    let n := prec / 4 + 12
    let s := expPartial q n
    let e := expRemainder q n
    Inclusion.Interval.Icc (Inclusion.IntervalDyadicReal.rat (s - e) prec).lb
      (Inclusion.IntervalDyadicReal.rat (s + e) prec).ub
  else Inclusion.Interval.univ Dyadic

/-- The lower dyadic endpoint rounds down and the upper endpoint rounds up, so the
enclosure contains the exponential even when the rational bounds are not dyadic. -/
private theorem exp_unit_mem (q : ℚ) (prec : ℕ) : Real.exp q ∈ expUnitBox q prec := by
  rw [expUnitBox, Inclusion.IntervalDyadicReal.mem_iff_mem_map]
  split_ifs with hq
  · have h :=
      abs_sub_le_iff.mp (exp_partial_bound hq (Nat.add_pos_right (prec / 4) (by decide : 0 < 12)))
    apply
      Inclusion.Interval.mem_Icc_of_le
        (Inclusion.IntervalDyadicReal.mem_iff_mem_map.mp
          (Inclusion.IntervalDyadicReal.ratCast_mem _ _))
        _ _
        (Inclusion.IntervalDyadicReal.mem_iff_mem_map.mp
          (Inclusion.IntervalDyadicReal.ratCast_mem _ _))
    · rw [Rat.cast_sub]
      exact sub_le_comm.mp h.2
    · rw [Rat.cast_add]
      exact sub_le_iff_le_add'.mp h.1
  · exact Inclusion.Interval.mem_map_univ _ _

/-- Reduce a dyadic argument by a factor of sixteen, using extra bits for the final power. -/
def expPointBox (x : Dyadic) (prec : ℕ) : Inclusion.Interval Dyadic :=
  (expUnitBox (x.toRat / 16) (prec + 16)).pow 16

/-- Exponentiation of the reduced interval is valid by the exponential addition formula. -/
private theorem exp_point_mem (x : Dyadic) (prec : ℕ) : Real.exp x.toReal ∈ expPointBox x prec := by
  have h := Inclusion.IntervalDyadicReal.pow_mem 16 (exp_unit_mem (x.toRat / 16) (prec + 16))
  rw [← Real.exp_nat_mul, Rat.cast_div, Rat.cast_ofNat] at h
  norm_num only [Nat.cast_ofNat, mul_div_cancel₀, OfNat.ofNat_ne_zero] at h
  exact h

/-- Evaluate the exponential at the endpoints of a bounded interval. Unbounded intervals
are left unbounded because only finite K131 input intervals need an estimate. -/
def expBox (I : Inclusion.Interval Dyadic) (prec : ℕ) : Inclusion.Interval Dyadic :=
  match I.lb, I.ub with
  | some l, some u => Inclusion.Interval.Icc (expPointBox l prec).lb (expPointBox u prec).ub
  | _, _ => Inclusion.Interval.univ Dyadic

/-- Monotonicity extends the endpoint enclosures to the entire interval. Register this
rule so the numerical K131 certificates can use `dyadic_interval` on exponentials. -/
@[inclusion_op interval_dyadic_real]
theorem exp_box_mem {x : ℝ} {I : Inclusion.Interval Dyadic} (hx : x ∈ I) (prec : ℕ) :
    Real.exp x ∈ expBox I prec := by
  rw [Inclusion.IntervalDyadicReal.mem_iff_mem_map, Inclusion.Interval.mem_map_iff] at hx
  rw [Inclusion.IntervalDyadicReal.mem_iff_mem_map]
  rcases I with ⟨_ | l, _ | u⟩
  · exact Inclusion.Interval.mem_map_univ _ _
  · exact Inclusion.Interval.mem_map_univ _ _
  · exact Inclusion.Interval.mem_map_univ _ _
  · exact
      Inclusion.Interval.mem_Icc_of_le
        (Inclusion.IntervalDyadicReal.mem_iff_mem_map.mp (exp_point_mem l prec))
        (Real.exp_le_exp.mpr (hx.1 l rfl)) (Real.exp_le_exp.mpr (hx.2 u rfl))
        (Inclusion.IntervalDyadicReal.mem_iff_mem_map.mp (exp_point_mem u prec))

/-- A certified upper bound on the exponential of half of `a` bounds twice the
logarithm of `x` from below. Positivity of `x` follows from the same certificate. -/
theorem le_twice_log_of_exp {a x : ℝ} (h : Real.exp (a * 0.5) ≤ x) : a ≤ 2 * Real.log x := by
  have hl := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h)).mpr h
  linarith only [hl]

/-- For positive `x`, a lower bound on the exponential of half of `b` bounds twice
the logarithm of `x` from above. -/
theorem twice_log_le_of_exp {x b : ℝ} (hx : 0 < x) (h : x ≤ Real.exp (b * 0.5)) :
    2 * Real.log x ≤ b := by
  have hu := (Real.log_le_iff_le_exp hx).mpr h
  linarith only [hu]

/-- Apply the lower bound twice to certify a nested logarithm in the K131 tail boxes. -/
theorem le_log_twice_log_of_exp {c x : ℝ} (h : Real.exp (Real.exp c * 0.5) ≤ x) :
    c ≤ Real.log (2 * Real.log x) := by
  have hl := le_twice_log_of_exp h
  exact (Real.le_log_iff_exp_le ((Real.exp_pos c).trans_le hl)).mpr hl

end PseudoPrime.Analysis
