/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevFiveTerm
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevBounds
import Mathlib.Algebra.Order.Floor.Semifield

/-! # Extending linear Chebyshev bounds -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- On a closed interval, an upper bound for `psi` at the right endpoint implies a linear
bound throughout the interval if it fits the linear budget at the left endpoint. This lets
finite certificates cover many arguments with one endpoint check. -/
theorem psi_le_linear_on_interval {C a b x : ℝ} (hC : 0 ≤ C) (ha : a ≤ x) (hb : x ≤ b)
    (hpoint : Chebyshev.psi b ≤ C * a) : Chebyshev.psi x ≤ C * x := by
  exact (Chebyshev.psi_mono hb).trans (hpoint.trans (mul_le_mul_of_nonneg_left ha hC))

/-- A bound at an integer endpoint controls the cell ending just before the next integer.
The Chebyshev function is constant between consecutive integers, so one endpoint
certificate proves the linear bound throughout this half-open interval. -/
theorem psi_le_linear_on_nat_cell {C x : ℝ} {a b : ℕ} (hC : 0 ≤ C) (ha : (a : ℝ) ≤ x)
    (hb : x < (b : ℝ) + 1) (hpoint : Chebyshev.psi b ≤ C * a) : Chebyshev.psi x ≤ C * x := by
  have hf : Nat.floor x ≤ b := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.floor_lt' (Nat.succ_ne_zero b)).mpr
    simpa only [Nat.cast_succ] using hb
  rw [Chebyshev.psi_eq_psi_coe_floor]
  exact
    (Chebyshev.psi_mono (Nat.cast_le.mpr hf)).trans (hpoint.trans (mul_le_mul_of_nonneg_left ha hC))

/-- Above the prefix cutoff the natural floor strictly decreases under division by six.
This is the induction measure for the real-variable estimate. -/
private theorem floor_sixth_lt {x : ℝ} (hx : 30 ≤ x) : ⌊x / 6⌋₊ < ⌊x⌋₊ := by
  rw [Nat.floor_div_ofNat]
  exact Nat.div_lt_self (Nat.floor_pos.mpr (by linarith only [hx])) (by decide)

/-- A linear estimate on `[0,Y]` extends to every nonnegative real argument when
the five-term increment fits the budget beyond `Y ≥ 30`. Induct on the floor,
applying the induction hypothesis at `x / 6` without rounding the linear term. -/
theorem psi_le_linear_of_prefix {C Y : ℝ} (hY : 30 ≤ Y)
    (hprefix : ∀ x : ℝ, 0 ≤ x → x ≤ Y → Chebyshev.psi x ≤ C * x)
    (htail : ∀ x : ℝ, Y < x → chebyshevSlope * x + 5 * Real.log x - 7 + C * (x / 6) ≤ C * x) :
    ∀ x : ℝ, 0 ≤ x → Chebyshev.psi x ≤ C * x := by
  intro x
  induction x using (measure (fun t : ℝ ↦ ⌊t⌋₊)).wf.induction with
  | h x ih =>
    intro hx
    rcases le_or_gt x Y with h | h
    · exact hprefix x hx h
    · have h30 := hY.trans h.le
      have hpsi := ih (x / 6) (floor_sixth_lt h30) (div_nonneg hx (by norm_num only))
      exact
        (sub_le_iff_le_add.mp (psi_diff_upper_fiveTerm h30)).trans
          ((add_le_add_right hpsi _).trans (htail x h))

/-- Split the endpoint at `2^13` and certify the remaining logarithm by a rational
interval. The resulting upper bound controls the tangent used beyond the prefix. -/
private theorem log_11723_le : Real.log (11723 : ℝ) ≤ 946 / 100 := by
  have hcheck : Analysis.rationalLogIntervalCheck (11723 / 8192) 2 16 0 (36 / 100) = true := by
    decide +kernel
  have hrat := (Analysis.rationalLogIntervalCheck_sound hcheck).2
  have heq : (11723 : ℝ) = 2 ^ (13 : ℕ) * (11723 / 8192) := by norm_num only
  rw [heq, Real.log_mul (by norm_num only) (by norm_num only), Real.log_pow]
  norm_num only [Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero] at hrat ⊢
  linarith only [hrat, Real.log_two_lt_d9]

/-- A bound for `psi` up to 11723 extends to all nonnegative arguments with coefficient 111/100.
The five-term increment and a tangent logarithm estimate control the tail. -/
theorem psi_le_111_of_prefix
    (hprefix : ∀ x : ℝ, 0 ≤ x → x ≤ 11723 → Chebyshev.psi x ≤ (111 / 100 : ℝ) * x) :
    ∀ x : ℝ, 0 ≤ x → Chebyshev.psi x ≤ (111 / 100 : ℝ) * x := by
  apply psi_le_linear_of_prefix (by norm_num only) hprefix
  intro x hx
  have hx0 : 0 < x := by linarith only [hx]
  have ht := Analysis.log_le_log_add_sub_div (a := (11723 : ℝ)) (y := x) (by norm_num only) hx0
  have hm := mul_le_mul_of_nonneg_right chebyshevSlope_bounds.2 hx0.le
  linarith only [ht, log_11723_le, hm, hx]

/-- Integer endpoint certificates covering every integer from one through 11723 imply the
global `111/100` bound for `psi`. Each cell retains its own endpoint inequality; the real
prefix follows from the floor identity and the tail from the five-term estimate. -/
theorem psi_le_111_of_nat_cells
    (hcells :
      ∀ n : ℕ,
        1 ≤ n → n ≤ 11723 → ∃ a b : ℕ, a ≤ n ∧ n ≤ b ∧ Chebyshev.psi b ≤ (111 / 100 : ℝ) * a) :
    ∀ x : ℝ, 0 ≤ x → Chebyshev.psi x ≤ (111 / 100 : ℝ) * x := by
  apply psi_le_111_of_prefix
  intro x hx hxY
  by_cases hsmall : x < 1
  · rw [Chebyshev.psi_eq_zero_of_lt_two (by linarith only [hsmall])]
    exact mul_nonneg (by norm_num only) hx
  · have hx1 : 1 ≤ x := le_of_not_gt hsmall
    have hn1 : 1 ≤ Nat.floor x := Nat.floor_pos.mpr hx1
    have hnY : Nat.floor x ≤ 11723 := Nat.floor_le_of_le hxY
    obtain ⟨a, b, ha, hb, hpoint⟩ := hcells (Nat.floor x) hn1 hnY
    have haR : (a : ℝ) ≤ x := (Nat.cast_le.mpr ha).trans (Nat.floor_le hx)
    have hbR := (Nat.lt_floor_add_one x).trans_le (add_le_add_left (Nat.cast_le.mpr hb) 1)
    exact psi_le_linear_on_nat_cell (by norm_num only) haR hbR hpoint

end PseudoPrime.AnalyticNumberTheory.Arithmetic
