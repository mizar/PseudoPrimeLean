/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.CauchyPowerIntegrals
public import PseudoPrime.Analysis.LogPowerTailIntegral

/-! # Common second moments and pole identities for the quarter-bound Gamma series -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The second moment of the third Cauchy power is integrable because it is
the difference of the second and third powers. This supplies the unscaled majorant. -/
private theorem quarter_cauchy_moment :
    MeasureTheory.Integrable (fun t : ℝ ↦ t ^ 2 / (1 + t ^ 2) ^ 3) := by
  have h2 := Analysis.integrable_cauchy_power (by norm_num only : 1 ≤ 2)
  have h3 := Analysis.integrable_cauchy_power (by norm_num only : 1 ≤ 3)
  apply (h2.sub h3).congr
  apply Filter.Eventually.of_forall
  intro t
  have h := (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t)).ne'
  dsimp only [Pi.sub_apply]
  rw [← mul_div_mul_right 1 _ h, one_mul, ← pow_succ, ← sub_div, add_sub_cancel_left]

/-- Rescaling by a nonzero rate gives the second moment used to dominate
the Gamma tail. Cancel the square of the rate after the change of variables. -/
theorem quarter_scaled_moment {a : ℝ} (ha : a ≠ 0) :
    MeasureTheory.Integrable (fun t : ℝ ↦ t ^ 2 * (a ^ 5 / (a ^ 2 + t ^ 2) ^ 3)) := by
  have hi :=
    ((MeasureTheory.integrable_comp_mul_left_iff (fun t : ℝ ↦ t ^ 2 / (1 + t ^ 2) ^ 3)
              (inv_ne_zero ha)).mpr
          quarter_cauchy_moment).const_mul
      a
  apply hi.congr
  apply Filter.Eventually.of_forall
  intro t
  dsimp only
  rw [← div_eq_inv_mul, div_pow, one_add_div (pow_ne_zero _ ha), div_pow, div_div_eq_mul_div,
    pow_succ (a ^ 2) 2, mul_comm ((a ^ 2) ^ 2), ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ ha)]
  ring

/-- Expanding the fifth tail polynomial separates the odd and even moments
for either sign of the rate. The recurrence uses total division, including at zero. -/
theorem quarter_tail_five (s z : ℝ) :
    Analysis.logPowerTailPoly s 5 z =
      z ^ 5 / s + 5 * z ^ 4 / s ^ 2 + 20 * z ^ 3 / s ^ 3 + 60 * z ^ 2 / s ^ 4 + 120 * z / s ^ 5 +
        120 / s ^ 6 := by
  norm_num only [Analysis.logPowerTailPoly, Nat.cast_ofNat, Nat.cast_one]
  simp only [div_eq_mul_inv]
  ring

/-- At zero only the last reciprocal power remains in the fifth tail
polynomial, giving the endpoint term for each pole. -/
theorem quarter_tail_five_zero (s : ℝ) : Analysis.logPowerTailPoly s 5 0 = 120 / s ^ 6 := by
  rw [quarter_tail_five]
  ring

/-- The first digamma correction splits into a constant and one resolvent.
The quadratic denominator is positive for all real ordinates. -/
theorem quarter_first_correction (t : ℝ) :
    (t / 2) ^ 2 / ((1 / 4 : ℝ) * ((1 / 4) ^ 2 + (t / 2) ^ 2)) = 4 - 1 / (1 / 4 + t ^ 2) := by
  have hp : 0 < 1 / 4 + t ^ 2 := add_pos_of_pos_of_nonneg (by norm_num only) (sq_nonneg t)
  rw [show 1 / 4 * ((1 / 4) ^ 2 + (t / 2) ^ 2) = (1 / 4 + t ^ 2) / 16 by ring, div_div_eq_mul_div,
    eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne']
  ring

/-- For positive pole rate c the correction at half the ordinate is the
phase minus its resolvent, scaled by twice the reciprocal rate.
Put both terms over the same positive quadratic denominator. -/
theorem quarter_pole_correction {c : ℝ} (hc : 0 < c) (t v : ℝ) :
    (t / 2) ^ 2 / (c / 2 * ((c / 2) ^ 2 + (t / 2) ^ 2)) * v =
      (2 / c) * (v - c ^ 2 * (v / (c ^ 2 + t ^ 2))) := by
  have hd := (add_pos_of_pos_of_nonneg (sq_pos_of_pos hc) (sq_nonneg t)).ne'
  have hv : v - c ^ 2 * (v / (c ^ 2 + t ^ 2)) = t ^ 2 * v / (c ^ 2 + t ^ 2) := by
    rw [sub_eq_iff_eq_add, ← mul_div_assoc, ← add_div, eq_div_iff hd]
    ring
  rw [hv, div_mul_div_comm, div_mul_eq_mul_div,
    show c / 2 * ((c / 2) ^ 2 + (t / 2) ^ 2) = c * (c ^ 2 + t ^ 2) / 8 by ring, div_div_eq_mul_div]
  ring

/-- Solving the pole correction for the resolvent recovers its integrability
from the integrable phase and correction. Cancel the nonzero rate and its square. -/
theorem quarter_pole_recover {c : ℝ} (hc : 0 < c) (v w : ℝ) :
    w = (c ^ 2)⁻¹ * (v - c / 2 * (2 / c * (v - c ^ 2 * w))) := by
  rw [← mul_assoc (c / 2), div_mul_div_cancel₀ two_ne_zero, div_self hc.ne', one_mul,
    sub_sub_cancel, inv_mul_cancel_left₀ (pow_ne_zero _ hc.ne')]

/-- Scaling the difference of the phase and resolvent integrals gives the
correction mass. The convolution coefficient cancels for a positive rate. -/
theorem quarter_pole_mass {c A P R D V : ℝ} (hc : 0 < c) (hp : A * P = D)
    (hr : A * c ^ 2 * R = c / 2 * V) : A * (2 / c * (P - c ^ 2 * R)) = 2 / c * D - V := by
  rw [mul_left_comm, mul_sub, hp, ← mul_assoc A, hr, mul_sub, ← mul_assoc (2 / c),
    div_mul_div_cancel₀ hc.ne', div_self two_ne_zero, one_mul]

/-- For the pole of index n after the first one, the denominator in the
digamma correction is nonzero at every real ordinate by its positive shift. -/
theorem quarter_pole_den_ne (n : ℕ) (t : ℝ) :
    (1 / 4 + ((n + 1 : ℕ) : ℝ)) * ((1 / 4 + ((n + 1 : ℕ) : ℝ)) ^ 2 + (t / 2) ^ 2) ≠ 0 := by
  have ha : 0 < (1 / 4 : ℝ) + ((n + 1 : ℕ) : ℝ) :=
    add_pos_of_pos_of_nonneg (by norm_num only) (Nat.cast_nonneg _)
  exact mul_ne_zero ha.ne' (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg _)).ne'

/-- For an integrable phase and its integrable correction at index n, integrate
the pole identity by recovering the resolvent as a linear combination of the two
functions. This keeps the cancellation inside each term of the Gamma series. -/
theorem quarter_pole_integral (n : ℕ) {P F : ℝ → ℝ} (hiP : MeasureTheory.Integrable P)
    (hiF : MeasureTheory.Integrable F)
    (hF :
      ∀ t : ℝ,
        F t =
          (t / 2) ^ 2 /
              ((1 / 4 + ((n + 1 : ℕ) : ℝ)) * ((1 / 4 + ((n + 1 : ℕ) : ℝ)) ^ 2 + (t / 2) ^ 2)) *
            P t) :
    let c := 2 * (n : ℝ) + 5 / 2
    (∫ t : ℝ, F t) = (2 / c) * ((∫ t : ℝ, P t) - c ^ 2 * ∫ t : ℝ, P t / (c ^ 2 + t ^ 2)) := by
  intro c
  have hc : 0 < c := by
    dsimp only [c]
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have ha : (1 / 4 : ℝ) + ((n + 1 : ℕ) : ℝ) = c / 2 := by
    dsimp only [c]
    rw [Nat.cast_add, Nat.cast_one]
    ring
  have he (t : ℝ) : F t = 2 / c * (P t - c ^ 2 * (P t / (c ^ 2 + t ^ 2))) := by
    rw [hF, ha]
    exact quarter_pole_correction hc t _
  have hiR : MeasureTheory.Integrable (fun t : ℝ ↦ P t / (c ^ 2 + t ^ 2)) := by
    apply ((hiP.sub (hiF.const_mul (c / 2))).const_mul (c ^ 2)⁻¹).congr
    apply Filter.Eventually.of_forall
    intro t
    dsimp only [Pi.sub_apply]
    rw [he]
    exact (quarter_pole_recover hc _ _).symm
  rw [funext he, MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hiP (hiR.const_mul _),
    MeasureTheory.integral_const_mul]

end PseudoPrime.PrimeTestBounds.MillerRabin
