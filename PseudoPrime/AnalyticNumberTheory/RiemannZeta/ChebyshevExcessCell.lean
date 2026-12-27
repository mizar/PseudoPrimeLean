/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevExcess
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rigorous cell enclosures for the square-coordinate excess -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Translate the primitive by a fixed positive h in its argument.
At a positive base point its right derivative is the square slope
at the translated point. Addition maps right rays into right rays. -/
private theorem psi_square_translate {v h : ℝ} (hv : 0 < v) (hh : 0 < h) :
    HasDerivWithinAt (fun t => psiSquarePrimitive (t + h)) (psiSquareSlope (v + h)) (Set.Ici v)
      v := by
  have hm : Set.MapsTo (fun t : ℝ => t + h) (Set.Ici v) (Set.Ici (v + h)) := fun _ ht =>
    add_le_add_left ht h
  have he :=
    (psiSquarePrimitive_right (add_pos hv hh)).comp v
      ((hasDerivAt_id' v).add_const h).hasDerivWithinAt hm
  simpa only [Function.comp_def, mul_one] using he

/-- Secants at ordered positive bases satisfy the same one-sided
rate 2.11 as the underlying signed slope. The negative secant has
right derivative at most 2.11 even when either endpoint is a jump.
Apply the right derivative comparison on the entire real interval. -/
theorem psiSquareSecant_step {v t h : ℝ} (hv : 0 < v) (ht : v ≤ t) (hh : 0 < h) :
    psiSquareSecant h v ≤ psiSquareSecant h t + 211 / 100 * (t - v) := by
  let f := fun y => -psiSquareSecant h y
  let g := fun y => f v + 211 / 100 * (y - v)
  have hf : ContinuousOn f (Set.Icc v t) := (psiSquareSecant_continuousOn hv hh t).neg
  have hd :
    ∀ y ∈ Set.Ico v t,
      HasDerivWithinAt f (-((psiSquareSlope (y + h) - psiSquareSlope y) / h)) (Set.Ici y) y :=
    fun _ hy =>
    (((psi_square_translate (hv.trans_le hy.1) hh).sub
            (psiSquarePrimitive_right (hv.trans_le hy.1))).div_const
        h).neg
  have hg (y : ℝ) : HasDerivAt g (211 / 100) y := by
    have he := (((hasDerivAt_id' y).sub_const v).const_mul (211 / 100 : ℝ)).const_add (f v)
    simpa only [mul_one] using he
  have h0 : f v ≤ g v := by
    rw [show g v = f v + 211 / 100 * (v - v) from rfl, sub_self, mul_zero, add_zero]
  have he :=
    image_le_of_deriv_right_le_deriv_boundary hf hd h0
      (fun y _ => (hg y).continuousAt.continuousWithinAt) (fun y _ => (hg y).hasDerivWithinAt)
      (fun y hy => by
        rw [← neg_div, div_le_iff₀ hh]
        linarith only [psiSquareSlope_step (hv.trans_le hy.1) (le_add_of_nonneg_right hh.le)])
      (x := t) ⟨ht, le_rfl⟩
  dsimp only [g, f] at he
  linarith only [he]

/-- Integrating the positive part from zero gives half the square
of the positive endpoint. For a negative endpoint the entire
integrand vanishes, with the orientation handled by the interval. -/
private theorem psi_positive_zero (b : ℝ) : (∫ t in (0 : ℝ)..b, max t 0) = max b 0 ^ 2 / 2 := by
  rcases le_total 0 b with hb | hb
  · have he : Set.EqOn (fun t : ℝ => max t 0) (fun t => t ^ 1) (Set.uIcc 0 b) := by
      rw [Set.uIcc_of_le hb]
      exact fun _ ht => (max_eq_left ht.1).trans (pow_one _).symm
    rw [intervalIntegral.integral_congr he, integral_pow, max_eq_left hb]
    norm_num only [Nat.cast_one, zero_pow, sub_zero]
  have he : Set.EqOn (fun t : ℝ => max t 0) (fun _ => (0 : ℝ)) (Set.uIcc 0 b) := by
    rw [Set.uIcc_of_ge hb]
    exact fun _ ht => max_eq_right ht.2
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_zero, max_eq_right hb]
  norm_num only

/-- A nonconstant affine function has an exact positive-part
integral on every oriented interval. Substitute its endpoint
values and use the primitive based at zero. -/
private theorem psi_positive_affine {c : ℝ} (hc : c ≠ 0) (a b z : ℝ) :
    (∫ t in a..b, max (z + c * t) 0) =
      c⁻¹ * (max (z + c * b) 0 ^ 2 / 2 - max (z + c * a) 0 ^ 2 / 2) := by
  have hi : Continuous (fun t : ℝ => max t 0) := continuous_id'.sup continuous_const
  rw [intervalIntegral.integral_comp_add_mul (fun t : ℝ => max t 0) hc, smul_eq_mul, ←
    intervalIntegral.integral_interval_sub_left (hi.intervalIntegrable 0 _)
      (hi.intervalIntegrable 0 _),
    psi_positive_zero, psi_positive_zero]

/-- For a cell of length d and starting height z, this is the
integral of the positive part of a line falling at rate 2.11.
The two squared positive parts admit exact integer enclosures
when the inputs are rational. -/
noncomputable def psiCellRamp (d z : ℝ) : ℝ :=
  (max z 0 ^ 2 - max (z - 211 / 100 * d) 0 ^ 2) / (211 / 50)

/-- At v in a cell from a to b, use one affine bound descending
from the left height x and one ascending to the right height y.
Both positive parts are added. This form serves as either a lower
or an upper bound for the positive excess of an absolute secant. -/
noncomputable def psiCellEnvelope (a b x y v : ℝ) : ℝ :=
  max (x + 211 / 100 * a + (-(211 / 100)) * v) 0 + max (y - 211 / 100 * b + 211 / 100 * v) 0

/-- Both affine positive parts are continuous. In particular the
cell envelope is integrable on the closed cell, including its knots. -/
theorem psiCellEnvelope_continuous (a b x y : ℝ) : Continuous (psiCellEnvelope a b x y) := by
  have hc (c d : ℝ) : Continuous (fun t : ℝ => max (c + d * t) 0) :=
    (continuous_const.add (continuous_const.mul continuous_id')).sup continuous_const
  exact (hc _ _).add (hc _ _)

/-- For an ordered pair of real endpoints, integrating the envelope
gives one ramp area for each height. The descending and ascending
segments can cross zero inside the same cell. -/
theorem psiCellEnvelope_integral {a b : ℝ} (hab : a ≤ b) (x y : ℝ) :
    (∫ v in Set.Icc a b, psiCellEnvelope a b x y v) =
      psiCellRamp (b - a) x + psiCellRamp (b - a) y := by
  have hi (c d : ℝ) :
    IntervalIntegrable (fun t : ℝ => max (c + d * t) 0) MeasureTheory.volume a b :=
    ((continuous_const.add (continuous_const.mul continuous_id')).sup
          continuous_const).intervalIntegrable
      a b
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  unfold psiCellEnvelope psiCellRamp
  rw [intervalIntegral.integral_add (hi _ _) (hi _ _),
    psi_positive_affine (by norm_num only : (-(211 / 100) : ℝ) ≠ 0),
    psi_positive_affine (by norm_num only : (211 / 100 : ℝ) ≠ 0),
    show x + 211 / 100 * a + -(211 / 100) * b = x - 211 / 100 * (b - a) by ring,
    show x + 211 / 100 * a + -(211 / 100) * a = x by ring,
    show y - 211 / 100 * b + 211 / 100 * b = y by ring,
    show y - 211 / 100 * b + 211 / 100 * a = y - 211 / 100 * (b - a) by ring]
  ring

/-- At a nonnegative threshold, the excess of the absolute value
is exactly the sum of the two signed positive parts. At most one
is nonzero. This identity allows separate endpoint bounds. -/
private theorem psi_excess_parts {B : ℝ} (hb : 0 ≤ B) (z : ℝ) :
    max (|z| - B) 0 = max (z - B) 0 + max (-z - B) 0 := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz, max_eq_right (show -z - B ≤ 0 by linarith only [hb, hz]), add_zero]
  rw [abs_of_nonpos hz, max_eq_right (show z - B ≤ 0 by linarith only [hb, hz]), zero_add]

/-- A lower enclosure l at the left base and an upper enclosure r
at the right base yield a rigorous lower bound for the entire
cell integral at B nonnegative. Use both inward affine estimates. -/
theorem psiSquareExcess_cell_lower {a b h B l r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h)
    (hb : 0 ≤ B) (hl : l ≤ psiSquareSecant h a) (hr : psiSquareSecant h b ≤ r) :
    psiCellRamp (b - a) (l - B) + psiCellRamp (b - a) (-r - B) ≤ psiSquareExcess a b h B := by
  rw [← psiCellEnvelope_integral hab]
  apply
    MeasureTheory.setIntegral_mono_on (psiCellEnvelope_continuous _ _ _ _).integrableOn_Icc
      (psiSquareExcess_integrable ha hh b B) measurableSet_Icc
  intro v hv
  rw [psiCellEnvelope, psi_excess_parts hb]
  exact
    add_le_add (max_le_max (by linarith only [hl, psiSquareSecant_step ha hv.1 hh]) le_rfl)
      (max_le_max (by linarith only [hr, psiSquareSecant_step (ha.trans_le hv.1) hv.2 hh]) le_rfl)

/-- The same pair l and r gives an upper bound by adding the
largest possible drop across the cell to each opposite height.
This comparison covers all real bases, including prime-power
endpoints. It needs no values at interior points. -/
theorem psiSquareExcess_cell_upper {a b h B l r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h)
    (hb : 0 ≤ B) (hl : l ≤ psiSquareSecant h a) (hr : psiSquareSecant h b ≤ r) :
    psiSquareExcess a b h B ≤
      psiCellRamp (b - a) (r - B + 211 / 100 * (b - a)) +
        psiCellRamp (b - a) (-l - B + 211 / 100 * (b - a)) := by
  rw [← psiCellEnvelope_integral hab]
  apply
    MeasureTheory.setIntegral_mono_on (psiSquareExcess_integrable ha hh b B)
      (psiCellEnvelope_continuous _ _ _ _).integrableOn_Icc measurableSet_Icc
  intro v hv
  rw [psiCellEnvelope, psi_excess_parts hb]
  exact
    add_le_add
      (max_le_max (by linarith only [hr, psiSquareSecant_step (ha.trans_le hv.1) hv.2 hh]) le_rfl)
      (max_le_max (by linarith only [hl, psiSquareSecant_step ha hv.1 hh]) le_rfl)

/-- If the initial height is nonpositive, the falling line never
contributes a positive part on a cell of nonnegative length. -/
theorem psiCellRamp_zero {z d : ℝ} (hd : 0 ≤ d) (hz : z ≤ 0) : psiCellRamp d z = 0 := by
  rw [psiCellRamp, max_eq_right hz,
    max_eq_right (show z - 211 / 100 * d ≤ 0 by linarith only [hd, hz]), sub_self, zero_div]

/-- A cell whose two possible signed peaks are both at most B has
zero excess over its entire width. Check the two endpoint inequalities
before subdividing. This prunes every descendant at once. -/
theorem psiSquareExcess_cell_zero {a b h B l r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h)
    (hb : 0 ≤ B) (hl : l ≤ psiSquareSecant h a) (hr : psiSquareSecant h b ≤ r)
    (hn : -l + 211 / 100 * (b - a) ≤ B) (hp : r + 211 / 100 * (b - a) ≤ B) :
    psiSquareExcess a b h B = 0 := by
  have he := psiSquareExcess_cell_upper ha hab hh hb hl hr
  rw [psiCellRamp_zero (z := r - B + 211 / 100 * (b - a)) (sub_nonneg.mpr hab)
      (by linarith only [hp]),
    psiCellRamp_zero (z := -l - B + 211 / 100 * (b - a)) (sub_nonneg.mpr hab)
      (by linarith only [hn]),
    add_zero] at he
  exact le_antisymm he (psiSquareExcess_nonneg _ _ _ _)

/-- For adjacent cells with positive left endpoint, the sum of
the measured excesses equals the excess on their union. Continuity
makes all interval integrals legitimate and shared endpoints cost
zero. This joins independently certified subintervals. -/
theorem psiSquareExcess_split {a b m h : ℝ} (ha : 0 < a) (ham : a ≤ m) (hmb : m ≤ b) (hh : 0 < h)
    (B : ℝ) : psiSquareExcess a b h B = psiSquareExcess a m h B + psiSquareExcess m b h B := by
  have hi {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    IntervalIntegrable (fun v => max (|psiSquareSecant h v| - B) 0) MeasureTheory.volume p q :=
    ContinuousOn.intervalIntegrable_of_Icc hpq
      (((psiSquareSecant_continuousOn hp hh q).abs.sub continuousOn_const).sup continuousOn_const)
  simp only [psiSquareExcess, MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le ham, ← intervalIntegral.integral_of_le hmb, ←
    intervalIntegral.integral_of_le (ham.trans hmb),
    intervalIntegral.integral_add_adjacent_intervals (hi ha ham) (hi (ha.trans_le ham) hmb)]

/-- Join two independently verified upper bounds at their shared
endpoint. Only the two scalar upper bounds need to cross the
boundary between a certificate and a consumer. -/
theorem psiSquareExcess_join {a m b h B L R : ℝ} (ha : 0 < a) (ham : a ≤ m) (hmb : m ≤ b)
    (hh : 0 < h) (hl : psiSquareExcess a m h B ≤ L) (hr : psiSquareExcess m b h B ≤ R) :
    psiSquareExcess a b h B ≤ L + R := by
  rw [psiSquareExcess_split ha ham hmb hh B]
  exact add_le_add hl hr

/-- Given a scalar excess bound D on a short enlarged interval,
a nonnegative extra margin y whose square covers 4.22 D gives
a pointwise error bound on the entire real block from L squared
to R squared. Check the radius and the margin by multiplication
only. In particular the certificate need not compute a square root. -/
theorem psi_error_cell_block {L R a b h B r D y x : ℝ} (ha : 0 < a) (hh : 0 < h) (hr : 0 < r)
    (hl : a ≤ L - h - r) (hu : R + r ≤ b) (he : psiSquareExcess a b h B ≤ D)
    (hd : D ≤ 211 / 200 * r ^ 2) (hy : 0 ≤ y) (hm : 211 / 50 * D ≤ y ^ 2) (hx : L ^ 2 ≤ x)
    (hx' : x ≤ R ^ 2) (hR : 0 ≤ R) :
    |Chebyshev.psi x - x| ≤ Real.sqrt x * (B + 211 / 200 * h + y) := by
  have hL : 0 < L := by linarith only [ha, hh, hr, hl]
  have hp := (pow_pos hL 2).trans_le hx
  have hs := Real.le_sqrt_of_sq_le hx
  have ht := (Real.sqrt_le_sqrt hx').trans_eq (Real.sqrt_sq hR)
  have hb :=
    psi_error_short_excess (u := Real.sqrt x) ha hh hr (by linarith only [hl, hs])
      (by linarith only [hu, ht]) (he.trans hd)
  have hc :=
    Real.sqrt_le_sqrt
      ((mul_le_mul_of_nonneg_left he (by norm_num only : (0 : ℝ) ≤ 211 / 50)).trans hm)
  rw [Real.sq_sqrt hp.le] at hb
  rw [Real.sqrt_sq hy] at hc
  rw [mul_comm (Real.sqrt x), ← div_le_iff₀ (Real.sqrt_pos.mpr hp)]
  exact hb.trans (add_le_add_right hc _)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
