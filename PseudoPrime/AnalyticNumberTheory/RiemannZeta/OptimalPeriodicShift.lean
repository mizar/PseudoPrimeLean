/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSmoothSieve
public import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.Order.Floor

/-! # Periodic Bernoulli primitives for the triangular shift -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For degrees other than one the Bernoulli polynomial agrees at
zero and one, so its periodic extension is continuous across integers. -/
theorem periodic_bernoulli_continuous {k : ℕ} (hk : k ≠ 1) :
    Continuous (fun t : ℝ ↦ bernoulliFun k (Int.fract t)) := by
  exact
    ContinuousOn.comp_fract'' (continuous_bernoulliFun k).continuousOn
      (bernoulliFun_endpoints_eq_of_ne_one hk).symm

/-- The primitive of the periodic Bernoulli polynomial has the
expected right derivative even at the discontinuities of degree one.
On the short right interval the integer part stays fixed. -/
private theorem periodic_bernoulli_right (k : ℕ) (x : ℝ) :
    HasDerivWithinAt (fun t ↦ bernoulliFun (k + 1) (Int.fract t) / ((k : ℝ) + 1))
      (bernoulliFun k (Int.fract x)) (Set.Ioi x) x := by
  have hd := (antideriv_bernoulliFun k (x - ⌊x⌋)).comp x ((hasDerivAt_id' x).sub_const (⌊x⌋ : ℝ))
  rw [mul_one] at hd
  apply hd.hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (Int.lt_floor_add_one x))] with y hy hu
    have hf : ⌊y⌋ = ⌊x⌋ := Int.floor_eq_iff.mpr ⟨(Int.floor_le x).trans (Set.mem_Ioi.mp hy).le, hu⟩
    dsimp only [Function.comp_apply]
    rw [Int.fract, hf]
  · rfl

/-- The first periodic Bernoulli polynomial is locally integrable
as the difference between the identity, floor, and one half. -/
private theorem periodic_first_integrable (a b : ℝ) :
    IntervalIntegrable (fun t ↦ bernoulliFun 1 (Int.fract t)) MeasureTheory.volume a b := by
  have hf : Monotone (fun t : ℝ ↦ (⌊t⌋ : ℝ)) := fun _ _ h ↦ Int.cast_le.mpr (Int.floor_mono h)
  simp only [bernoulliFun_one]
  exact
    ((continuous_id'.intervalIntegrable a b).sub hf.intervalIntegrable).sub intervalIntegrable_const

/-- Integrating a positive-degree periodic Bernoulli polynomial
over one affine segment gives the next periodic polynomial at the
two endpoints. This covers both integrations in the smoothing. -/
theorem periodic_bernoulli_segment {k : ℕ} (hk : 1 ≤ k) (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    (∫ v in (0 : ℝ)..1, bernoulliFun k (Int.fract (a + h * v))) =
      h⁻¹ *
        (bernoulliFun (k + 1) (Int.fract (a + h)) / ((k : ℝ) + 1) -
          bernoulliFun (k + 1) (Int.fract a) / ((k : ℝ) + 1)) := by
  have hi :
    IntervalIntegrable (fun t ↦ bernoulliFun k (Int.fract t)) MeasureTheory.volume a (a + h) := by
    by_cases he : k = 1
    · subst k
      exact periodic_first_integrable _ _
    exact (periodic_bernoulli_continuous he).intervalIntegrable _ _
  have hn : k + 1 ≠ 1 := ne_of_gt (Nat.succ_lt_succ (Nat.zero_lt_of_lt hk))
  rw [intervalIntegral.integral_comp_add_mul (fun t ↦ bernoulliFun k (Int.fract t)) hh, mul_zero,
    add_zero, mul_one, smul_eq_mul]
  exact
    congrArg (fun r : ℝ ↦ h⁻¹ * r)
      (intervalIntegral.integral_eq_sub_of_hasDeriv_right
        ((periodic_bernoulli_continuous hn).div_const _).continuousOn
        (fun t _ ↦ periodic_bernoulli_right k t) hi)

/-- The centered sawtooth averaged over two uniform shifts equals
the second finite difference of the periodic cubic divided by 6h².
No endpoint exclusion is needed. -/
theorem periodic_double_shift (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, bernoulliFun 1 (Int.fract (a + h * (u + v)))) =
      (bernoulliFun 3 (Int.fract (a + 2 * h)) - 2 * bernoulliFun 3 (Int.fract (a + h)) +
          bernoulliFun 3 (Int.fract a)) /
        (6 * h ^ 2) := by
  have he (u : ℝ) :
    (∫ v in (0 : ℝ)..1, bernoulliFun 1 (Int.fract (a + h * (u + v)))) =
      h⁻¹ *
        (bernoulliFun 2 (Int.fract (a + h + h * u)) / 2 -
          bernoulliFun 2 (Int.fract (a + h * u)) / 2) := by
    simp only [mul_add, ← add_assoc]
    rw [periodic_bernoulli_segment (k := 1) le_rfl _ hh, add_right_comm a (h * u), Nat.cast_one,
      show (1 : ℝ) + 1 = 2 by norm_num only]
  have hi (b : ℝ) :
    IntervalIntegrable (fun u ↦ bernoulliFun 2 (Int.fract (b + h * u)) / 2) MeasureTheory.volume 0
      1 := by
    have hc := periodic_bernoulli_continuous (by decide : 2 ≠ 1)
    exact
      ((hc.comp (continuous_const.add (continuous_const.mul continuous_id'))).div_const
            _).intervalIntegrable
        _ _
  simp only [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hi _) (hi _),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    periodic_bernoulli_segment (by decide : 1 ≤ 2) _ hh,
    periodic_bernoulli_segment (by decide : 1 ≤ 2) _ hh, show a + h + h = a + 2 * h by ring,
    Nat.cast_ofNat]
  ring

/-- The normalized cubic difference is the centered sawtooth
average at starting phase a and step h. The three phase values
will be expanded by the absolutely convergent Fourier series. -/
@[expose]
noncomputable def cubicShift (a h : ℝ) : ℝ :=
  (bernoulliFun 3 (Int.fract (a + 2 * h)) - 2 * bernoulliFun 3 (Int.fract (a + h)) +
      bernoulliFun 3 (Int.fract a)) /
    (6 * h ^ 2)

/-- The shifted degree-one periodic polynomial is locally integrable
for positive slope by monotonicity of the affine argument and its floor. -/
private theorem affine_first_integrable (a : ℝ) {h : ℝ} (hh : 0 < h) (c d : ℝ) :
    IntervalIntegrable (fun t ↦ bernoulliFun 1 (Int.fract (a + h * t))) MeasureTheory.volume c
      d := by
  have hm : Monotone (fun t : ℝ ↦ a + h * t) := fun _ _ he ↦
    add_le_add le_rfl (mul_le_mul_of_nonneg_left he hh.le)
  have hf : Monotone (fun t : ℝ ↦ (⌊a + h * t⌋ : ℝ)) := fun _ _ he ↦
    Int.cast_le.mpr (Int.floor_mono (hm he))
  simp only [bernoulliFun_one]
  exact (hm.intervalIntegrable.sub hf.intervalIntegrable).sub intervalIntegrable_const

/-- For positive modulus and width the two endpoint averages give
the difference of two cubic shifts. The constant halves cancel
before integration. -/
theorem smooth_remainder_cubic (a b : ℝ) {B : ℝ} (hb : 0 < B) {q : ℕ} (hq : 0 < q) :
    smoothRemainder a b B q =
      cubicShift ((a - 2 * B) / q) (B / q) - cubicShift (b / q) (B / q) := by
  let h := B / (q : ℝ)
  have hh : 0 < h := div_pos hb (Nat.cast_pos.mpr hq)
  let f := fun c t ↦ bernoulliFun 1 (Int.fract (c + h * t))
  have hi (c u : ℝ) : IntervalIntegrable (fun v ↦ f c (u + v)) MeasureTheory.volume 0 1 := by
    have ht := (affine_first_integrable c hh u (u + 1)).comp_add_left u
    rw [sub_self, add_sub_cancel_left] at ht
    exact ht
  have ho (c : ℝ) :
    IntervalIntegrable (fun u ↦ ∫ v in (0 : ℝ)..1, f c (u + v)) MeasureTheory.volume 0 1 :=
    (unit_shift_continuous (affine_first_integrable c hh)).intervalIntegrable _ _
  have he (t : ℝ) :
    intervalRemainder (a - 2 * B + B * t) (b + B * t) q = f ((a - 2 * B) / q) t - f (b / q) t := by
    simp only [intervalRemainder, f, h, bernoulliFun_one, add_div, div_mul_eq_mul_div,
      sub_sub_sub_cancel_right]
  unfold smoothRemainder
  simp only [he, intervalIntegral.integral_sub (hi _ _) (hi _ _)]
  rw [intervalIntegral.integral_sub (ho _) (ho _)]
  unfold f
  rw [periodic_double_shift _ hh.ne', periodic_double_shift _ hh.ne']
  rfl

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
