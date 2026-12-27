/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevSquare
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating only the excess above an arbitrary threshold -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Over positive coordinates from a to b integrate the positive part
of the absolute length-h secant minus B. This nonnegative number is the
only contour quantity needed to bound every error in a shorter interval. -/
noncomputable def psiSquareExcess (a b h B : ℝ) : ℝ :=
  ∫ v : ℝ in Set.Icc a b, max (|psiSquareSecant h v| - B) 0

/-- The secant excess is integrable over every compact interval with
positive left endpoint for h positive. Continuity avoids any convention
about a divergent integral at the local stage. -/
theorem psiSquareExcess_integrable {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (b B : ℝ) :
    MeasureTheory.IntegrableOn (fun v => max (|psiSquareSecant h v| - B) 0) (Set.Icc a b) := by
  have hc := (psiSquareSecant_continuousOn ha hh b).abs.sub (continuousOn_const (c := B))
  exact (hc.sup (continuousOn_const (c := (0 : ℝ)))).integrableOn_Icc

/-- Every interval excess is nonnegative since its integrand
is the maximum with zero. This covers the zero excess case of the
square-root bound. -/
theorem psiSquareExcess_nonneg (a b h B : ℝ) : 0 ≤ psiSquareExcess a b h B := by
  exact MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => le_max_right _ _

/-- Extending the integration interval within the positive half-line
cannot lower the secant excess for h positive and fixed B. This permits
a single integral to cover a full range of real inputs. -/
theorem psiSquareExcess_mono {a b l r h : ℝ} (ha : 0 < a) (hh : 0 < h) (hl : a ≤ l) (hr : r ≤ b)
    (B : ℝ) : psiSquareExcess l r h B ≤ psiSquareExcess a b h B := by
  exact
    MeasureTheory.setIntegral_mono_set (psiSquareExcess_integrable ha hh b B)
      (Filter.Eventually.of_forall fun _ => le_max_right _ _)
      (Filter.Eventually.of_forall fun _ ht => Set.Icc_subset_Icc hl hr ht)

/-- With all slopes bounded by B on the extended interval the
integral of the secant excess vanishes. This gives the reverse
comparison with no loss in B. -/
theorem psiSquareExcess_zero {a b h B : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hb : ∀ t ∈ Set.Icc a (b + h), |psiSquareSlope t| ≤ B) : psiSquareExcess a b h B = 0 := by
  refine
    (MeasureTheory.setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Icc ?_).trans
      (MeasureTheory.integral_zero _ _)
  intro v hv
  have hs :=
    psiSquareSecant_le (ha.trans_le hv.1) hh
      (fun t ht => hb t (Set.Icc_subset_Icc hv.1 (add_le_add_left hv.2 h) ht))
  exact max_eq_right (sub_nonpos.mpr hs)

/-- The integral of C plus D times v is its midpoint value times
the length on an ordered interval. This evaluates both orientations
of a triangular lower bound in the same formula. -/
private theorem psi_excess_affine {l r : ℝ} (hlr : l ≤ r) (C D : ℝ) :
    (∫ v : ℝ in Set.Icc l r, C + D * v) = (r - l) * (C + D * (l + r) / 2) := by
  have hi : Continuous (fun v : ℝ => D * v) := continuous_const.mul continuous_id
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlr,
    intervalIntegral.integral_add (f := fun _ : ℝ => C) (g := fun v => D * v)
      (continuous_const.intervalIntegrable _ _) (hi.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

/-- If a line on a positive interval bounds the absolute secant
minus B from below, its integral bounds the secant excess from below.
Clip negative values only on the upper side of the comparison. -/
private theorem psi_affine_le_excess {l r h B C D : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hh : 0 < h)
    (he : ∀ v ∈ Set.Icc l r, C + D * v ≤ |psiSquareSecant h v| - B) :
    (r - l) * (C + D * (l + r) / 2) ≤ psiSquareExcess l r h B := by
  have hc : Continuous (fun v : ℝ => C + D * v) :=
    continuous_const.add (continuous_const.mul continuous_id)
  rw [← psi_excess_affine hlr]
  exact
    MeasureTheory.setIntegral_mono_on hc.integrableOn_Icc (psiSquareExcess_integrable hl hh r B)
      measurableSet_Icc (fun v hv => (he v hv).trans (le_max_left _ _))

/-- For a positive coordinate u, integrate the descending affine lower
bound for the absolute secant over the interval from u to u plus d.
The resulting inequality also covers an endpoint below threshold B. -/
private theorem psi_excess_right {u d h : ℝ} (hu : 0 < u) (hh : 0 < h) (hd : 0 ≤ d) (B : ℝ) :
    d * (psiSquareSlope u - B - 211 / 200 * (h + d)) ≤ psiSquareExcess u (u + d) h B := by
  have hr :=
    psi_affine_le_excess hu (le_add_of_nonneg_right hd) hh (B := B) (C :=
      psiSquareSlope u - B - 211 / 200 * h + 211 / 100 * u) (D := -(211 / 100))
      (fun v hv => by
        linarith only [psiSquareSecant_right hu hv.1 hh, le_abs_self (psiSquareSecant h v)])
  linarith only [hr]

/-- To control the negative signed slope, integrate the ascending
affine lower bound to the left of u minus h. The loss in the average
equals the same half-displacement cost as on the right. -/
private theorem psi_excess_left {u d h : ℝ} (hl : 0 < u - h - d) (hh : 0 < h) (hd : 0 ≤ d) (B : ℝ) :
    d * (-psiSquareSlope u - B - 211 / 200 * (h + d)) ≤
      psiSquareExcess (u - h - d) (u - h) h B := by
  have hr :=
    psi_affine_le_excess hl (sub_le_self _ hd) hh (B := B) (C :=
      -psiSquareSlope u - B + 211 / 200 * h - 211 / 100 * u) (D := 211 / 100)
      (fun v hv => by
        have hs := psiSquareSecant_left (hl.trans_le hv.1) (le_sub_iff_add_le.mp hv.2) hh
        linarith only [hs, neg_le_abs (psiSquareSecant h v)])
  linarith only [hr]

/-- Let a positive interval from a to b cover u minus h minus d
through u plus d, with h positive and d nonnegative. The integrated
secant excess bounds d times the absolute error above B and the
half-displacement cost. The sign chooses which side to integrate. -/
theorem psiSquareSlope_excess {a b u d h : ℝ} (ha : 0 < a) (hh : 0 < h) (hd : 0 ≤ d)
    (hl : a ≤ u - h - d) (hr : u + d ≤ b) (B : ℝ) :
    d * (|psiSquareSlope u| - B - 211 / 200 * (h + d)) ≤ psiSquareExcess a b h B := by
  have hau : a ≤ u := by linarith only [hl, hh, hd]
  rcases le_total 0 (psiSquareSlope u) with hp | hp
  · rw [abs_of_nonneg hp]
    exact (psi_excess_right (ha.trans_le hau) hh hd B).trans (psiSquareExcess_mono ha hh hau hr B)
  rw [abs_of_nonpos hp]
  exact
    (psi_excess_left (ha.trans_le hl) hh hd B).trans
      (psiSquareExcess_mono ha hh hl (by linarith only [hh, hr, hd]) B)

/-- On a prescribed interval covering both possible sides, a
positive averaging length d yields a linear upper bound by the
threshold, half-displacement cost and mean excess. No RH is used. -/
theorem psi_error_local_excess {a b u d h : ℝ} (ha : 0 < a) (hh : 0 < h) (hd : 0 < d)
    (hl : a ≤ u - h - d) (hr : u + d ≤ b) (B : ℝ) :
    |Chebyshev.psi (u ^ 2) - u ^ 2| / Real.sqrt (u ^ 2) ≤
      B + 211 / 200 * (h + d) + psiSquareExcess a b h B / d := by
  have he := psiSquareSlope_excess ha hh hd.le hl hr B
  rw [← psiSquareSlope_abs (by linarith only [ha, hl, hh, hd] : 0 < u), ← sub_le_iff_le_add',
    le_div_iff₀ hd]
  linarith only [he]

/-- If the prior bound for the absolute slope fits inside the stated
radius r, choose the averaging length to equal the remaining error
divided by 211 over 100. The triangular area gives the square-root
coefficient without a separate estimate on the sign of the error. -/
theorem psiSquareSlope_le_excess {a b u h B r : ℝ} (ha : 0 < a) (hh : 0 < h) (hl : a ≤ u - h - r)
    (hr : u + r ≤ b) (hp : |psiSquareSlope u| ≤ B + 211 / 200 * h + 211 / 100 * r) :
    |psiSquareSlope u| ≤ B + 211 / 200 * h + Real.sqrt (211 / 50 * psiSquareExcess a b h B) := by
  let d := 100 / 211 * (|psiSquareSlope u| - B - 211 / 200 * h)
  have de : 211 / 100 * d = |psiSquareSlope u| - B - 211 / 200 * h := by
    dsimp only [d]
    ring
  rw [← sub_le_iff_le_add', ← sub_sub, ← de]
  rcases le_total d 0 with hd | hd
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num only) hd).trans (Real.sqrt_nonneg _)
  have dr : d ≤ r := by linarith only [de, hp]
  have he :=
    psiSquareSlope_excess (u := u) (b := b) ha hh hd (by linarith only [hl, dr])
      (by linarith only [hr, dr]) B
  apply Real.le_sqrt_of_sq_le
  linarith only [he, congrArg (fun t => t * d) de]

/-- For every u positive and h between zero and u over four, the
absolute normalized error at u squared is at most a nonnegative B
plus 211 h over 200 plus the square root of 211 over 50 times the
secant excess from u over four to three halves of u. The linear
bound puts both sides in this interval without a hypothesis on zeros. -/
theorem psi_error_square_excess {u h B : ℝ} (hu : 0 < u) (hh : 0 < h) (hw : h ≤ u / 4)
    (hb : 0 ≤ B) :
    |Chebyshev.psi (u ^ 2) - u ^ 2| / Real.sqrt (u ^ 2) ≤
      B + 211 / 200 * h + Real.sqrt (211 / 50 * psiSquareExcess (u / 4) (3 * u / 2) h B) := by
  rw [← psiSquareSlope_abs hu]
  exact
    psiSquareSlope_le_excess (r := u / 2) (hh.trans_le hw) hh (by linarith only [hw])
      (by linarith only) (by linarith only [psiSquareSlope_le hu, hb, hh, hu])

/-- For every positive U and h at most U over four, one secant
integral controls every real x between U squared and four U squared,
including the endpoints. Enlarge the range of integration by
monotonicity and substitute the nonnegative square root of x. -/
theorem psi_error_block_excess {U x h B : ℝ} (hh : 0 < h) (hw : h ≤ U / 4) (hb : 0 ≤ B)
    (hx : U ^ 2 ≤ x) (hx' : x ≤ 4 * U ^ 2) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      B + 211 / 200 * h + Real.sqrt (211 / 50 * psiSquareExcess (U / 4) (3 * U) h B) := by
  have hu : 0 < U := by linarith only [hh, hw]
  have hx0 := (sq_nonneg U).trans hx
  have hlu := Real.sqrt_le_sqrt hx
  rw [Real.sqrt_sq hu.le] at hlu
  have hru :=
    Real.sqrt_le_iff.mpr
      (show 0 ≤ 2 * U ∧ x ≤ (2 * U) ^ 2 from ⟨by linarith only [hu], by linarith only [hx']⟩)
  have hc := psi_error_square_excess (hu.trans_le hlu) hh (by linarith only [hw, hlu]) hb
  rw [Real.sq_sqrt hx0] at hc
  exact
    hc.trans
      (add_le_add_right
        (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_left
            (psiSquareExcess_mono (hh.trans_le hw) hh (by linarith only [hlu])
              (by linarith only [hru]) B)
            (by norm_num only)))
        _)

/-- If the computed excess on a positive interval is at most
211 over 200 times the squared radius r, and the interval contains
the test range, the square-root bound holds on that interval alone.
First use r as the averaging length to certify the prior slope bound. -/
theorem psi_error_short_excess {a b u h B r : ℝ} (ha : 0 < a) (hh : 0 < h) (hr : 0 < r)
    (hl : a ≤ u - h - r) (hu : u + r ≤ b) (he : psiSquareExcess a b h B ≤ 211 / 200 * r ^ 2) :
    |Chebyshev.psi (u ^ 2) - u ^ 2| / Real.sqrt (u ^ 2) ≤
      B + 211 / 200 * h + Real.sqrt (211 / 50 * psiSquareExcess a b h B) := by
  have h0 : 0 < u := by linarith only [ha, hl, hh, hr]
  have hp := psi_error_local_excess ha hh hr hl hu B
  have ht : psiSquareExcess a b h B / r ≤ 211 / 200 * r := by
    rw [div_le_iff₀ hr, mul_assoc, ← sq]
    exact he
  rw [← psiSquareSlope_abs h0] at hp ⊢
  exact psiSquareSlope_le_excess ha hh hl hu (by linarith only [hp, ht])

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
