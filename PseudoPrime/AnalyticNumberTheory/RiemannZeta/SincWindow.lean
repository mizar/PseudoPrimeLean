/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SincHeadIntegral
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SelectedZeroIntegral
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OrdinateTail
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.UnifiedZeroExhaustion
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaMomentIntegral

/-! # Signed sinc estimates with an unrestricted upper cutoff -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The quadratic numerator for the reciprocal main term plus the density
moment. The linear and constant coefficients retain both rational margins. -/
@[expose]
noncomputable def sincQuadratic (c : ℝ) : ℝ :=
  c ^ 2 + 1496 / 1000 * c + 146 / 100

/-- For a positive half log-width β the cut height T is (2/5)/β.
Combine the density moments with the reciprocal square and cancel the
terms in log(2/5) before estimating the tail. -/
private theorem sinc_density {β : ℝ} (hb : 0 < β) (hc : 0 ≤ -Real.log (2 * Real.pi * β)) :
    let T := (2 / 5) / β
    let I := fun b => ∫ z in Set.Ioi (2 / 5 : ℝ), ThetaLeeNosal.momentIntegrand b z
    (Real.log T - Real.log (2 * Real.pi)) ^ 2 / (2 * Real.pi) +
        (I true - Real.log (2 * Real.pi * β) * I false) / Real.pi ≤
      sincQuadratic (-Real.log (2 * Real.pi * β)) / (2 * Real.pi) := by
  intro T I
  have ht :
    Real.log T - Real.log (2 * Real.pi) = Real.log (2 / 5) - Real.log (2 * Real.pi * β) := by
    dsimp only [T]
    rw [Real.log_div (by norm_num only) hb.ne',
      Real.log_mul (mul_pos (by norm_num only) Real.pi_pos).ne' hb.ne']
    ring
  rw [ht, sub_eq_add_neg (I true), ← neg_mul]
  apply (add_le_add_right (ThetaLeeNosal.densityMoment_le hc) _).trans_eq
  unfold sincQuadratic
  ring

/-- The upper bound per unit length and square root of the right endpoint.
Retaining log T in the error term permits arbitrarily large cut heights. -/
@[expose]
noncomputable def sincTailCoeff (β : ℝ) : ℝ :=
  sincQuadratic (-Real.log (2 * Real.pi * β)) / (2 * Real.pi) - 748 / 625 +
    β ^ 2 * (9588 / 10 + 798 / 10 * Real.log ((2 / 5) / β))

/-- For any finite set of zeros strictly above 100, split the damped sum
at T and use the anchored moment bound. The low part includes height T. -/
private theorem sinc_tail_weight (hRH : RiemannHypothesis) (S : Finset ℂ)
    (hz : ∀ ρ ∈ S, riemannZeta ρ = 0) (hr : ∀ ρ ∈ S, 0 ≤ ρ.re) (hy : ∀ ρ ∈ S, 100 < |ρ.im|) {β : ℝ}
    (hb : 0 < β) (ht : 100 ≤ (2 / 5) / β) (hc : 0 ≤ -Real.log (2 * Real.pi * β)) :
    (∑ ρ ∈ S, (riemannZetaZeroMultiplicity ρ : ℝ) * (Analysis.sincWeight (β * |ρ.im|) / |ρ.im|)) +
        3 / 2 * ordinateTail 100 ≤
      sincTailCoeff β := by
  have he : β * ((2 / 5) / β) = 2 / 5 := mul_div_cancel₀ _ hb.ne'
  have h := finite_sinc_split_le hRH S hz hr hy hb ht he
  apply ((add_le_add_left h _).trans (ThetaLeeNosal.anchoredTail_moment_le hRH hb ht he)).trans
  unfold sincTailCoeff
  apply add_le_add (sub_le_sub_right (sinc_density hb hc) _)
  exact le_of_eq (by ring)

/-- At a positive scale β and right endpoint b the integrated kernel
on [b exp(-2β), b] has this bound for every finite high zero set. -/
theorem sinc_tail_interval (hRH : RiemannHypothesis) (S : Finset ℂ)
    (hz : ∀ ρ ∈ S, riemannZeta ρ = 0) (hr : ∀ ρ ∈ S, 0 ≤ ρ.re) (hy : ∀ ρ ∈ S, 100 < |ρ.im|)
    {a b β : ℝ} (hb : 0 < b) (ha : a = b * Real.exp (-(2 * β))) (hp : 0 < β)
    (ht : 100 ≤ (2 / 5) / β) (hc : 0 ≤ -Real.log (2 * Real.pi * β)) :
    ‖∑ ρ ∈ S,
          (riemannZetaZeroMultiplicity ρ : ℂ) * ((b : ℂ) ^ (ρ + 1) - (a : ℂ) ^ (ρ + 1)) /
            (ρ * (ρ + 1))‖ ≤
      (b - a) * Real.sqrt b * sincTailCoeff β := by
  have he := mul_pos (by norm_num only : (0 : ℝ) < 2) hp
  rw [ha]
  apply (integrated_sinc_above_hundred hRH S hz hr hy hb he).trans
  rw [mul_div_cancel_left₀ β (by norm_num only : (2 : ℝ) ≠ 0)]
  have hx : b ^ (3 / 2 : ℝ) = b * Real.sqrt b := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num only, Real.rpow_add hb, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hx,
    show b * Real.sqrt b * (1 - Real.exp (-(2 * β))) = (b - b * Real.exp (-(2 * β))) * Real.sqrt b
      by ring]
  apply mul_le_mul_of_nonneg_left (sinc_tail_weight hRH S hz hr hy hp ht hc)
  exact
    mul_nonneg
      (sub_nonneg.mpr
        (mul_le_of_le_one_right hb.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr he.le))))
      (Real.sqrt_nonneg b)

/-- For a positive width with admissible cutoff and nonnegative logarithmic
parameter, the finite bound for the empty set implies a nonnegative tail coefficient. -/
theorem sincTailCoeff_nonneg (hRH : RiemannHypothesis) {β : ℝ} (hp : 0 < β) (ht : 100 ≤ (2 / 5) / β)
    (hc : 0 ≤ -Real.log (2 * Real.pi * β)) : 0 ≤ sincTailCoeff β := by
  have h :=
    sinc_tail_interval hRH ∅ (fun _ h => False.elim (Finset.notMem_empty _ h))
      (fun _ h => False.elim (Finset.notMem_empty _ h))
      (fun _ h => False.elim (Finset.notMem_empty _ h)) zero_lt_one rfl hp ht hc
  rw [Finset.sum_empty, norm_zero, Real.sqrt_one, mul_one, one_mul] at h
  exact nonneg_of_mul_nonneg_right h (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hp])))

/-- For 1 < a < b, retain the complex height-100 head exactly in the
integrated psi formula. Split every sufficiently large rectangle and
apply the uniform sinc estimate to its complement strictly above 100. -/
theorem sinc_signed_integral (hRH : RiemannHypothesis) {a b β : ℝ} (ha : 1 < a) (hab : a < b)
    (he : a = b * Real.exp (-(2 * β))) (hp : 0 < β) (ht : 100 ≤ (2 / 5) / β)
    (hc : 0 ≤ -Real.log (2 * Real.pi * β)) :
    |Arithmetic.psiIntegralSum b - Arithmetic.psiIntegralSum a - (b ^ 2 - a ^ 2) / 2 +
          Real.log (2 * Real.pi) * (b - a) +
          (sincHead a b).re| ≤
      (b - a) * Real.sqrt b * sincTailCoeff β + 1 := by
  apply psi1_signed_of_kernel ha hab
  filter_upwards [unified_head_eventually_eq (by norm_num only : (0 : ℝ) ≤ 100)] with m hm
  let S :=
    (riemannZetaZerosInAnyRectangle (unifiedRectangleLower m) (unifiedTauRectangleUpper 2 m)).filter
      (fun ρ => ¬ρ.re < 0)
  let U := S.filter (fun ρ => ¬|ρ.im| ≤ 100)
  have h :=
    sinc_tail_interval hRH U
      (fun _ h =>
        (mem_riemannZetaZerosInAnyRectangle_iff.mp
            (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2)
      (fun _ h => not_lt.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2)
      (fun _ h => lt_of_not_ge (Finset.mem_filter.mp h).2) (zero_lt_one.trans (ha.trans hab)) he hp
      ht hc
  simp only [← mul_div_assoc]
  rw [← Finset.sum_filter_add_sum_filter_not S (fun ρ => |ρ.im| ≤ 100), hm, sincHead,
    add_sub_cancel_left]
  exact h

/-- The half log-width associated with positive endpoints a < b. It
gives the exact exponential ratio used by the integrated kernel. -/
@[expose]
noncomputable def sincBeta (a b : ℝ) : ℝ :=
  Real.log (b / a) / 2

/-- The half log-width of a window of length at most x/250 is positive
and gives a cutoff above 100 when its left endpoint is within x/250 of x.
Use log(b/a) ≤ b/a - 1 to bound the width. -/
theorem sincBeta_bounds {a b x : ℝ} (hx : 0 < x) (ha : |a - x| ≤ x / 250) (hab : a < b)
    (hw : b - a ≤ x / 250) : 0 < sincBeta a b ∧ sincBeta a b ≤ 1 / 250 := by
  have hp : 0 < a := by linarith only [hx, (abs_le.mp ha).1]
  have hr : b / a ≤ 1 + 2 / 250 :=
    (div_le_iff₀ hp).mpr (by linarith only [hw, hx, (abs_le.mp ha).1])
  exact
    ⟨half_pos (Real.log_pos ((one_lt_div hp).mpr hab)), by
      unfold sincBeta
      linarith only [Real.log_le_sub_one_of_pos (div_pos (hp.trans hab) hp), hr]⟩

/-- A positive half log-width up to 1/250 satisfies both restrictions of
the moment estimate, using π < 4 for the logarithmic parameter. -/
theorem sinc_cut_of_beta {β : ℝ} (hp : 0 < β) (hu : β ≤ 1 / 250) :
    100 ≤ (2 / 5) / β ∧ 0 ≤ -Real.log (2 * Real.pi * β) := by
  have h := mul_le_mul_of_nonneg_right Real.pi_lt_d4.le hp.le
  have ht :=
    Real.log_nonpos (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hp.le)
      (by linarith only [hu, h])
  exact ⟨(le_div_iff₀ hp).mpr (by linarith only [hu]), neg_nonneg.mpr ht⟩

/-- The exact half log-width recovers the left endpoint from the right
one. This identity is used for both orientations of the smoothing window. -/
theorem sincBeta_endpoint {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    a = b * Real.exp (-(2 * sincBeta a b)) := by
  have hb := ha.trans hab
  rw [sincBeta, mul_div_cancel₀ _ (by norm_num only : (2 : ℝ) ≠ 0), Real.exp_neg,
    Real.exp_log (div_pos hb ha), inv_div, mul_div_cancel₀ _ hb.ne']

/-- On a short interval near x, the signed integrated formula and the
absolute phase estimate bound the error by the two coefficients, the
logarithmic contribution and one unit of explicit-formula remainder. -/
theorem sinc_window_error (hRH : RiemannHypothesis) {x a b : ℝ} (hx : 0 < x)
    (hl : 13815 / 1000 ≤ Real.log x) (ha : 1 < a) (hab : a < b) (h₁ : |a - x| ≤ x / 250)
    (h₂ : |b - x| ≤ x / 250) (hw : b - a ≤ x / 250) :
    |Arithmetic.psiIntegralSum b - Arithmetic.psiIntegralSum a - (b ^ 2 - a ^ 2) / 2| ≤
      (b - a) * Real.sqrt b * (sincTailCoeff (sincBeta a b) + sincHeadCoeff (Real.log x)) +
        Real.log (2 * Real.pi) * (b - a) +
        1 := by
  obtain ⟨hp, hu⟩ := sincBeta_bounds hx h₁ hab hw
  obtain ⟨ht, hc⟩ := sinc_cut_of_beta hp hu
  have h := sinc_signed_integral hRH ha hab (sincBeta_endpoint (zero_lt_one.trans ha) hab) hp ht hc
  have hs := sincHead_le_window hRH hx hl h₁ h₂ hab.le
  have he :=
    mul_nonneg (Real.log_nonneg (by linarith only [Real.pi_gt_three] : (1 : ℝ) ≤ 2 * Real.pi))
      (sub_nonneg.mpr hab.le)
  exact
    abs_le.mpr
      ⟨by linarith only [(abs_le.mp h).1, (abs_le.mp hs).2], by
        linarith only [(abs_le.mp h).2, (abs_le.mp hs).1, he]⟩

/-- For h in (0,x/250] and x-h > 1, use both signed windows with the same
head coefficient. Taking the larger of the two explicit terms yields the
absolute psi error at x without a monotonicity assumption on the tail. -/
theorem psi_sinc_windows (hRH : RiemannHypothesis) {x h : ℝ} (hh : 0 < h) (ha : 1 < x - h)
    (hw : h ≤ x / 250) (hl : 13815 / 1000 ≤ Real.log x) :
    let E := fun a b =>
      h * Real.sqrt b * (sincTailCoeff (sincBeta a b) + sincHeadCoeff (Real.log x)) +
        Real.log (2 * Real.pi) * h +
        1
    |Chebyshev.psi x - x| ≤ h / 2 + max (E (x - h) x) (E x (x + h)) / h := by
  intro E
  have hx : 0 < x := by linarith only [hh, ha]
  have hz : |x - x| ≤ x / 250 := by
    rw [sub_self, abs_zero]; exact hh.le.trans hw
  have hm : x - (x - h) = h := sub_sub_cancel x h
  have hu : x + h - x = h := add_sub_cancel_left x h
  apply Arithmetic.psi1_symmetric_squeeze (by linarith only [ha]) hh
  · have h₁ :=
      sinc_window_error hRH hx hl ha (sub_lt_self x hh)
        (by
          rw [abs_sub_comm, hm, abs_of_pos hh]; exact hw)
        hz (hm.le.trans hw)
    rw [hm] at h₁
    exact le_max_of_le_left h₁
  · have h₂ :=
      sinc_window_error hRH hx hl (by linarith only [ha, hh] : 1 < x) (lt_add_of_pos_right x hh) hz
        (by
          rw [hu, abs_of_pos hh]; exact hw)
        (hu.le.trans hw)
    rw [hu] at h₂
    exact le_max_of_le_right h₂

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
