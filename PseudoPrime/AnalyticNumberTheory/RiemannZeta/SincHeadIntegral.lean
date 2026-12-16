/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SincPairCells
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroHeadMidpoint
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroHeadPhase
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100Signs
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100Numerics

/-! # Integrating the signed head through height 100 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The integrated complex zero sum through height 100 on [a,b]. Its real
part enters the signed formula for the first integral of psi. Multiplicity
weights agree with the summands in each finite rectangle. -/
@[expose]
noncomputable def sincHead (a b : ℝ) : ℂ :=
  ∑ ρ ∈ zerosUpTo 100,
    (riemannZetaZeroMultiplicity ρ : ℂ) * ((b : ℂ) ^ (ρ + 1) - (a : ℂ) ^ (ρ + 1)) / (ρ * (ρ + 1))

/-- Each real power quotient with a fixed multiplicity is integrable on
positive intervals by continuity away from zero. -/
private theorem weighted_ordinate_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (ρ : ℂ) :
    IntervalIntegrable (fun t : ℝ => (riemannZetaZeroMultiplicity ρ : ℝ) * (((t : ℂ) ^ ρ) / ρ).re)
      MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  intro t ht
  have h := Complex.continuousAt_ofReal_cpow_const t ρ (Or.inr (ha.trans_le ht.1).ne')
  exact continuousWithinAt_const.mul (h.div_const ρ).continuousWithinAt.re

/-- A zero of nonnegative real part cannot equal -1. This supplies the
nonvanishing hypothesis of the power antiderivative for each head term. -/
private theorem head_add_one_ne {ρ : ℂ} (h : ρ ∈ zerosUpTo 100) : ρ + 1 ≠ 0 := by
  have hr := ((mem_zerosUpTo (by norm_num only : (0 : ℝ) ≤ 100)).mp h).2.1
  intro he
  have h' := congrArg Complex.re he
  rw [Complex.add_re, Complex.one_re, Complex.zero_re] at h'
  linarith only [hr, h']

/-- On a positive interval integrate the real part of the weighted
critical sum term by term. This identity retains the signs before taking
the absolute value of the integral. -/
theorem sincHead_re_eq_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (sincHead a b).re =
      ∫ t in a..b,
        (∑ ρ ∈ zerosUpTo 100, (riemannZetaZeroMultiplicity ρ : ℂ) * ((t : ℂ) ^ ρ / ρ)).re := by
  simp only [sincHead, Complex.re_sum, mul_div_assoc, ← Complex.ofReal_natCast,
    Complex.re_ofReal_mul]
  rw [intervalIntegral.integral_finsetSum (fun ρ _ => weighted_ordinate_integrable ha hab ρ)]
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [intervalIntegral.integral_const_mul, integral_re_cpow_div (head_add_one_ne hρ) ha hab]

/-- An absolute phase bound M on the whole log interval controls the real
integrated head by the interval length times √b M. RH identifies the
certified positive ordinates with the complete height-100 head. -/
theorem sincHead_le_of_phase (hRH : RiemannHypothesis) {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h :
      ∀ g : Fin 29 → ℝ,
        StrictMono g →
          (∀ i, 0 < g i) →
          LowZero100LowerBounds g →
          LowZero100UpperBounds g →
          ∀ z ∈ Set.Icc (Real.log a) (Real.log b), |zeroHeadPhase g z| ≤ M) :
    |(sincHead a b).re| ≤ Real.sqrt b * M * (b - a) := by
  obtain ⟨g, hm, hp, hh, hz, hl, hu⟩ := low_zero_100_exists
  have hc : zeroCount 100 ≤ 2 * ((29 : ℕ) : ℝ) := by
    rw [count_100_eq_58_of_RH hRH]
    norm_num only [Nat.cast_ofNat]
  rw [sincHead_re_eq_integral ha hab, ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [Set.uIoc_of_le hab] at ht
  have ht0 := ha.trans ht.1
  rw [Real.norm_eq_abs,
    zero_head_phase_of_count hRH (by norm_num only : (0 : ℝ) ≤ 100) ht0 g hm.injective hp hh hz hc,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg t)]
  exact
    mul_le_mul (Real.sqrt_le_sqrt ht.2)
      (h g hm hp hl hu (Real.log t) ⟨Real.log_le_log ha ht.1.le, Real.log_le_log ht0 ht.2⟩)
      (abs_nonneg _) (Real.sqrt_nonneg b)

/-- At any real phase argument the reciprocal sum bounds the 29 terms.
This supplies the high range where no phase pairing is needed. -/
theorem phase_le_11846 {g : Fin 29 → ℝ} (hp : ∀ i, 0 < g i) (hl : LowZero100LowerBounds g) (z : ℝ) :
    |zeroHeadPhase g z| ≤ 11846 / 10000 := by
  rw [zeroHeadPhase_eq_sum_terms]
  exact
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun i _ => abs_ordinateTerm_le (hp i))).trans
        (lowZero100_reciprocal_sharp g hl).le)

/-- Under RH, bound the absolute real head on a positive interval
with log endpoints in [1381/100, 1571/100] using the paired phase estimate.
The coefficient of √b times the interval length is 9448/10000. -/
theorem sincHead_le_9448 (hRH : RiemannHypothesis) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hl : 1381 / 100 ≤ Real.log a) (hu : Real.log b ≤ 1571 / 100) :
    |(sincHead a b).re| ≤ Real.sqrt b * (9448 / 10000) * (b - a) := by
  apply sincHead_le_of_phase hRH ha hab
  exact fun _ hm hp h₁ h₂ _ hz => phase_le_9448 hm hp h₁ h₂ (hl.trans hz.1) (hz.2.trans hu)

/-- Under RH, bound the absolute real head on a positive interval
with log endpoints in [1381/100, 1801/100] using the paired phase estimate.
The coefficient of √b times the interval length is 11496/10000. -/
theorem sincHead_le_11496 (hRH : RiemannHypothesis) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hl : 1381 / 100 ≤ Real.log a) (hu : Real.log b ≤ 1801 / 100) :
    |(sincHead a b).re| ≤ Real.sqrt b * (11496 / 10000) * (b - a) := by
  apply sincHead_le_of_phase hRH ha hab
  exact fun _ hm hp h₁ h₂ _ hz => phase_le_11496 hm hp h₁ h₂ (hl.trans hz.1) (hz.2.trans hu)

/-- Under RH, bound the absolute real head on a positive interval
with log endpoints in [2199/100, 2226/100] using the paired phase estimate.
The coefficient of √b times the interval length is 11237/10000. -/
theorem sincHead_le_11237 (hRH : RiemannHypothesis) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hl : 2199 / 100 ≤ Real.log a) (hu : Real.log b ≤ 2226 / 100) :
    |(sincHead a b).re| ≤ Real.sqrt b * (11237 / 10000) * (b - a) := by
  apply sincHead_le_of_phase hRH ha hab
  exact fun _ hm hp h₁ h₂ _ hz => phase_le_11237 hm hp h₁ h₂ (hl.trans hz.1) (hz.2.trans hu)

/-- Under RH, bound the absolute real head on a positive interval
using the reciprocal estimate without restrictions on the log endpoints.
The coefficient of √b times the interval length is 11846/10000. -/
theorem sincHead_le_11846 (hRH : RiemannHypothesis) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |(sincHead a b).re| ≤ Real.sqrt b * (11846 / 10000) * (b - a) := by
  apply sincHead_le_of_phase hRH ha hab
  exact fun _ _ hp h₁ _ z _ => phase_le_11846 hp h₁ z

/-- A point within x/250 of a positive center x has logarithm within
1/200 of log x. Apply the elementary log bound to both ratios so the
same estimate covers forward and backward smoothing. -/
theorem sinc_log_window {x y : ℝ} (hx : 0 < x) (hy : |y - x| ≤ x / 250) :
    Real.log y ∈ Set.Icc (Real.log x - 1 / 200) (Real.log x + 1 / 200) := by
  have hp : 0 < y := by linarith only [hx, (abs_le.mp hy).1]
  have h (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (h : u ≤ 201 / 200 * v) :
    Real.log u - Real.log v ≤ 1 / 200 := by
    rw [← Real.log_div hu.ne' hv.ne']
    linarith only [Real.log_le_sub_one_of_pos (div_pos hu hv), (div_le_iff₀ hv).mpr h]
  constructor
  · linarith only [h x y hx hp (by linarith only [hx, (abs_le.mp hy).1])]
  · linarith only [h y x hp hx (by linarith only [hx, (abs_le.mp hy).2])]

/-- The phase coefficient for centered differences at log height L.
Use pairs in the first two bands and again at the transition for theta. -/
@[expose]
noncomputable def sincHeadCoeff (L : ℝ) : ℝ :=
  if L ≤ 157 / 10 then 9448 / 10000
  else
    if L ≤ 18 then 11496 / 10000 else if 22 ≤ L ∧ L ≤ 89 / 4 then 11237 / 10000 else 11846 / 10000

/-- Both difference intervals have this same bound when their endpoints
lie within x/250 of the center and log x ≥ 13.815. At 15.7 and 18 the
overlap of the certified cells includes both endpoints of the interval. -/
theorem sincHead_le_window (hRH : RiemannHypothesis) {x a b : ℝ} (hx : 0 < x)
    (hl : 13815 / 1000 ≤ Real.log x) (ha : |a - x| ≤ x / 250) (hb : |b - x| ≤ x / 250)
    (hab : a ≤ b) : |(sincHead a b).re| ≤ Real.sqrt b * sincHeadCoeff (Real.log x) * (b - a) := by
  have hp : 0 < a := by linarith only [hx, (abs_le.mp ha).1]
  have h₁ : 1381 / 100 ≤ Real.log a := by linarith only [hl, (sinc_log_window hx ha).1]
  have h₂ := (sinc_log_window hx hb).2
  unfold sincHeadCoeff
  split_ifs with h h' ht
  · exact sincHead_le_9448 hRH hp hab h₁ (by linarith only [h₂, h])
  · exact sincHead_le_11496 hRH hp hab h₁ (by linarith only [h₂, h'])
  · exact
      sincHead_le_11237 hRH hp hab (by linarith only [ht.1, (sinc_log_window hx ha).1])
        (by linarith only [h₂, ht.2])
  · exact sincHead_le_11846 hRH hp hab

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
