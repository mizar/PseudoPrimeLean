/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevRates
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A spectral criterion with one logarithmic saving -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The ratio of the two logarithms lies between one and the ratio
of their arguments if the arguments are ordered and the smaller is
at least e. Use the logarithmic difference bound and divide once more
by the smaller logarithm. -/
private theorem psi_ratio_between {u L : ℝ} (hl : Real.exp 1 ≤ L) (hu : L ≤ u) :
    1 ≤ Real.log u / Real.log L ∧ Real.log u / Real.log L ≤ u / L := by
  have hl0 := (Real.exp_pos _).trans_le hl
  have hv := (Real.le_log_iff_exp_le hl0).mpr hl
  have hv0 := zero_lt_one.trans_le hv
  have hm := Real.log_le_log hl0 hu
  refine ⟨(one_le_div hv0).mpr hm, ?_⟩
  have h := div_le_self (sub_nonneg.mpr hm) hv
  have he := h.trans (psi_log_difference (hl0.trans_le hu) hl0)
  rwa [← div_sub_one hv0.ne', ← div_sub_one hl0.ne', sub_le_sub_iff_right] at he

/-- If s lies between one and a positive t on either side of one, the
quantity s minus one minus log s is at most its value at t. Compare
the logarithms at s and use the sign of the two differences. -/
private theorem psi_gap_mono {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hh : 0 ≤ (s - 1) * (t - s)) :
    s - 1 - Real.log s ≤ t - 1 - Real.log t := by
  have hd : (t - s) / s ≤ t - s := (div_le_iff₀ hs).mpr (by linarith only [hh])
  linarith only [hd, psi_log_difference ht hs]

/-- For u and L at least e, the ratio of their logarithms is closer
to one in the preceding comparison than the ratio of their arguments.
Interchange the arguments when u is smaller. -/
private theorem psi_ratio_gap {u L : ℝ} (hl : Real.exp 1 ≤ L) (hu : Real.exp 1 ≤ u) :
    Real.log u / Real.log L - 1 - Real.log (Real.log u / Real.log L) ≤
      u / L - 1 - Real.log (u / L) := by
  have hl0 := (Real.exp_pos _).trans_le hl
  have hu0 := (Real.exp_pos _).trans_le hu
  have hv := zero_lt_one.trans_le ((Real.le_log_iff_exp_le hl0).mpr hl)
  have hw := zero_lt_one.trans_le ((Real.le_log_iff_exp_le hu0).mpr hu)
  apply psi_gap_mono (div_pos hw hv) (div_pos hu0 hl0)
  rcases le_total L u with h | h
  · obtain ⟨h₁, h₂⟩ := psi_ratio_between hl h
    exact mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  have h₁ := (div_le_one hv).mpr (Real.log_le_log hu0 h)
  have h₂ := (div_le_div_iff₀ hw hu0).mp (psi_ratio_between hu h).2
  have h₃ : u / L ≤ Real.log u / Real.log L := by
    rw [div_le_div_iff₀ hl0 hv]
    linarith only [h₂]
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h₁) (sub_nonpos.mpr h₃)

/-- The logarithm of the proposed rate L squared over log L is
supported at L by the slope (2 minus one over log L) divided by L
on the entire half-line from e. Compare the two ratio errors and
use the nonnegative gap for the first logarithm. -/
private theorem psi_saving_support {u L : ℝ} (hl : Real.exp 1 ≤ L) (hu : Real.exp 1 ≤ u) :
    u ^ 2 / Real.log u * Real.exp (-((2 - 1 / Real.log L) / L * u)) ≤
      L ^ 2 / Real.log L * Real.exp (-((2 - 1 / Real.log L) / L * L)) := by
  have hl0 := (Real.exp_pos _).trans_le hl
  have hu0 := (Real.exp_pos _).trans_le hu
  have hV := (Real.le_log_iff_exp_le hl0).mpr hl
  have hv := zero_lt_one.trans_le hV
  have hw := zero_lt_one.trans_le ((Real.le_log_iff_exp_le hu0).mpr hu)
  have hg := psi_ratio_gap hl hu
  rw [div_sub_one hv.ne', div_sub_one hl0.ne', Real.log_div hw.ne' hv.ne',
    Real.log_div hu0.ne' hl0.ne'] at hg
  have hd := div_le_self (sub_nonneg.mpr (psi_log_difference hu0 hl0)) hV
  rw [sub_div] at hd
  have hp := pow_pos hu0 2
  have hq := pow_pos hl0 2
  apply psi_log_support (div_pos hp hw) (div_pos hq hv)
  rw [Real.log_div hp.ne' hw.ne', Real.log_div hq.ne' hv.ne', Real.log_pow, Real.log_pow,
    Nat.cast_ofNat, div_mul_eq_mul_div, mul_div_assoc, sub_mul, one_div_mul_eq_div]
  linarith only [hg, hd]

/-- The log-square rate divided by the next logarithm is a scale.
Above e it dominates the identity, its slope times L lies between
one and two, and the logarithmic comparison gives global support. -/
theorem psiScale_log_saving :
    PsiScale (fun L => L ^ 2 / Real.log L) (fun L => (2 - 1 / Real.log L) / L) := by
  refine ⟨?_, ?_, Real.exp 1, fun _ hl _ hu => psi_saving_support hl hu⟩
  · refine Filter.tendsto_atTop_mono' Filter.atTop ?_ Filter.tendsto_id
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with L hl
    have h0 := (zero_lt_one.trans hl).le
    change L ≤ L ^ 2 / Real.log L
    rw [le_div_iff₀ (Real.log_pos hl), sq]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self h0) h0
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with L hl
  have hl0 := (Real.exp_pos _).trans_le hl
  have hv := (Real.le_log_iff_exp_le hl0).mpr hl
  have hv0 := zero_lt_one.trans_le hv
  have hq := (div_le_one hv0).mpr hv
  rw [div_mul_cancel₀ _ hl0.ne']
  exact ⟨div_pos (by linarith only [hq]) hl0, by linarith only [one_div_pos.mpr hv0]⟩

/-- Under RH, the full pointwise bound by a constant times the
square root times log squared divided by log log is equivalent to
the same normalized bound on the finite spectral test at its explicit
slope. Substitute the verified scale in the growth criterion. -/
theorem psi_log_saving_iff_scale (hRH : RiemannHypothesis) :
    (∃ C : ℝ,
        0 < C ∧
          ∃ s : ℝ,
            Real.exp (Real.exp 1) < s ∧
              ∀ x ≥ s,
                |Chebyshev.psi x - x| ≤
                  C * Real.sqrt x * (Real.log x ^ 2 / Real.log (Real.log x))) ↔
      ∃ C : ℝ,
        0 < C ∧
          ∃ s : ℝ,
            Real.exp (Real.exp 1) < s ∧
              ∀ x ≥ s,
                psiScaleBound ((2 - 1 / Real.log (Real.log x)) / Real.log x) x ≤
                  C * (Real.log x ^ 2 / Real.log (Real.log x)) := by
  exact psi_growth_iff_scale hRH psiScale_log_saving

/-- The function L squared divided by log L is strictly smaller in
order than L squared. Its quotient by the latter eventually equals
the reciprocal logarithm. This checks the required gain of order for
the proposed test independently of whether its bound holds. -/
theorem psi_log_saving_littleO :
    Asymptotics.IsLittleO Filter.atTop (fun L : ℝ => L ^ 2 / Real.log L) (fun L : ℝ => L ^ 2) := by
  apply Asymptotics.isLittleO_of_tendsto
  · intro L h
    rw [h, zero_div]
  refine Real.tendsto_log_atTop.inv_tendsto_atTop.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hl
  rw [Pi.inv_apply, div_right_comm, div_self (pow_ne_zero 2 hl.ne'), one_div]

/-- If v is at least one, the relaxed target is at most twice the
cube of v. Use log of one plus v at most v and bound the resulting
square root by twice v. -/
private theorem psi_slow_cube {v : ℝ} (hv : 1 ≤ v) : psiSlowRate v ≤ 2 * v ^ 3 := by
  have hv0 := zero_lt_one.trans_le hv
  have h := Real.log_le_sub_one_of_pos (add_pos one_pos hv0)
  have hs : Real.sqrt (psiSlowFactor v) ≤ 2 * v := by
    rw [Real.sqrt_le_iff, psiSlowFactor]
    exact ⟨(mul_pos two_pos hv0).le, by nlinarith only [h, hv]⟩
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg v)).trans_eq ?_
  ring

/-- The relaxed target in the logarithmic coordinate is little-o
of every positive power of that coordinate. Compare its norm with
twice the cube of the first logarithm and use logarithmic growth. -/
theorem psiSlowRate_littleO {p : ℝ} (hp : 0 < p) :
    Asymptotics.IsLittleO Filter.atTop (fun L : ℝ => psiSlowRate (Real.log (Real.log L)))
      (fun L : ℝ => L ^ p) := by
  have hh := (isLittleO_log_rpow_rpow_atTop (↑(3 : ℕ)) hp).const_mul_left 2
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  filter_upwards [hh.bound hc, Filter.eventually_ge_atTop (Real.exp (Real.exp 1))] with L h hl
  have hL := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hl)).mpr hl
  have hp₁ := (Real.exp_pos _).trans_le hL
  have hv := (Real.le_log_iff_exp_le hp₁).mpr hL
  have hm := pow_le_pow_left₀ (zero_le_one.trans hv) (Real.log_le_self hp₁.le) 3
  have hr : 0 ≤ psiSlowRate (Real.log (Real.log L)) := mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.rpow_natCast, Real.norm_of_nonneg (mul_pos two_pos (pow_pos hp₁ 3)).le] at h
  rw [Real.norm_of_nonneg hr]
  exact ((psi_slow_cube hv).trans (mul_le_mul_of_nonneg_left hm zero_le_two)).trans h

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
