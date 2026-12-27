/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevSignalBound
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevLogSaving
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Growth and leading coefficients of the two-sample integral -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For any coefficient gap D-C > 0 and any scale tending to
infinity, choose a logarithmic endpoint S ≥ max(60,T) where
Q stays above one and the slack fits the gap. The tangent bound
1/S for 3/(16S³) gives a simple explicit choice. -/
private theorem signal_endpoint {Q : ℝ → ℝ} (hq : Filter.Tendsto Q Filter.atTop Filter.atTop)
    {C D : ℝ} (hd : C < D) (T : ℝ) :
    ∃ S : ℝ, 60 ≤ S ∧ T ≤ S ∧ (∀ L ≥ S, 1 ≤ Q L) ∧ C + 3 / (16 * S ^ 3) ≤ D := by
  obtain ⟨u, hu⟩ := Filter.eventually_atTop.mp (hq.eventually (Filter.eventually_ge_atTop 1))
  let S := max (max 60 T) (max u (1 / (D - C)))
  have hs : 60 ≤ S := (le_max_left _ T).trans (le_max_left _ _)
  have ht : T ≤ S := (le_max_right 60 _).trans (le_max_left _ _)
  have he : u ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hh : 1 / (D - C) ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨S, hs, ht, fun L hL => hu L (he.trans hL), ?_⟩
  have hp : 0 < S := by linarith only [hs]
  have hr : 3 / (16 * S ^ 3) ≤ 1 / S := by
    rw [div_le_div_iff₀ (mul_pos (by norm_num only) (pow_pos hp 3)) hp]
    linarith only [mul_le_mul_of_nonneg_right
        (one_le_pow₀ (by linarith only [hs] : 1 ≤ S) : 1 ≤ S ^ 2) hp.le,
      hp]
  have hg : 1 / S ≤ D - C :=
    (div_le_iff₀ hp).mpr
      (by
        rw [mul_comm]; exact (div_le_iff₀ (sub_pos.mpr hd)).mp hh)
  linarith only [hr, hg]

/-- From an error bound above an arbitrary real s > 0, obtain
the two-sample bound on a logarithmic ray with any larger
coefficient. Take T = log s in the endpoint construction. -/
private theorem signal_of_ray (hRH : RiemannHypothesis) {Q : ℝ → ℝ}
    (hq : Filter.Tendsto Q Filter.atTop Filter.atTop) {C D s : ℝ} (hd : C < D) (hs : 0 < s)
    (he : ∀ x ≥ s, |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Q (Real.log x)) :
    ∃ S : ℝ, 60 ≤ S ∧ ∀ L ≥ S, |psiSecantSignal L| ≤ D * Q L := by
  obtain ⟨S, hS, ht, hu, hv⟩ := signal_endpoint hq hd (Real.log s)
  have hr := (Real.log_le_iff_le_exp hs).mp ht
  exact ⟨S, hS, secant_signal_of_psi hRH hS hu hv fun x hx => he x (hr.trans hx)⟩

/-- A two-sample bound above a logarithmic endpoint yields a
psi bound with any larger coefficient at all real x ≥ exp S
for a suitable S ≥ 60. In particular exp S exceeds exp(e). -/
private theorem ray_of_signal (hRH : RiemannHypothesis) {Q : ℝ → ℝ}
    (hq : Filter.Tendsto Q Filter.atTop Filter.atTop) {C D T : ℝ} (hd : C < D)
    (he : ∀ L ≥ T, |psiSecantSignal L| ≤ C * Q L) :
    ∃ s : ℝ,
      Real.exp (Real.exp 1) < s ∧
        ∀ x ≥ s, |Chebyshev.psi x - x| ≤ D * Real.sqrt x * Q (Real.log x) := by
  obtain ⟨S, hS, ht, hu, hv⟩ := signal_endpoint hq hd T
  have hr : Real.exp 1 < S := by linarith only [hS, Real.exp_one_lt_d9]
  exact
    ⟨Real.exp S, Real.exp_lt_exp.mpr hr,
      psi_of_secant_signal hRH hS hu hv fun L hL => he L (ht.trans hL)⟩

/-- For any Q tending to infinity and any target coefficient C,
RH makes the all-real psi bounds for every D > C equivalent to
the corresponding bounds for the two-sample real integral on
logarithmic rays. Choose an intermediate coefficient to absorb
the normalized error on each ray separately. -/
theorem psi_leading_iff_signal (hRH : RiemannHypothesis) {Q : ℝ → ℝ}
    (hq : Filter.Tendsto Q Filter.atTop Filter.atTop) (C : ℝ) :
    (∀ D > C,
        ∃ s : ℝ,
          Real.exp (Real.exp 1) < s ∧
            ∀ x ≥ s, |Chebyshev.psi x - x| ≤ D * Real.sqrt x * Q (Real.log x)) ↔
      ∀ D > C, ∃ S : ℝ, 60 ≤ S ∧ ∀ L ≥ S, |psiSecantSignal L| ≤ D * Q L := by
  constructor
  · intro h D hd
    obtain ⟨K, hk, hkd⟩ := exists_between hd
    obtain ⟨s, hs, he⟩ := h K hk
    exact signal_of_ray hRH hq hkd ((Real.exp_pos _).trans hs) he
  · intro h D hd
    obtain ⟨K, hk, hkd⟩ := exists_between hd
    obtain ⟨_, _, he⟩ := h K hk
    exact ray_of_signal hRH hq hkd he

/-- For a scale tending to infinity under RH, a positive constant
on some inclusive psi ray exists exactly when a positive constant
works for the two-sample signal at every L on a logarithmic ray.
In either direction one may increase the coefficient by one. -/
theorem psi_growth_iff_signal (hRH : RiemannHypothesis) {Q : ℝ → ℝ}
    (hq : Filter.Tendsto Q Filter.atTop Filter.atTop) :
    (∃ C : ℝ,
        0 < C ∧
          ∃ s : ℝ,
            Real.exp (Real.exp 1) < s ∧
              ∀ x ≥ s, |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Q (Real.log x)) ↔
      ∃ C : ℝ, 0 < C ∧ ∃ S : ℝ, 60 ≤ S ∧ ∀ L ≥ S, |psiSecantSignal L| ≤ C * Q L := by
  constructor
  · rintro ⟨C, hc, _, hs, he⟩
    exact
      ⟨C + 1, add_pos hc zero_lt_one,
        signal_of_ray hRH hq (lt_add_one C) ((Real.exp_pos _).trans hs) he⟩
  · rintro ⟨C, hc, _, _, he⟩
    exact ⟨C + 1, add_pos hc zero_lt_one, ray_of_signal hRH hq (lt_add_one C) he⟩

/-- Under RH a strict improvement over the order sqrt(x) log² x
on all sufficiently large real x is equivalent to a vanishing
leading coefficient of the two-sample integral on logarithmic
rays. This transfers the question without asserting cancellation. -/
theorem psi_log_square_iff_signal (hRH : RiemannHypothesis) :
    (∀ ε : ℝ,
        0 < ε →
          ∃ s : ℝ,
            Real.exp (Real.exp 1) < s ∧
              ∀ x ≥ s, |Chebyshev.psi x - x| ≤ ε * Real.sqrt x * Real.log x ^ 2) ↔
      ∀ ε : ℝ, 0 < ε → ∃ S : ℝ, 60 ≤ S ∧ ∀ L ≥ S, |psiSecantSignal L| ≤ ε * L ^ 2 := by
  exact psi_leading_iff_signal hRH psiScale_square.grows 0

/-- Under RH, saving a whole factor log log x in the psi error
on an inclusive real ray is equivalent to a positive coefficient
bound of order L²/log L for the real signal. -/
theorem psi_log_saving_iff_signal (hRH : RiemannHypothesis) :
    (∃ C : ℝ,
        0 < C ∧
          ∃ s : ℝ,
            Real.exp (Real.exp 1) < s ∧
              ∀ x ≥ s,
                |Chebyshev.psi x - x| ≤
                  C * Real.sqrt x * (Real.log x ^ 2 / Real.log (Real.log x))) ↔
      ∃ C : ℝ,
        0 < C ∧ ∃ S : ℝ, 60 ≤ S ∧ ∀ L ≥ S, |psiSecantSignal L| ≤ C * (L ^ 2 / Real.log L) := by
  exact psi_growth_iff_signal hRH psiScale_log_saving.grows

/-- Under RH the square of the triple logarithm in the pointwise
psi problem corresponds exactly to the square of log log L for the
two-sample signal. Apply the growth comparison at this scale. -/
theorem psi_triple_iff_signal (hRH : RiemannHypothesis) :
    (∃ C : ℝ,
        0 < C ∧
          ∃ s : ℝ,
            Real.exp (Real.exp 1) < s ∧
              ∀ x ≥ s,
                |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Real.log (Real.log (Real.log x)) ^ 2) ↔
      ∃ C : ℝ,
        0 < C ∧ ∃ S : ℝ, 60 ≤ S ∧ ∀ L ≥ S, |psiSecantSignal L| ≤ C * Real.log (Real.log L) ^ 2 := by
  exact psi_growth_iff_signal hRH psiScale_triple.grows

/-- The relaxed triple-logarithm target under RH is equivalent to
an inclusive bound for the same signal with the additional factor
sqrt(1 + log(1 + v)) at v = log log L. Use its proved growth. -/
theorem psi_slow_iff_signal (hRH : RiemannHypothesis) :
    (∃ C : ℝ,
        0 < C ∧
          ∃ s : ℝ,
            Real.exp (Real.exp 1) < s ∧
              ∀ x ≥ s,
                |Chebyshev.psi x - x| ≤
                  C * Real.sqrt x * psiSlowRate (Real.log (Real.log (Real.log x)))) ↔
      ∃ C : ℝ,
        0 < C ∧
          ∃ S : ℝ,
            60 ≤ S ∧ ∀ L ≥ S, |psiSecantSignal L| ≤ C * psiSlowRate (Real.log (Real.log L)) := by
  exact psi_growth_iff_signal hRH psiScale_slow.grows

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
