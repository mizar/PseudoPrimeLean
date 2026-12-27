/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevRayPositive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Transfer of arbitrary divergent scales on real rays -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The absolute normalized error and the single right root differ
by at most one above exp(60). Use the more precise cubic remainder
and the lower bound on the logarithm. This suffices at any scale
tending to infinity. -/
private theorem psi_ray_unit {x : ℝ} (hx : Real.exp 60 ≤ x) :
    |(|Chebyshev.psi x - x| / Real.sqrt x) - psiRayPositive x| ≤ 1 := by
  have hl := (psi_ray_threshold hx).1
  have hp : 0 < Real.log x := by linarith only [hl]
  apply (psi_ray_positive_close hx).trans
  rw [div_le_iff₀ (pow_pos hp 3)]
  linarith only [pow_le_pow_left₀ (by norm_num only) hl 3]

/-- For a scale Q tending to infinity, any positive coefficient gap
D−C absorbs one after a suitable inclusive endpoint. The endpoint
can exceed both exp(60) and a prescribed starting point s.
No monotonicity of the scale is needed. -/
private theorem ray_transfer_start {Q : ℝ → ℝ} (hq : Filter.Tendsto Q Filter.atTop Filter.atTop)
    {C D : ℝ} (hd : C < D) (s : ℝ) :
    ∃ u : ℝ, Real.exp 60 ≤ u ∧ s ≤ u ∧ ∀ x ≥ u, C * Q (Real.log x) + 1 ≤ D * Q (Real.log x) := by
  obtain ⟨v, hv⟩ :=
    Filter.eventually_atTop.mp (hq.eventually (Filter.eventually_ge_atTop (1 / (D - C))))
  refine
    ⟨max (max (Real.exp 60) s) (Real.exp v), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro x hx
  have he := (le_max_right _ (Real.exp v)).trans hx
  have hl := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le he)).mpr he
  linarith only [(div_le_iff₀ (sub_pos.mpr hd)).mp (hv _ hl)]

/-- A uniform psi bound with coefficient C above s implies the
corresponding single-root bound with every coefficient D > C above
some u ≥ exp(60). Absorb the normalized additive error of one. -/
private theorem ray_root_of_psi {Q : ℝ → ℝ} (hq : Filter.Tendsto Q Filter.atTop Filter.atTop)
    {C D s : ℝ} (hd : C < D)
    (hf : ∀ x ≥ s, |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Q (Real.log x)) :
    ∃ u : ℝ, Real.exp 60 ≤ u ∧ ∀ x ≥ u, psiRayPositive x ≤ D * Q (Real.log x) := by
  obtain ⟨u, hu, hs, hh⟩ := ray_transfer_start hq hd s
  refine ⟨u, hu, fun x hx => ?_⟩
  have hX := Real.sqrt_pos.mpr ((Real.exp_pos _).trans_le (hu.trans hx))
  have hk := hf x (hs.trans hx)
  rw [mul_right_comm C, ← div_le_iff₀ hX] at hk
  linarith only [hk, hh x hx, (abs_le.mp (psi_ray_unit (hu.trans hx))).1]

/-- Conversely, a uniform bound on the single right root above s
implies the corresponding psi bound for every larger coefficient
above a real endpoint greater than exp(e). Use the opposite side
of the same unit comparison. -/
private theorem psi_of_ray_root {Q : ℝ → ℝ} (hq : Filter.Tendsto Q Filter.atTop Filter.atTop)
    {C D s : ℝ} (hd : C < D) (hf : ∀ x ≥ s, psiRayPositive x ≤ C * Q (Real.log x)) :
    ∃ u : ℝ,
      Real.exp (Real.exp 1) < u ∧
        ∀ x ≥ u, |Chebyshev.psi x - x| ≤ D * Real.sqrt x * Q (Real.log x) := by
  obtain ⟨u, hu, hs, hh⟩ := ray_transfer_start hq hd s
  have he : Real.exp 1 < 60 := by linarith only [Real.exp_one_lt_d9]
  refine ⟨u, (Real.exp_lt_exp.mpr he).trans_le hu, fun x hx => ?_⟩
  have hX := Real.sqrt_pos.mpr ((Real.exp_pos _).trans_le (hu.trans hx))
  rw [mul_right_comm D, ← div_le_iff₀ hX]
  linarith only [hf x (hs.trans hx), hh x hx, (abs_le.mp (psi_ray_unit (hu.trans hx))).2]

/-- For a real scale Q tending to infinity and any real C, the psi
bound above some endpoint for every D > C is equivalent to the same
leading coefficient condition for one nonnegative fixed-line integral.
Take intermediate coefficients to transfer in both directions.
This equivalence assumes no hypothesis on zeta zeros. -/
theorem psi_leading_iff_ray {Q : ℝ → ℝ} (hq : Filter.Tendsto Q Filter.atTop Filter.atTop) (C : ℝ) :
    (∀ D > C,
        ∃ s : ℝ,
          Real.exp (Real.exp 1) < s ∧
            ∀ x ≥ s, |Chebyshev.psi x - x| ≤ D * Real.sqrt x * Q (Real.log x)) ↔
      ∀ D > C, ∃ s : ℝ, Real.exp 60 ≤ s ∧ ∀ x ≥ s, psiRayPositive x ≤ D * Q (Real.log x) := by
  constructor
  · intro h D hd
    obtain ⟨K, hk, hkd⟩ := exists_between hd
    obtain ⟨_, _, he⟩ := h K hk
    exact ray_root_of_psi hq hkd he
  · intro h D hd
    obtain ⟨K, hk, hkd⟩ := exists_between hd
    obtain ⟨_, _, he⟩ := h K hk
    exact psi_of_ray_root hq hkd he

/-- At every divergent scale Q, existence of a positive coefficient
for the pointwise psi bound on an inclusive ray is equivalent to
existence of such a coefficient for a single nonnegative function
of the fixed covariance. Increase the coefficient by one in each
direction. No zero conjecture is required. -/
theorem psi_growth_iff_ray {Q : ℝ → ℝ} (hq : Filter.Tendsto Q Filter.atTop Filter.atTop) :
    (∃ C : ℝ,
        0 < C ∧
          ∃ s : ℝ,
            Real.exp (Real.exp 1) < s ∧
              ∀ x ≥ s, |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Q (Real.log x)) ↔
      ∃ C : ℝ,
        0 < C ∧ ∃ s : ℝ, Real.exp 60 ≤ s ∧ ∀ x ≥ s, psiRayPositive x ≤ C * Q (Real.log x) := by
  constructor
  · rintro ⟨C, hc, _, _, he⟩
    exact ⟨C + 1, add_pos hc zero_lt_one, ray_root_of_psi hq (lt_add_one C) he⟩
  · rintro ⟨C, hc, _, _, he⟩
    exact ⟨C + 1, add_pos hc zero_lt_one, psi_of_ray_root hq (lt_add_one C) he⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
