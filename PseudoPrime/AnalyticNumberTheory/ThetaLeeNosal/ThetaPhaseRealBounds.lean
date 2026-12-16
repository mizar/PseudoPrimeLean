/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaSharedCover
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaSharedComparison
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SincSmoothingWidth
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100Signs
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroCount100PhaseRH
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaFiniteGridApprox
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroHeadPhase
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevLowerMidpoint

/-! # The normalized midpoint bound from shared phase estimates -/

public section

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The common quadratic and the increasing cap control every shifted
phase argument in the band from 17.5 to 22. -/
theorem phaseBand_signed_bound (g : Fin 29 → ℝ) (hp : ∀ j, 0 ≤ g j)
    (hl : RiemannZeta.LowZero100LowerBounds g) (hu : RiemannZeta.LowZero100UpperBounds g) {L : ℝ}
    (hL : 35 / 2 ≤ L) (hR : L ≤ 22) :
    ∀ v ∈ Set.Icc (L - 1 / 2800) L,
      let q := 2 * L / 7 - 2 / 3
      let A := L / 2 - Real.log (Real.pi * q)
      q / 2 + max 0 (RiemannZeta.zeroHeadPhase g v) + (A ^ 2 + 3 / 2 * A + 3 / 2) / (2 * Real.pi) -
          404 / 5000 ≤
        L * (L - Real.log L) / (8 * Real.pi) := by
  intro v hv q A
  have hm : v ∈ Set.Icc (((17919 / 1024 : ℚ) : ℝ)) (((22528 / 1024 : ℚ) : ℝ)) := by
    norm_num only [Rat.cast_div, Rat.cast_ofNat, Set.mem_Icc]
    exact ⟨by linarith only [hv.1, hL], by linarith only [hv.2, hR]⟩
  have hc := shared_phase_cover g hp hl hu v hm
  have he : phaseCap v ≤ phaseCap L := by
    unfold phaseCap
    linarith only [hv.2]
  exact
    (sub_le_sub_right (add_le_add_left (add_le_add_right (hc.trans he) _) _) _).trans
      (shared_quadratic hL hR)

/-- The actual signed height-100 midpoint sum, normalized by the square root
of the right endpoint, satisfies the shared phase inequality throughout the band. -/
theorem phaseBand_midpoint (hRH : RiemannHypothesis) {L : ℝ} (hl : 35 / 2 ≤ L) (hu : L ≤ 22) :
    let x := Real.exp L
    let q := 2 * L / 7 - 2 / 3
    let d := q / Real.exp (L / 2)
    let m := (x * (1 - d) + x) / 2
    let A := L / 2 - Real.log (Real.pi * q)
    q / 2 + RiemannZeta.lowerMidpointSum m / Real.sqrt x +
          (A ^ 2 + 3 / 2 * A + 3 / 2) / (2 * Real.pi) -
        404 / 5000 ≤
      L * (L - Real.log L) / (8 * Real.pi) := by
  intro x q d m A
  obtain ⟨g, hg, hp, hh, hz, hlo, hhi⟩ :=
    RiemannZeta.low_zero_100_of_signs RiemannZeta.low_zero_100_sign_changes
  have hd : 0 < d ∧ d ≤ 13 / 18300 := RiemannZeta.sinc_relative_width hl
  have hx : 0 < x := Real.exp_pos L
  have ha : 0 < 1 - d := by linarith only [hd.2]
  have hm : 0 < m := half_pos (add_pos (mul_pos hx ha) hx)
  have hmx : m ≤ x := by
    dsimp only [m]; nlinarith only [mul_nonneg hx.le hd.1.le]
  have hphase :=
    RiemannZeta.zero_head_phase_of_count hRH (by norm_num only : (0 : ℝ) ≤ 100) hm g hg.injective hp
      hh hz ((RiemannZeta.zero_count_100_le_58_of_RH hRH).trans (by norm_num only [Nat.cast_ofNat]))
  have hv := RiemannZeta.sinc_midpoint_mem_cell hl (Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
  have hc := phaseBand_signed_bound g (fun j ↦ (hp j).le) hlo hhi hl hu (Real.log m) hv
  let k := RiemannZeta.zeroHeadPhase g (Real.log m)
  have hk : RiemannZeta.lowerMidpointSum m / Real.sqrt x ≤ max 0 k := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hx)).mpr
    rw [RiemannZeta.lowerMidpointSum, hphase, mul_comm (max 0 k)]
    exact
      (mul_le_mul_of_nonneg_left (le_max_right 0 k) (Real.sqrt_nonneg m)).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmx) (le_max_left 0 k))
  exact (sub_le_sub_right (add_le_add_left (add_le_add_right hk _) _) _).trans hc

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
