/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevIntegratedCompare194
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevPsiIntegrated194RH
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevPsiIntegratedImprovedRH
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevPsiSimple33Main

/-! # Elementary RH ψ supply using the reciprocal constant 0.33 -/

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The canonical integrated estimate with constant 0.33 yields the
elementary normalized ψ bound from logarithmic height `97/5`. The proof
uses the general integrated estimate and its table-free reciprocal constant. -/
public theorem psi_error_le_simple33 (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 < x)
    (hL : (97 / 5 : ℝ) ≤ Real.log x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ simplePsiLog33 (Real.log x) := by
  let L := Real.log x
  change (97 / 5 : ℝ) ≤ L at hL
  let s := Real.exp (L / 2)
  let q := 5 * L / (6 * Real.pi)
  let δ := q / s
  have hs : 0 < s := Real.exp_pos _
  have hex : Real.exp L = x := Real.exp_log hx
  have hsx : s ^ 2 = x := by
    dsimp only [s]
    rw [pow_two, ← Real.exp_add, show L / 2 + L / 2 = L by ring, hex]
  have hroot : Real.sqrt x = s := by rw [← hsx, Real.sqrt_sq hs.le]
  obtain ⟨hd, hd2, hT, hleft⟩ := integrated_smoothing_conditions hL
  change 1 < Real.exp L - Real.exp L * δ at hleft
  rw [hex] at hleft
  have h := psi_error_integrated_thirty_three hRH (δ := δ) hx hd hd2 hleft hT
  have hlog := integrated_cutoff_log_arg hL
  change (2 / δ) / (2 * Real.pi) = s / (5 * L / 6) at hlog
  have hlog' : Real.log ((2 / δ) / (2 * Real.pi)) = L / 2 - Real.log (5 * L / 6) := by
    rw [hlog, Real.log_div hs.ne' (show 5 * L / 6 ≠ 0 by linarith only [hL])]
    dsimp only [s]
    rw [Real.log_exp]
  have hq : s * δ = q := by
    dsimp only [δ]
    exact mul_div_cancel₀ _ hs.ne'
  rw [hlog', hroot, hq,
    show x * δ * s = q * Real.exp L by rw [hex, mul_assoc, mul_comm δ s, hq, mul_comm]] at h
  have hrem := integrated_envelope_remainder_le hL
  have hδ := (integrated_scale_conditions hL).2.2.2.1
  change δ ≤ 1 / 2000 at hδ
  unfold integratedPsiEnvelope at hrem
  change |Chebyshev.psi x - x| / Real.sqrt x ≤ simplePsiLog33 L
  rw [hroot]
  unfold simplePsiLog33
  dsimp only at hrem
  dsimp only [δ, q, s] at h hδ ⊢
  linarith only [h, hrem, hδ]

/-- The low-zero-table-free elementary formula reaches the Lee–Nosal target
with strict margin `1/200` for logarithmic arguments at least `45/2`. -/
public theorem psi_error_lt_leeNosal_225 (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 < x)
    (hL : (45 / 2 : ℝ) ≤ Real.log x) :
    |Chebyshev.psi x - x| / Real.sqrt x < leeNosalPsiLog (Real.log x) - 1 / 200 := by
  have hbase := (by norm_num only : (97 / 5 : ℝ) ≤ 45 / 2).trans hL
  exact (psi_error_le_simple33 hRH hx hbase).trans_lt (simplePsiLog33_lt_target hL)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
