/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannXi.ZeroMass
public import PseudoPrime.AnalyticNumberTheory.General.EntireHadamard
public import PseudoPrime.AnalyticNumberTheory.General.EntirePowerZeroMass
public import PseudoPrime.AnalyticNumberTheory.General.EntireOrder
public import PseudoPrime.AnalyticNumberTheory.General.ShiftedZeroBounds

/-!
# Centered Hadamard expansion and power mass of the Riemann xi function

The entire xi function supplies the zero contribution to shifted zeta formulas.
Its order-one envelope gives regularized power-mass convergence without RH.
Under RH, critical-line separation gives the shifted mass bounds and centered
logarithmic-derivative expansions used in Mellin inversion.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannXi

/-- For t >= 1, absorb the xi growth envelope's additive constant and shift by four
into a positive multiple of (t+3) log(t+3). Compare the shifted arguments and logarithms.
This puts the existing xi envelope into the standard order-at-most-one criterion. -/
private theorem xi_log_growth_le_standard_envelope {t : ℝ} (ht : 1 ≤ t) :
    xiOrderOneGrowthConstant + 2 * (t + 4) * Real.log (t + 4) ≤
      (|xiOrderOneGrowthConstant| + 9) * ((t + 3) * Real.log (t + 3)) := by
  have ht3 : 0 < t + 3 := by linarith only [ht]
  have hl :=
    Real.log_le_log (show (0 : ℝ) < 2 by norm_num only) (show (2 : ℝ) ≤ t + 3 by linarith only [ht])
  have h2 := Real.log_two_gt_d9
  norm_num only at h2
  have hl0 : 0 ≤ Real.log (t + 3) := by linarith only [hl, h2]
  have hP : 1 ≤ (t + 3) * Real.log (t + 3) := by
    have hm := mul_le_mul_of_nonneg_left hl ht3.le
    nlinarith only [hm, ht, h2]
  have hshift : t + 4 ≤ 2 * (t + 3) := by linarith only [ht]
  have hlog : Real.log (t + 4) ≤ 2 * Real.log (t + 3) := by
    have h := Real.log_le_log (show 0 < t + 4 by linarith only [ht]) hshift
    rw [Real.log_mul (by norm_num only : (2 : ℝ) ≠ 0) ht3.ne'] at h
    linarith only [h, hl]
  have hm :=
    mul_le_mul hshift hlog (Real.log_nonneg (show 1 ≤ t + 4 by linarith only [ht]))
      (show 0 ≤ 2 * (t + 3) by linarith only [ht])
  have hC := (le_abs_self xiOrderOneGrowthConstant).trans (le_mul_of_one_le_right (abs_nonneg _) hP)
  nlinarith only [hm, hC, hP]

/-- The entire Riemann xi function has order at most one in the exponential-bound sense.
The existing global xi envelope is O(t log t) in its exponent; absorb its constants and
apply the general logarithmic growth criterion. This supplies arbitrary power-mass
convergence and the centered Hadamard expansion without assuming RH. -/
theorem hasOrderAtMostOne_riemannXi : General.HasOrderAtMostOne riemannXi := by
  apply
    General.hasOrderAtMostOne_of_exp_norm_mul_log_bound riemannXi
      (show 0 < |xiOrderOneGrowthConstant| + 9 by
        linarith only [abs_nonneg xiOrderOneGrowthConstant])
  intro s hs
  exact
    (norm_riemannXi_le_xiOrderOneBound s).trans
      ((xiOrderOneBound_le_exp_orderOne hs).trans
        (Real.exp_le_exp.mpr (xi_log_growth_le_standard_envelope hs)))

/-- For every real p > 1, the xi zero multiplicities divided by (1+norm rho)^p
form a summable family over all complex points. Nonzeros have multiplicity zero.
Apply the order-one growth bound with exponent (1+p)/2 and the general dyadic Jensen
estimate. This gives the three-halves majorant for shifted zero Mellin integration. -/
theorem summable_regularPowerZeroWeight_riemannXi {p : ℝ} (hp : 1 < p) :
    Summable (General.regularPowerZeroWeight riemannXi p) := by
  have h0 : riemannXi 0 ≠ 0 := by
    rw [riemannXi_zero]
    norm_num only
  obtain ⟨C, hC, hg⟩ :=
    General.exists_exp_bound_of_orderAtMostOne differentiable_riemannXi.continuous
      hasOrderAtMostOne_riemannXi (show (1 : ℝ) < (1 + p) / 2 by linarith only [hp])
  exact
    General.summable_regularPowerZeroWeight differentiable_riemannXi h0 hC (by linarith only [hp])
      (zero_lt_one.trans hp) (by linarith only [hp]) hg

/-- A complex zero of the entire xi function, together with the proof that its value is zero.
The subtype records only the zero equation; analytic order supplies multiplicity
in sums. Under RH every such zero has real part one half.
The subtype indexes the centered resolvent and shifted residue sums. -/
abbrev Zero :=
  { ρ : ℂ // riemannXi ρ = 0 }

/-- Under RH, the inverse-square xi zero mass is summable on the zero subtype.
Restrict the existing all-point mass and identify the complex norm square.
This is the absolute majorant for the genus-one series. -/
theorem summable_inverse_square_mass_RH (hRH : RiemannHypothesis) :
    Summable (fun ρ : Zero ↦ (riemannXiZeroMultiplicity (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
  have h := (summable_zeroMultiplicityInvNormSq_RH hRH).subtype (fun z : ℂ ↦ riemannXi z = 0)
  change
    Summable
      (fun ρ : Zero ↦
        if riemannXi (ρ : ℂ) = 0 then
          (riemannXiZeroMultiplicity (ρ : ℂ) : ℝ) / Complex.normSq (ρ : ℂ)
        else 0) at h
  exact h.congr (fun ρ ↦ by rw [ite_eq_left ρ.property, Complex.normSq_eq_norm_sq])

/-- Wherever xi is nonzero its genus-one series sums to the difference
of the logarithmic derivatives at the argument and zero. The order-one
envelope and xi(0)=1/2 suffice for both convergence and the identity. -/
theorem hasSum_xi_genus {s : ℂ} (hs : riemannXi s ≠ 0) :
    HasSum (fun ρ : ℂ ↦ (analyticOrderNatAt riemannXi ρ : ℂ) * (1 / (s - ρ) + 1 / ρ))
      (logDeriv riemannXi s - logDeriv riemannXi 0) := by
  have h0 : riemannXi 0 ≠ 0 := by
    rw [riemannXi_zero]; norm_num only
  obtain ⟨C, hC, hg⟩ :=
    General.exists_exp_bound_of_orderAtMostOne differentiable_riemannXi.continuous
      hasOrderAtMostOne_riemannXi (show (1 : ℝ) < 3 / 2 by norm_num only)
  exact
    General.hasSum_centered_genus differentiable_riemannXi h0 hC
      (show (0 : ℝ) ≤ 3 / 2 by norm_num only) (show (3 / 2 : ℝ) < 2 by norm_num only) hg hs

end PseudoPrime.AnalyticNumberTheory.RiemannXi
