/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveZeroWindow
public import PseudoPrime.Analysis.PhaseResonance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Real oscillations of the positive zero head -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For any real m,g,u and positive s, dividing a scaled real
projection by s gives the wave of phase ug. Cancel s in the real
coefficient, so the subsequent proof never divides by a frequency. -/
private theorem phase_wave_scale (m g u : ℝ) {s : ℝ} (hs : 0 < s) :
    m * ((s * Real.cos (u * g) * (1 / 2) + s * Real.sin (u * g) * g) / (1 / 2 * (1 / 2) + g * g)) *
          g /
        s =
      Analysis.phaseWave m g u := by
  rw [Analysis.phaseWave, div_eq_iff hs.ne']
  ring

/-- At real log base u and a critical exponent with imaginary part g,
the complex power separates into a positive scale and a unit phase.
Use the existing factorization and log(exp u)=u. -/
private theorem critical_exp_power (u : ℝ) {ρ : ℂ} (hr : ρ.re = 1 / 2) :
    (Real.exp u : ℂ) ^ ρ =
      (Real.sqrt (Real.exp u) : ℂ) * Complex.exp ((u * ρ.im : ℝ) * Complex.I) := by
  have h := cpow_critical_phase (Real.exp_pos u) ρ.im
  have he := Complex.re_add_im ρ
  rw [hr] at he
  rw [he, Real.log_exp, mul_comm ρ.im] at h
  exact h

/-- For a positive zero through a nonnegative cutoff T under RH,
the normalized coefficient at exp u is the real wave with the same
multiplicity. Expand the complex division after separating its scale. -/
theorem positivePhase_exp (hRH : RiemannHypothesis) {T : ℝ} (ht : 0 ≤ T) {ρ : ℂ}
    (hz : ρ ∈ positiveZeros T) (u : ℝ) :
    positivePhase (Real.exp u) ρ = Analysis.phaseWave (riemannZetaZeroMultiplicity ρ) ρ.im u := by
  have h := (mem_positiveZeros ht).mp hz
  have hr :=
    RiemannXi.xi_zero_re_eq_half_of_riemannHypothesis hRH
      (RiemannXi.xi_zero_of_zeta_zero_of_re_nonneg h.1 h.2.1)
  rw [positivePhase, critical_exp_power u hr, Complex.div_re, Complex.normSq_apply, hr, ← add_div]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, sub_zero, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact phase_wave_scale _ _ _ (Real.sqrt_pos.mpr (Real.exp_pos _))

/-- On RH the phase sum up to T≥0 at base exp u is the finite wave
sum on the subtype of positive zeros with the analytic multiplicities.
The subtype exposes only the distinct frequencies to the power bound. -/
theorem positivePhaseSum_exp (hRH : RiemannHypothesis) {T : ℝ} (ht : 0 ≤ T) (u : ℝ) :
    positivePhaseSum (Real.exp u) T =
      Analysis.phaseWaveSum (fun ρ : positiveZeros T => (riemannZetaZeroMultiplicity ρ.val : ℝ))
        (fun ρ => ρ.val.im) u := by
  rw [positivePhaseSum, ← Finset.sum_coe_sort, Analysis.phaseWaveSum]
  exact Finset.sum_congr rfl (fun ρ _ => positivePhase_exp hRH ht ρ.property u)

/-- Each distinct positive zero contributes at least one to the count.
Its imaginary part excludes the pole and the existing analytic
multiplicity theorem then supplies the termwise inequality. -/
theorem positiveZeros_card_le_count (hRH : RiemannHypothesis) {T : ℝ} (ht : 0 ≤ T) :
    ((positiveZeros T).card : ℝ) ≤ positiveZeroCount T := by
  rw [← sum_positiveZeros_eq_count hRH ht, ← mul_one (((positiveZeros T).card : ℝ)), ← nsmul_eq_mul,
    ← Finset.sum_const]
  refine Finset.sum_le_sum (fun ρ hρ => ?_)
  have h := (mem_positiveZeros ht).mp hρ
  have hne : ρ ≠ 1 := fun he => h.2.2.1.ne' (by rw [he, Complex.one_im])
  rw [← Nat.cast_one (R := ℝ), Nat.cast_le]
  exact riemannZetaZeroMultiplicity_pos hne h.1

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
