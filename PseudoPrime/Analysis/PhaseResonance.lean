/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.PhaseCosine
public import PseudoPrime.Analysis.PhaseSecant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Transferring a cosine resonance to a real phase sum -/

@[expose] public section

namespace PseudoPrime.Analysis

variable {ι : Type*} [Fintype ι]

/-- At log argument u, sum the real critical-line waves of frequencies
g and weights m. This finite real form will agree with the phase sum
over positive ordinates when m stores their multiplicities. -/
noncomputable def phaseWaveSum (m g : ι → ℝ) (u : ℝ) : ℝ :=
  ∑ i, phaseWave (m i) (g i) u

/-- For any real m and g, the derivative of the sine sum minus the wave
sum is half the latter. Apply the single-wave identity term by term,
providing the derivative needed for the centered secant. -/
private theorem hasDerivAt_sine_sub_wave (m g : ι → ℝ) (u : ℝ) :
    HasDerivAt (fun z => (∑ i, m i * Real.sin (z * g i)) - phaseWaveSum m g z)
      (1 / 2 * phaseWaveSum m g u) u := by
  simp only [phaseWaveSum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact HasDerivAt.fun_sum (fun i _ => hasDerivAt_sin_sub_phaseWave (m i) (g i) u)

/-- The centered increment of a finite sine sum at u with half-width
h equals twice the cosine sum at u with modified weights. Use the
addition formulas to exhibit nonnegative coefficients when 0≤hg≤π. -/
private theorem sine_increment_cosine (m g : ι → ℝ) (u h : ℝ) :
    (∑ i, m i * Real.sin ((u + h) * g i)) - (∑ i, m i * Real.sin ((u - h) * g i)) =
      2 * phaseCosine (fun i => m i * Real.sin (h * g i)) g u := by
  rw [← Finset.sum_sub_distrib, phaseCosine, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [add_mul, sub_mul, Real.sin_add, Real.sin_sub]
  ring

/-- For any real weights and frequencies and h>0, a point within h
of u realizes twice the absolute weighted cosine value up to the
factor 2+h. Combine the sine increment and the centered secant. -/
theorem exists_phaseWaveSum_large (m g : ι → ℝ) (u : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ z ∈ Set.Icc (u - h) (u + h),
      2 * |phaseCosine (fun i => m i * Real.sin (h * g i)) g u| ≤
        (2 + h) * |phaseWaveSum m g z| := by
  obtain ⟨z, hz, hw⟩ := exists_phase_secant_large u hh (hasDerivAt_sine_sub_wave m g)
  rw [sine_increment_cosine, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at hw
  exact ⟨z, hz, hw⟩

/-- Suppose the modified weights m sin(hg) are nonnegative of total
B>0 and h>0. For D = 2 binomial(2n+k−1,k), some 1≤d≤D has a point
z within h of dq with B^(2k) < D ((1+h/2)|P(z)|)^(2k). Combine the
power estimate for cosine sums with the exact secant transfer. -/
theorem exists_phaseWaveSum_power (m g : ι → ℝ) (q : ℝ) {h : ℝ} (hh : 0 < h)
    (hb : ∀ i, 0 ≤ m i * Real.sin (h * g i)) (hs : 0 < ∑ i, m i * Real.sin (h * g i)) (k : ℕ) :
    ∃ d : ℕ,
      1 ≤ d ∧
        d ≤ phaseLagLimit (2 * Fintype.card ι) k ∧
        ∃ z ∈ Set.Icc (d * q - h) (d * q + h),
          (∑ i, m i * Real.sin (h * g i)) ^ (k * 2) <
            (phaseLagLimit (2 * Fintype.card ι) k : ℝ) *
              ((1 + h / 2) * |phaseWaveSum m g z|) ^ (k * 2) := by
  let b := fun i => m i * Real.sin (h * g i)
  obtain ⟨d, hd, hu, hc⟩ := exists_cosine_power_lag b g q hb hs k
  obtain ⟨z, hz, hw⟩ := exists_phaseWaveSum_large m g (d * q) hh
  have ht : |phaseCosine b g (d * q)| ≤ (1 + h / 2) * |phaseWaveSum m g z| := by
    dsimp only [b]
    linarith only [hw]
  refine ⟨d, hd, hu, z, hz, hc.trans_le ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht _) (Nat.cast_nonneg _)

end PseudoPrime.Analysis
