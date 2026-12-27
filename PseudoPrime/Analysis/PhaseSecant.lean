/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A centered secant for a finite real trigonometric sum -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- For a weight m and frequency g, take the real critical-line
phase m g Re(exp(iug)/(1/2+ig)). This expression uses only real
operations and supplies the oscillating part of the centered secant. -/
noncomputable def phaseWave (m g u : ℝ) : ℝ :=
  m * g * (g * Real.sin (u * g) + 1 / 2 * Real.cos (u * g)) / (1 / 4 + g ^ 2)

/-- For all real m,g and values s,c, differentiating the difference
of the weighted sine and the wave leaves half the wave. Clear the
strictly positive constant denominator and check the polynomial identity. -/
private theorem phase_deriv_algebra (m g s c : ℝ) :
    m * (c * (1 * g)) - m * g * (g * (c * (1 * g)) + 1 / 2 * (-s * (1 * g))) / (1 / 4 + g ^ 2) =
      1 / 2 * (m * g * (g * s + 1 / 2 * c) / (1 / 4 + g ^ 2)) := by
  have hd : 1 / 4 + g ^ 2 ≠ 0 := ne_of_gt (by linarith only [sq_nonneg g])
  rw [← mul_div_assoc (1 / 2 : ℝ)]
  apply mul_right_cancel₀ hd
  rw [sub_mul, div_mul_cancel₀ _ hd, div_mul_cancel₀ _ hd]
  ring

/-- At each real u the derivative of m sin(ug) minus the wave is
one half of the wave. Differentiate sine and cosine separately and
collect the two contributions with a common constant denominator. -/
theorem hasDerivAt_sin_sub_phaseWave (m g u : ℝ) :
    HasDerivAt (fun t => m * Real.sin (t * g) - phaseWave m g t) (1 / 2 * phaseWave m g u) u := by
  have h := (hasDerivAt_id' u).mul_const g
  have h₁ := (h.sin.const_mul g).add (h.cos.const_mul (1 / 2))
  have h₂ := (h.sin.const_mul m).sub ((h₁.const_mul (m * g)).div_const (1 / 4 + g ^ 2))
  exact h₂.congr_deriv (phase_deriv_algebra m g (Real.sin (u * g)) (Real.cos (u * g)))

/-- For S and P with (S−P)'=P/2, the centered increment of S over
positive half-width h equals that of P plus h times an interior value
of P. The mean value theorem gives an exact identity even for closely
spaced frequencies in a finite trigonometric sum. -/
theorem phase_centered_secant {S P : ℝ → ℝ} (u : ℝ) {h : ℝ} (hh : 0 < h)
    (hd : ∀ t, HasDerivAt (fun z => S z - P z) (1 / 2 * P t) t) :
    ∃ t ∈ Set.Ioo (u - h) (u + h), S (u + h) - S (u - h) = P (u + h) - P (u - h) + h * P t := by
  have hlt : u - h < u + h := by linarith only [hh]
  have hc : Continuous (fun z => S z - P z) :=
    continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  obtain ⟨t, ht, he⟩ :=
    exists_hasDerivAt_eq_slope _ (fun z => 1 / 2 * P z) hlt hc.continuousOn (fun t _ => hd t)
  refine ⟨t, ht, ?_⟩
  linarith only [(eq_div_iff_mul_eq (sub_pos.mpr hlt).ne').mp he]

/-- Given (S−P)'=P/2, some point of every centered interval with
half-width h>0 has (2+h)|P| at least the absolute increment of S.
Bound the exact secant by its two endpoint terms and its interior
term, without any error depending on the number of frequencies. -/
theorem exists_phase_secant_large {S P : ℝ → ℝ} (u : ℝ) {h : ℝ} (hh : 0 < h)
    (hd : ∀ t, HasDerivAt (fun z => S z - P z) (1 / 2 * P t) t) :
    ∃ z ∈ Set.Icc (u - h) (u + h), |S (u + h) - S (u - h)| ≤ (2 + h) * |P z| := by
  obtain ⟨t, ht, he⟩ := phase_centered_secant u hh hd
  have hb := abs_add_le (P (u + h) - P (u - h)) (h * P t)
  rw [← he, abs_mul, abs_of_pos hh] at hb
  have hu := hb.trans (add_le_add (abs_sub _ _) (le_refl _))
  by_contra hn
  have hs : ∀ z ∈ Set.Icc (u - h) (u + h), (2 + h) * |P z| < |S (u + h) - S (u - h)| := fun z hz =>
    lt_of_not_ge (fun hx => hn ⟨z, hz, hx⟩)
  have hl := ht.1.le.trans ht.2.le
  linarith only [mul_le_mul_of_nonneg_left hu (add_nonneg zero_le_two hh.le),
    hs _ (Set.left_mem_Icc.mpr hl), hs _ (Set.right_mem_Icc.mpr hl),
    mul_lt_mul_of_pos_left (hs t ⟨ht.1.le, ht.2.le⟩) hh]

end PseudoPrime.Analysis
