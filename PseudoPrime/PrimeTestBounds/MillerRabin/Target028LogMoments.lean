/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Logarithmic moments for the reflected Euler series -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The nonnegative logarithmic moment with exponent `79/50`. Its natural
values form the scalar series in the reflected Euler term. -/
noncomputable def target028LogMoment (k : ℕ) (x : ℝ) : ℝ :=
  Real.log x ^ k * x ^ (-(79 / 50 : ℝ))

/-- Logarithmic substitution transforms the moment into a Gamma density of
rate `29/50`. The powers combine at every positive argument. -/
theorem target028_log_moment_change (k : ℕ) {x : ℝ} (hx : 0 < x) :
    x⁻¹ * (Real.log x ^ k * Real.exp (-((29 / 50 : ℝ) * Real.log x))) = target028LogMoment k x := by
  rw [show -((29 / 50 : ℝ) * Real.log x) = Real.log x * (-(29 / 50 : ℝ)) by ring, ←
    Real.rpow_def_of_pos hx, ← Real.rpow_neg_one]
  dsimp only [target028LogMoment]
  have he : (-1 : ℝ) + (-(29 / 50 : ℝ)) = -(79 / 50 : ℝ) := by norm_num only
  calc
    _ = Real.log x ^ k * (x ^ (-1 : ℝ) * x ^ (-(29 / 50 : ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add hx, he]

/-- Every natural logarithmic moment is integrable above one. Apply the
integrability of the Gamma density after the logarithmic substitution. -/
theorem target028_log_moment_integrable (k : ℕ) :
    MeasureTheory.IntegrableOn (target028LogMoment k) (Set.Ioi 1) := by
  have hi :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k : ℝ)) (p := 1) (b := (29 / 50 : ℝ))
      (by
        have h : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith only [h])
      (by norm_num only) (by norm_num only)
  have hi' :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-((29 / 50 : ℝ) * t)))
      (Set.Ioi 0) := by
    change
      MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ t ^ ((k : ℕ) : ℝ) * Real.exp (-(29 / 50 : ℝ) * t ^ (1 : ℝ))) _ at hi
    simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using hi
  have h :=
    (MeasureTheory.integrableOn_comp_log_Ioi (fun t : ℝ ↦ t ^ k * Real.exp (-((29 / 50 : ℝ) * t)))
          (a := 1) zero_lt_one).2
      (by simpa only [Real.log_one] using hi')
  apply h.congr_fun _ measurableSet_Ioi
  intro x hx
  simpa only [smul_eq_mul] using target028_log_moment_change k (lt_trans zero_lt_one hx)

end PseudoPrime.PrimeTestBounds.MillerRabin
