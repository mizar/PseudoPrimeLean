/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandRestore
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandChoice

/-! # Evaluate the auxiliary solutions on affine pieces -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Scaled terminal solutions and slopes at t, with common right
endpoint 16. The factors remove all divisions from the driving terms. -/
noncomputable def bandState (f : ℝ → ℝ) (a t : ℝ) : BandState :=
  let u := bandSolve f a 16
  ⟨a ^ 2 * u t, a ^ 2 * bandSlope f a 16 t,
    a ^ 4 * bandSolve u a 16 t, a ^ 4 * bandSlope u a 16 t⟩

/-- At the terminal endpoint both integrals are empty at each stage. -/
theorem band_state_end (f : ℝ → ℝ) (a : ℝ) :
    bandState f a 16 = ⟨0, 0, 0, 0⟩ := by
  simp only [bandState, bandSolve, bandSlope, bandMoment, intervalIntegral.integral_same,
    mul_zero, sub_zero, zero_div]

/-- The coefficient combination recovers the actual correction
after undoing the two positive scaling factors. -/
theorem band_state_value (f : ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) (c d t : ℝ) :
    bandCorrection f a c d t =
      c * ((bandState f a t).v / a ^ 4) - d * ((bandState f a t).u / a ^ 2) := by
  simp only [bandCorrection, bandResponse, bandState, mul_div_cancel_left₀ _ (pow_ne_zero _ ha),
    neg_mul, sub_eq_add_neg]

/-- On a closed interval where f is affine, subtract its affine
extension before differentiating. This avoids differentiability
assumptions at knots and gives the exact backward recurrence. -/
theorem band_state_back {l r a b m : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (ha : a ≠ 0)
    (hl : l ≤ r) (he : ∀ t ∈ Set.Icc l r, f t = b - (r - t) * m) :
    bandState f a l = (bandState f a r).back (a ^ 2) (r - l)
      (Real.cos ((r - l) * a)) (Real.sin ((r - l) * a) / a) b m := by
  let u := bandSolve f a 16
  have hu : Continuous u := continuous_iff_continuousAt.mpr
    (fun x ↦ (bandSolve_deriv hf ha 16 x).continuousAt)
  let g := fun t ↦ b - (r - t) * m
  have hg : ∀ t, HasDerivAt g m t := by
    intro t
    convert! ((((hasDerivAt_id' t).const_sub r).mul_const m).const_sub b) using 1
    ring
  let A := fun t ↦ (bandState f a t).u - g t
  let B := fun t ↦ (bandState f a t).x - m
  let C := fun t ↦ (bandState f a t).v - g t
  let D := fun t ↦ (bandState f a t).y - m
  have hA : ∀ t ∈ Set.Icc l r, HasDerivAt A (B t) t :=
    fun t _ ↦ ((bandSolve_deriv hf ha 16 t).const_mul (a ^ 2)).sub (hg t)
  have hB : ∀ t ∈ Set.Icc l r, HasDerivAt B (-(a ^ 2) * A t) t := by
    intro t ht
    convert! ((bandSlope_deriv hf ha 16 t).const_mul (a ^ 2)).sub_const m using 1
    dsimp only [A, bandState, g]
    rw [he t ht]
    ring
  have hC : ∀ t ∈ Set.Icc l r, HasDerivAt C (D t) t :=
    fun t _ ↦ ((bandSolve_deriv hu ha 16 t).const_mul (a ^ 4)).sub (hg t)
  have hD : ∀ t ∈ Set.Icc l r, HasDerivAt D (a ^ 2 * (A t - C t)) t := by
    intro t ht
    convert! ((bandSlope_deriv hu ha 16 t).const_mul (a ^ 4)).sub_const m using 1
    dsimp only [A, C, bandState, u]
    ring
  simpa only [bandRestore, A, B, C, D, g, sub_self, zero_mul, sub_zero,
    sub_add_cancel] using band_restore hl ha hA hB hC hD b m

end PseudoPrime.PrimeTestBounds.MillerRabin
