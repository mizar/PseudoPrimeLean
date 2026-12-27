/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineTranslation
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineTranslation
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cell lower bounds for the untranslated refined mass -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The physical left endpoint of a convolution grid cell. -/
noncomputable def refinedConvKnot (j : ℕ) : ℝ :=
  (j : ℝ) / 10240 - 13 / 2

/-- The knots at indices 0, 66560 and 578560 are the left endpoint, origin and right
endpoint of the convolution grid. Evaluating the affine coordinate gives the common
limits for the base, tail and appendix mass integrals. -/
theorem refinedConvKnot_endpoints :
    refinedConvKnot 0 = -13 / 2 ∧ refinedConvKnot 66560 = 0 ∧ refinedConvKnot 578560 = 50 := by
  norm_num only [refinedConvKnot, Nat.cast_zero, Nat.cast_ofNat, and_self]

/-- The coarse cell contribution on the physical interval. On the negative
side the control values are clipped before evaluating the Bernstein cubic. -/
noncomputable def refinedBaseCell (clip : Bool) (j : ℕ) : ℝ :=
  let (a, b, c, d) := refinedSplineControls j
  let C (x : ℝ) := if clip then splineLowerControl x else x
  let q : ℝ := 6 * 10240 * (10 ^ 15) ^ 2
  ∫ u in refinedConvKnot j..refinedConvKnot (j + 1),
    Real.exp (-u / 2) * (cubicBernstein (C a) (C b) (C c) (C d) (10240 * (u + 13 / 2) - j) / q)

/-- Change to a unit cell and factor out its left endpoint weight.
The integral on the right uses the same exponential on every cell. -/
theorem refined_base_cell_unit (clip : Bool) (j : ℕ) :
    let (a, b, c, d) := refinedSplineControls j
    let C (x : ℝ) := if clip then splineLowerControl x else x
    refinedBaseCell clip j =
      Real.exp (-refinedConvKnot j / 2) *
          (∫ s in (0 : ℝ)..1, Real.exp (-s / 20480) * cubicBernstein (C a) (C b) (C c) (C d) s) /
        (6 * 10240 ^ 2 * (10 ^ 15) ^ 2) := by
  rcases hc : refinedSplineControls j with ⟨a, b, c, d⟩
  let C (x : ℝ) := if clip then splineLowerControl x else x
  let p := refinedConvKnot j
  let B := cubicBernstein (C a) (C b) (C c) (C d)
  let q : ℝ := 6 * 10240 * (10 ^ 15) ^ 2
  let f (u : ℝ) := Real.exp (-u / 2) * (B (10240 * (u + 13 / 2) - j) / q)
  have hp : refinedConvKnot (j + 1) = p + 1 / 10240 := by
    simp only [p, refinedConvKnot, Nat.cast_add, Nat.cast_one]
    ring
  have he := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1) f (1 / 10240) p
  simp only [mul_zero, mul_one, add_zero, smul_eq_mul] at he
  unfold refinedBaseCell
  rw [hc, hp]
  change
    (∫ u in p..p + 1 / 10240, f u) =
      Real.exp (-p / 2) * (∫ s in (0 : ℝ)..1, Real.exp (-s / 20480) * B s) /
        (6 * 10240 ^ 2 * (10 ^ 15) ^ 2)
  rw [← he]
  have hfun (s : ℝ) :
    f (p + 1 / 10240 * s) = (Real.exp (-p / 2) / q) * (Real.exp (-s / 20480) * B s) := by
    have hs : 10240 * (p + 1 / 10240 * s + 13 / 2) - (j : ℝ) = s := by
      dsimp only [p, refinedConvKnot]
      ring
    have hw : -(p + 1 / 10240 * s) / 2 = -p / 2 + -s / 20480 := by ring
    dsimp only [f]
    rw [hs, hw, Real.exp_add]
    ring
  simp only [hfun, intervalIntegral.integral_const_mul]
  dsimp only [q]
  ring

/-- The four shared moments of the cubic Bernstein basis on the unit
interval with exponential weight `exp(-s / 20480)`. -/
noncomputable def refinedBaseMoments : ℝ × ℝ × ℝ × ℝ :=
  ((∫ s in (0 : ℝ)..1, Real.exp (-s / 20480) * (1 - s) ^ 3),
    (∫ s in (0 : ℝ)..1, Real.exp (-s / 20480) * (3 * s * (1 - s) ^ 2)),
    (∫ s in (0 : ℝ)..1, Real.exp (-s / 20480) * (3 * s ^ 2 * (1 - s))),
    ∫ s in (0 : ℝ)..1, Real.exp (-s / 20480) * s ^ 3)

/-- A weighted cubic is evaluated by a linear combination of the four
shared moments. The coefficients may have either sign. -/
theorem refined_base_moment_eval (a b c d : ℝ) :
    let (A, B, C, D) := refinedBaseMoments
    (∫ s in (0 : ℝ)..1, Real.exp (-s / 20480) * cubicBernstein a b c d s) =
      a * A + b * B + c * C + d * D := by
  let p₀ (s : ℝ) := Real.exp (-s / 20480) * (1 - s) ^ 3
  let p₁ (s : ℝ) := Real.exp (-s / 20480) * (3 * s * (1 - s) ^ 2)
  let p₂ (s : ℝ) := Real.exp (-s / 20480) * (3 * s ^ 2 * (1 - s))
  let p₃ (s : ℝ) := Real.exp (-s / 20480) * s ^ 3
  have h₀ : Continuous (fun s ↦ a * p₀ s) := by
    dsimp only [p₀]; fun_prop
  have h₁ : Continuous (fun s ↦ b * p₁ s) := by
    dsimp only [p₁]; fun_prop
  have h₂ : Continuous (fun s ↦ c * p₂ s) := by
    dsimp only [p₂]; fun_prop
  have h₃ : Continuous (fun s ↦ d * p₃ s) := by
    dsimp only [p₃]; fun_prop
  have h₀₁ : Continuous (fun s ↦ a * p₀ s + b * p₁ s) := h₀.add h₁
  have h₀₁₂ : Continuous (fun s ↦ a * p₀ s + b * p₁ s + c * p₂ s) := h₀₁.add h₂
  have h (s : ℝ) :
    Real.exp (-s / 20480) * cubicBernstein a b c d s =
      a * p₀ s + b * p₁ s + c * p₂ s + d * p₃ s := by
    dsimp only [p₀, p₁, p₂, p₃, cubicBernstein]
    ring
  change
    (∫ s in (0 : ℝ)..1, Real.exp (-s / 20480) * cubicBernstein a b c d s) =
      a * (∫ s in (0 : ℝ)..1, p₀ s) + b * (∫ s in (0 : ℝ)..1, p₁ s) +
        c * (∫ s in (0 : ℝ)..1, p₂ s) +
        d * (∫ s in (0 : ℝ)..1, p₃ s)
  simp only [h]
  rw [intervalIntegral.integral_add (h₀₁₂.intervalIntegrable 0 1) (h₃.intervalIntegrable 0 1),
    intervalIntegral.integral_add (h₀₁.intervalIntegrable 0 1) (h₂.intervalIntegrable 0 1),
    intervalIntegral.integral_add (h₀.intervalIntegrable 0 1) (h₁.intervalIntegrable 0 1)]
  simp only [intervalIntegral.integral_const_mul]

/-- Evaluate a coarse cell using just its controls, its left endpoint
weight, and the four moments common to the entire grid. -/
theorem refined_base_cell_eval (clip : Bool) (j : ℕ) :
    let (a, b, c, d) := refinedSplineControls j
    let (A, B, C, D) := refinedBaseMoments
    let lower (x : ℝ) := if clip then splineLowerControl x else x
    refinedBaseCell clip j =
      Real.exp (-refinedConvKnot j / 2) * (lower a * A + lower b * B + lower c * C + lower d * D) /
        (6 * 10240 ^ 2 * (10 ^ 15) ^ 2) := by
  have h := refined_base_cell_unit clip j
  rcases hc : refinedSplineControls j with ⟨a, b, c, d⟩
  rw [hc] at h
  dsimp only at h ⊢
  rw [h, refined_base_moment_eval]
  rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
