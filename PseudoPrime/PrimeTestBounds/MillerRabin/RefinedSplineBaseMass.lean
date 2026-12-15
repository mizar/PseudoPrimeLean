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

/-- Each coarse contribution bounds the true weighted integral on its
cell. This includes the equality on the positive side and the clipped
Bernstein lower bound on the negative side. -/
theorem refined_base_cell_le (clip : Bool) {j : ℕ} (hj : j < 578560) :
    refinedBaseCell clip j ≤
      ∫ u in refinedConvKnot j..refinedConvKnot (j + 1),
        Real.exp (-u / 2) *
          (if clip then
            splineLowerControl (∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t))
          else ∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t)) := by
  let F (u : ℝ) := ∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t)
  let C (x : ℝ) := if clip then splineLowerControl x else x
  let q : ℝ := 6 * 10240 * (10 ^ 15) ^ 2
  have hq : 0 < q := by norm_num only [q]
  have hC : Continuous C := by
    cases clip <;> simp only [C, Bool.false_eq_true, ite_false, ite_true, splineLowerControl] <;>
      fun_prop
  rcases hc : refinedSplineControls j with ⟨a, b, c, d⟩
  have hj' : refinedConvKnot j ≤ refinedConvKnot (j + 1) := by
    simp only [refinedConvKnot, Nat.cast_add, Nat.cast_one]
    linarith only
  unfold refinedBaseCell
  rw [hc]
  change
    (∫ u in refinedConvKnot j..refinedConvKnot (j + 1),
        Real.exp (-u / 2) *
          (cubicBernstein (C a) (C b) (C c) (C d) (10240 * (u + 13 / 2) - j) / q)) ≤
      ∫ u in refinedConvKnot j..refinedConvKnot (j + 1), Real.exp (-u / 2) * C (F u)
  have hl :
    Continuous
      (fun u : ℝ ↦
        Real.exp (-u / 2) *
          (cubicBernstein (C a) (C b) (C c) (C d) (10240 * (u + 13 / 2) - j) / q)) := by
    unfold cubicBernstein
    fun_prop
  have hF : Continuous F := continuous_refined_self_convolution
  have hr : Continuous (fun u : ℝ ↦ Real.exp (-u / 2) * C (F u)) := by fun_prop
  refine
    intervalIntegral.integral_mono_on hj' (hl.intervalIntegrable _ _) (hr.intervalIntegrable _ _) ?_
  intro u hu
  let s := 10240 * (u + 13 / 2) - (j : ℝ)
  have hs₀ : 0 ≤ s := by
    have h := hu.1
    unfold refinedConvKnot at h
    dsimp only [s]
    linarith only [h]
  have hs₁ : s ≤ 1 := by
    have h := hu.2
    simp only [refinedConvKnot, Nat.cast_add, Nat.cast_one] at h
    dsimp only [s]
    linarith only [h]
  have he := integral_refined_spline_cell hj hs₀ hs₁
  rw [hc] at he
  dsimp only at he
  have hu' : ((j : ℝ) + s) / 10240 - 13 / 2 = u := by
    dsimp only [s]; ring
  rw [hu'] at he
  change F u = cubicBernstein a b c d s / q at he
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  change cubicBernstein (C a) (C b) (C c) (C d) s / q ≤ C (F u)
  rw [he]
  cases clip
  · rfl
  · have hscale (z : ℝ) : splineLowerControl (z / q) = splineLowerControl z / q := by
      unfold splineLowerControl
      rw [show -(z / q) / 3 = (-z / 3) / q by ring, min_div_div_right hq.le]
    change
      cubicBernstein (splineLowerControl a) (splineLowerControl b) (splineLowerControl c)
            (splineLowerControl d) s /
          q ≤
        splineLowerControl (cubicBernstein a b c d s / q)
    rw [hscale]
    exact div_le_div_of_nonneg_right (cubic_bernstein_lower _ _ _ _ _ ⟨hs₀, hs₁⟩) hq.le

/-- Summing the coarse Bernstein contributions across both sides of zero
gives a lower bound for the actual untranslated mass. All 578,560 cells
are included, and only the 66,560 negative-side cells are clipped. -/
theorem refined_base_mass_lower :
    (∑ j ∈ Finset.range 66560, refinedBaseCell true j) +
        (∑ j ∈ Finset.range 512000, refinedBaseCell false (66560 + j)) ≤
      splineTranslatedMass (fun u ↦ ∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t))
        (-13 / 2) 50 0 := by
  let F (u : ℝ) := ∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t)
  let g (u : ℝ) := Real.exp (-u / 2) * splineLowerControl (F u)
  let f (u : ℝ) := Real.exp (-u / 2) * F u
  have hF : Continuous F := continuous_refined_self_convolution
  have hg : Continuous g := by
    simp only [g, splineLowerControl]; fun_prop
  have hf : Continuous f := by
    dsimp only [f]; fun_prop
  let p (j : ℕ) := refinedConvKnot (66560 + j)
  obtain ⟨h₀, hz, hp₁⟩ := refinedConvKnot_endpoints
  have hp₀ : p 0 = 0 := hz
  change p 512000 = 50 at hp₁
  have hl :=
    intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (a :=
      refinedConvKnot) (n := 66560)
      (fun j _ ↦ hg.intervalIntegrable (refinedConvKnot j) (refinedConvKnot (j + 1)))
  have hr :=
    intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (a := p) (n :=
      512000) (fun j _ ↦ hf.intervalIntegrable (p j) (p (j + 1)))
  rw [h₀, hz] at hl
  rw [hp₀, hp₁] at hr
  unfold splineTranslatedMass
  simp only [add_zero, sub_zero]
  change _ ≤ (∫ u in (-13 / 2 : ℝ)..0, g u) + ∫ u in (0 : ℝ)..50, f u
  rw [← hl, ← hr]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j hj
    exact refined_base_cell_le true ((Finset.mem_range.mp hj).trans (by decide))
  · apply Finset.sum_le_sum
    intro j hj
    have hj' : 66560 + j < 578560 := Nat.add_lt_add_left (Finset.mem_range.mp hj) _
    simpa only [p, f, F, ← Nat.add_assoc, Bool.false_eq_true, ite_false] using
      refined_base_cell_le false hj'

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
