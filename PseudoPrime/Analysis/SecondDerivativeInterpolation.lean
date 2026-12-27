/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic

/-! # Lower bounds between samples from an upper bound on the second derivative

Subtracting a quadratic makes the function concave. Its chord controls the loss between
two lower-certified endpoints by one eighth of the second-derivative bound times the
squared interval length.
-/

@[expose] public section

namespace PseudoPrime.Analysis

/-- On [a,b], subtracting M x²/2 from a twice differentiable function with f''≤M
produces a concave function. Compute the two corrected derivatives and apply the
second-derivative criterion. This supplies the chord used in sample interpolation. -/
theorem concaveOn_quadratic_correction {f f' f'' : ℝ → ℝ} {a b M : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x) (hb : ∀ x ∈ Set.Icc a b, f'' x ≤ M) :
    ConcaveOn ℝ (Set.Icc a b) (fun x ↦ f x - M / 2 * x ^ 2) := by
  have hg (x : ℝ) (hx : x ∈ Set.Icc a b) :
    HasDerivAt (fun y ↦ f y - M / 2 * y ^ 2) (f' x - M * x) x := by
    have h := (hf x hx).sub (((hasDerivAt_id x).pow 2).const_mul (M / 2))
    have hd : f' x - M / 2 * ((2 : ℝ) * x ^ (2 - 1) * 1) = f' x - M * x := by ring
    convert h.congr_deriv hd using 1
    ext y
    rfl
  have hg' (x : ℝ) (hx : x ∈ Set.Icc a b) : HasDerivAt (fun y ↦ f' y - M * y) (f'' x - M) x := by
    convert (hf' x hx).sub ((hasDerivAt_id x).const_mul M) using 1
    · ext y
      rfl
    · simp only [mul_one]
  apply
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc a b)
      (fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ (hg' x (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  exact sub_nonpos.mpr (hb x (interior_subset hx))

/-- If f(x)-M x²/2 is concave on [a,b] with M≥0 and both endpoint values are at least c,
every convex combination has value at least c-M(b-a)²/8. The chord formula and
u(1-u)≤1/4 give the worst-case loss. This needs no differentiability hypothesis. -/
theorem lower_bound_of_concave_quadratic {f : ℝ → ℝ} {a b M c u : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hc : ConcaveOn ℝ (Set.Icc a b) (fun x ↦ f x - M / 2 * x ^ 2)) (ha : c ≤ f a) (hb : c ≤ f b)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) : c - M * (b - a) ^ 2 / 8 ≤ f ((1 - u) * a + u * b) := by
  have hleft := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu1)
  have hright := mul_le_mul_of_nonneg_left hb hu
  have hweighted : c ≤ (1 - u) * f a + u * f b := by nlinarith only [hleft, hright]
  have hchord :=
    hc.2 (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) (sub_nonneg.mpr hu1) hu
      (by ring : 1 - u + u = 1)
  simp only [smul_eq_mul] at hchord
  have huquarter : u * (1 - u) ≤ 1 / 4 := by nlinarith only [sq_nonneg (u - 1 / 2)]
  have herror :=
    mul_le_mul_of_nonneg_left huquarter
      (show 0 ≤ M / 2 * (b - a) ^ 2 from
        mul_nonneg (div_nonneg hM (by norm_num only)) (sq_nonneg (b - a)))
  nlinarith only [hweighted, hchord, herror]

/-- Given two derivatives and f''≤M on [a,b], with M≥0 and endpoint lower bound c,
the value at any convex combination is at least c-M(b-a)²/8. Quadratic correction
reduces the claim to concavity. The bound supports rigorous finite sample certificates. -/
theorem lower_bound_of_second_deriv_le {f f' f'' : ℝ → ℝ} {a b M c u : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x) (hbound : ∀ x ∈ Set.Icc a b, f'' x ≤ M)
    (ha : c ≤ f a) (hb : c ≤ f b) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    c - M * (b - a) ^ 2 / 8 ≤ f ((1 - u) * a + u * b) := by
  exact
    lower_bound_of_concave_quadratic hab hM (concaveOn_quadratic_correction hf hf' hbound) ha hb hu
      hu1

/-- On a nondegenerate interval [a,b], a second-derivative upper bound M≥0 and
endpoint lower bound c imply f(x)≥c-M(b-a)²/8 for every x in the interval.
Use the barycentric coordinate (x-a)/(b-a) in the chord comparison. -/
theorem lower_bound_on_interval_of_second_deriv_le {f f' f'' : ℝ → ℝ} {a b M c x : ℝ} (hab : a < b)
    (hM : 0 ≤ M) (hf : ∀ y ∈ Set.Icc a b, HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Set.Icc a b, HasDerivAt f' (f'' y) y) (hbound : ∀ y ∈ Set.Icc a b, f'' y ≤ M)
    (ha : c ≤ f a) (hb : c ≤ f b) (hx : x ∈ Set.Icc a b) : c - M * (b - a) ^ 2 / 8 ≤ f x := by
  rw [← segment_eq_Icc hab.le, segment_eq_image] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  exact lower_bound_of_second_deriv_le hab.le hM hf hf' hbound ha hb hu.1 hu.2

end PseudoPrime.Analysis
