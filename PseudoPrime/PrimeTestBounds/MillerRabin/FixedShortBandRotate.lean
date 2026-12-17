/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandSolve

/-! # Exact transfer of an oscillator on a closed spline cell -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem cell_constant {l r : ℝ} {f : ℝ → ℝ} (hl : l ≤ r)
    (hf : ∀ x ∈ Set.Icc l r, HasDerivAt f 0 x) : f l = f r := by
  rcases hl.eq_or_lt with h | h
  · rw [h]
  have hc : ContinuousOn f (Set.Icc l r) :=
    fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  obtain ⟨x, _, he⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) h hc
    (fun x hx ↦ hf x (Set.Ioo_subset_Icc_self hx))
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right
    (sub_pos.mpr h).ne')).symm

/-- A homogeneous oscillator with frequency a on a closed cell
propagates backwards by a rotation. The first equation retains a
factor of a so it also holds at zero frequency. -/
theorem band_rotate {l r a : ℝ} {u v : ℝ → ℝ} (hl : l ≤ r)
    (hu : ∀ x ∈ Set.Icc l r, HasDerivAt u (v x) x)
    (hv : ∀ x ∈ Set.Icc l r, HasDerivAt v (-(a ^ 2) * u x) x) :
    let t := (r - l) * a
    a * u l = a * Real.cos t * u r - Real.sin t * v r ∧
      v l = a * Real.sin t * u r + Real.cos t * v r := by
  have ht := fun x : ℝ ↦ ((hasDerivAt_id' x).sub_const l).mul_const a
  have h₁ : ∀ x ∈ Set.Icc l r, HasDerivAt
      (fun y ↦ a * Real.cos ((y - l) * a) * u y - Real.sin ((y - l) * a) * v y) 0 x := by
    intro x hx
    convert! (((ht x).cos.const_mul a).fun_mul (hu x hx)).sub
      ((ht x).sin.fun_mul (hv x hx)) using 1
    ring
  have h₂ : ∀ x ∈ Set.Icc l r, HasDerivAt
      (fun y ↦ a * Real.sin ((y - l) * a) * u y + Real.cos ((y - l) * a) * v y) 0 x := by
    intro x hx
    convert! (((ht x).sin.const_mul a).fun_mul (hu x hx)).add
      ((ht x).cos.fun_mul (hv x hx)) using 1
    ring
  simpa only [sub_self, zero_mul, Real.sin_zero, Real.cos_zero, mul_one, one_mul,
    mul_zero, sub_zero, zero_add] using And.intro (cell_constant hl h₁) (cell_constant hl h₂)

end PseudoPrime.PrimeTestBounds.MillerRabin
