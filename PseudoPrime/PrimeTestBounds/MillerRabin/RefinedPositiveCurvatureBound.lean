/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNonnegCosine
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNonnegCosine
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveCosine
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveCellDeriv
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineBernsteinBounds

/-! # Absolute curvature bounds for the positive Appendix A cells -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- On a positive reflected cell, the curvature allowance is the sum of the
polynomial curvature integral and the absolute exponential correction. -/
theorem refined_pos_curvature_integral_le {S l r : ℝ} {j : ℕ} (hlr : l ≤ r) (hj : j < 578560)
    (hpos : ∀ x ∈ Set.Ioo l r, 0 < S - x)
    (hcoord : ∀ x ∈ Set.Ioo l r, 10240 * (S - x - 155 / 10 ^ 8 + 13 / 2) - j ∈ Set.Ioo (0 : ℝ) 1) :
    let t (x : ℝ) := 10240 * (S - x - 155 / 10 ^ 8 + 13 / 2) - j
    let (a, b, c, d) := refinedSplineControls j
    (∫ x in l..r, |deriv (deriv (fun y ↦ refinedAppendixRemainder (S - y))) x|) ≤
      (∫ x in l..r,
          |(10240 : ℝ) ^ 2 / (6 * 10240 * (10 ^ 15) ^ 2) * cubicBernsteinCurvature a b c d (t x)|) +
        (∫ x in l..r, |(-refinedAppendixJump / 4) * Real.exp ((x - S) / 2)|) := by
  rcases he : refinedSplineControls j with ⟨a, b, c, d⟩
  let t (x : ℝ) := 10240 * (S - x - 155 / 10 ^ 8 + 13 / 2) - j
  let P (x : ℝ) :=
    (10240 : ℝ) ^ 2 / (6 * 10240 * (10 ^ 15) ^ 2) * cubicBernsteinCurvature a b c d (t x)
  let E (x : ℝ) := (-refinedAppendixJump / 4) * Real.exp ((x - S) / 2)
  have hP : Continuous P := by
    dsimp only [P, t, cubicBernsteinCurvature]; fun_prop
  have hE : Continuous E := by
    dsimp only [E]; fun_prop
  change (∫ x in l..r, _) ≤ (∫ x in l..r, |P x|) + (∫ x in l..r, |E x|)
  have hd (x : ℝ) (hx : x ∈ Set.Ioo l r) :
    deriv (deriv (fun y ↦ refinedAppendixRemainder (S - y))) x = P x + E x := by
    have h := hasDerivAt_refined_reflected_pos_slope hj (hpos x hx) (hcoord x hx).1 (hcoord x hx).2
    rw [he] at h
    exact h.deriv
  rw [←
    intervalIntegral.integral_add (hP.abs.intervalIntegrable l r) (hE.abs.intervalIntegrable l r),
    intervalIntegral.integral_congr_Ioo_of_le hlr (fun x hx ↦ congrArg abs (hd x hx))]
  exact
    intervalIntegral.integral_mono_on hlr ((hP.add hE).abs.intervalIntegrable l r)
      ((hP.abs.add hE.abs).intervalIntegrable l r) (fun x _ ↦ abs_add_le (P x) (E x))

/-- A full reflected cell has a polynomial curvature cost determined by its
two second control differences, with a separate exponential cost. -/
theorem refined_pos_cell_curvature_le {S : ℝ} {j : ℕ} (hj : j < 578560)
    (hpos : 0 ≤ (j : ℝ) / 10240 + 155 / 10 ^ 8 - 13 / 2) :
    let w : ℝ := 1 / 10240
    let l := S - (155 / 10 ^ 8 - 13 / 2 + (j + 1) / 10240)
    let (a, b, c, d) := refinedSplineControls j
    (∫ x in l..l + w, |deriv (deriv (fun y ↦ refinedAppendixRemainder (S - y))) x|) ≤
      (3 / (6 * (10 ^ 15) ^ 2)) *
          (|((c : ℝ) - b) - ((b : ℝ) - a)| + |((d : ℝ) - c) - ((c : ℝ) - b)|) +
        (∫ x in l..l + w, |(-refinedAppendixJump / 4) * Real.exp ((x - S) / 2)|) := by
  let w : ℝ := 1 / 10240
  let l : ℝ := S - (155 / 10 ^ 8 - 13 / 2 + (j + 1) / 10240)
  let N : ℝ := 6 * 10240 * (10 ^ 15) ^ 2
  let t (x : ℝ) := 10240 * (S - x - 155 / 10 ^ 8 + 13 / 2) - j
  have hw : 0 < w := by norm_num [w]
  have ht (x : ℝ) : t x = 1 - (x - l) / w := by
    dsimp only [t, w, l]
    ring
  have hu (x : ℝ) (hx : x ∈ Set.Ioo l (l + w)) : 0 < S - x := by
    have hr := hx.2
    dsimp only [l, w] at hr
    linarith only [hr, hpos]
  have hc (x : ℝ) (hx : x ∈ Set.Ioo l (l + w)) : t x ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ht]
    exact
      ⟨sub_pos.mpr ((div_lt_one hw).mpr (sub_lt_iff_lt_add.mpr (add_comm l w ▸ hx.2))),
        sub_lt_self _ (div_pos (sub_pos.mpr hx.1) hw)⟩
  have h := refined_pos_curvature_integral_le (le_add_of_nonneg_right hw.le) hj hu hc
  rcases he : refinedSplineControls j with ⟨a, b, c, d⟩
  rw [he] at h
  apply h.trans
  apply add_le_add_left
  have hb := cubic_physical_curvature_le d c b a l N⁻¹ hw
  rw [abs_of_nonneg (by positivity)] at hb
  convert hb using 1
  · apply intervalIntegral.integral_congr
    intro x _
    apply congrArg abs
    change (10240 : ℝ) ^ 2 / N * cubicBernsteinCurvature a b c d (t x) = _
    rw [ht]
    dsimp only [w, N, cubicBernsteinCurvature]
    ring
  · rw [show (b - (c : ℝ)) - ((c : ℝ) - d) = ((d : ℝ) - c) - ((c : ℝ) - b) by ring,
      show (a - (b : ℝ)) - ((b : ℝ) - c) = ((c : ℝ) - b) - ((b : ℝ) - a) by ring]
    dsimp only [N, w]
    ring

/-- The absolute curvature of the reflected exponential correction integrates
to the difference of its endpoint primitives. -/
theorem refined_exp_curvature_integral (S l r : ℝ) :
    (∫ x in l..r, |(-refinedAppendixJump / 4) * Real.exp ((x - S) / 2)|) =
      (|refinedAppendixJump| / 2) * (Real.exp ((r - S) / 2) - Real.exp ((l - S) / 2)) := by
  simp_rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  rw [intervalIntegral.integral_const_mul]
  have hD (x : ℝ) : HasDerivAt (fun y ↦ 2 * Real.exp ((y - S) / 2)) (Real.exp ((x - S) / 2)) x := by
    convert ((((hasDerivAt_id' x).sub_const S).div_const 2).exp.const_mul 2) using 1
    ring
  have hc : Continuous (fun x : ℝ ↦ Real.exp ((x - S) / 2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hD x) (hc.intervalIntegrable l r)]
  ring

/-- The exponential term in the positive cell budget can be summed by
telescoping its values at consecutive cell boundaries. -/
theorem refined_pos_cell_curvature_endpoints {S : ℝ} {j : ℕ} (hj : j < 578560)
    (hpos : 0 ≤ (j : ℝ) / 10240 + 155 / 10 ^ 8 - 13 / 2) :
    let w : ℝ := 1 / 10240
    let l := S - (155 / 10 ^ 8 - 13 / 2 + (j + 1) / 10240)
    let (a, b, c, d) := refinedSplineControls j
    (∫ x in l..l + w, |deriv (deriv (fun y ↦ refinedAppendixRemainder (S - y))) x|) ≤
      (3 / (6 * (10 ^ 15) ^ 2)) *
          (|((c : ℝ) - b) - ((b : ℝ) - a)| + |((d : ℝ) - c) - ((c : ℝ) - b)|) +
        (|refinedAppendixJump| / 2) * (Real.exp ((l + w - S) / 2) - Real.exp ((l - S) / 2)) := by
  rcases he : refinedSplineControls j with ⟨a, b, c, d⟩
  have h := refined_pos_cell_curvature_le (S := S) hj hpos
  simp only [he, refined_exp_curvature_integral] at h
  exact h

/-- The short positive part of the cell crossing zero has a curvature
allowance proportional to its actual width, plus the exponential cost. -/
theorem refined_origin_pos_curvature_le (S : ℝ) :
    let e : ℝ := 155 / 10 ^ 8
    let (a, b, c, d) := refinedSplineControls 66559
    (∫ x in S - e..S, |deriv (deriv (fun y ↦ refinedAppendixRemainder (S - y))) x|) ≤
      (e * 10240 / (10 ^ 15) ^ 2) *
          (|((c : ℝ) - b) - ((b : ℝ) - a)| + |((d : ℝ) - c) - ((c : ℝ) - b)|) +
        (|refinedAppendixJump| / 2) * (1 - Real.exp (-e / 2)) := by
  let e : ℝ := 155 / 10 ^ 8
  let t (x : ℝ) := 10240 * (S - x - e + 13 / 2) - 66559
  have he : 0 < e := by norm_num [e]
  have hle : S - e ≤ S := sub_le_self _ he.le
  have ht : ∀ x ∈ Set.Ioo (S - e) S, t x ∈ Set.Ioo (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨hl, hr⟩ := hx
    change S - e < x at hl
    dsimp only [t, e] at hl ⊢
    exact ⟨by linarith only [hr], by linarith only [hl]⟩
  have hu : ∀ x ∈ Set.Ioo (S - e) S, 0 < S - x := fun _ hx ↦ sub_pos.mpr hx.2
  have h := refined_pos_curvature_integral_le (j := 66559) hle (by decide) hu ht
  rcases hh : refinedSplineControls 66559 with ⟨a, b, c, d⟩
  simp only [hh, refined_exp_curvature_integral, sub_self, zero_div, Real.exp_zero,
    sub_sub_cancel_left] at h
  apply h.trans
  apply add_le_add_left
  let p : ℝ := (c : ℝ) - b - ((b : ℝ) - a)
  let q : ℝ := (d : ℝ) - c - ((c : ℝ) - b)
  let F (x : ℝ) :=
    |(10240 : ℝ) ^ 2 / (6 * 10240 * (10 ^ 15) ^ 2) * cubicBernsteinCurvature a b c d (t x)|
  let M : ℝ := (10240 / (10 ^ 15) ^ 2) * (|p| + |q|)
  have hF : Continuous F := by
    dsimp only [F, t, cubicBernsteinCurvature]; fun_prop
  change (∫ x in S - e..S, F x) ≤ e * 10240 / (10 ^ 15) ^ 2 * (|p| + |q|)
  calc
    _ ≤ ∫ _ in S - e..S, M := by
      apply
        intervalIntegral.integral_mono_on_of_le_Ioo hle (hF.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
      intro x hx
      obtain ⟨hl, hr⟩ := ht x hx
      have h₁ := mul_le_of_le_one_left (abs_nonneg p) (sub_le_self 1 hl.le)
      have h₂ := mul_le_of_le_one_left (abs_nonneg q) hr.le
      have hb := abs_add_le ((1 - t x) * p) (t x * q)
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hr.le), abs_of_nonneg hl.le] at hb
      have hEq : F x = (10240 / (10 ^ 15) ^ 2) * |(1 - t x) * p + t x * q| := by
        dsimp only [F]
        rw [← abs_of_nonneg (by positivity : 0 ≤ (10240 : ℝ) / (10 ^ 15) ^ 2), ← abs_mul]
        apply congrArg abs
        dsimp only [p, q, cubicBernsteinCurvature]
        ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_left (hb.trans (add_le_add h₁ h₂)) (by positivity)
    _ = _ := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel]
      dsimp only [M]
      ring

/-- The Bernstein contribution to the curvature cost of a full positive cell. -/
noncomputable def refinedPosCost (j : ℕ) : ℝ :=
  let (a, b, c, d) := refinedSplineControls j
  (3 / (6 * (10 ^ 15) ^ 2)) * (|((c : ℝ) - b) - ((b : ℝ) - a)| + |((d : ℝ) - c) - ((c : ℝ) - b)|)

/-- Summing the full cells on the reflected positive support leaves a finite
sum of control differences and one exponential boundary contribution. -/
theorem refined_pos_curvature_sum_le (S : ℝ) {n : ℕ} (hn : n ≤ 512000) :
    (∑ k ∈ Finset.range n,
        ∫ x in refinedPosNode S k..refinedPosNode S (k + 1),
          |deriv (deriv (fun y ↦ refinedAppendixRemainder (S - y))) x|) ≤
      (∑ k ∈ Finset.range n, refinedPosCost (578559 - k)) +
        (|refinedAppendixJump| / 2) *
          (Real.exp ((refinedPosNode S n - S) / 2) - Real.exp ((refinedPosNode S 0 - S) / 2)) := by
  let F (k : ℕ) := Real.exp ((refinedPosNode S k - S) / 2)
  let A : ℝ := |refinedAppendixJump| / 2
  have hcell (k : ℕ) (hk : k ∈ Finset.range n) :
    (∫ x in refinedPosNode S k..refinedPosNode S (k + 1),
        |deriv (deriv (fun y ↦ refinedAppendixRemainder (S - y))) x|) ≤
      refinedPosCost (578559 - k) + A * (F (k + 1) - F k) := by
    have hkn := Finset.mem_range.mp hk
    let j : ℕ := 578559 - k
    have hj : j < 578560 := by
      dsimp only [j]; omega
    have hj₀ : 66560 ≤ j := by
      dsimp only [j]; omega
    have hjR : (66560 : ℝ) ≤ j := by exact_mod_cast hj₀
    have hp : 0 ≤ (j : ℝ) / 10240 + 155 / 10 ^ 8 - 13 / 2 := by linarith only [hjR]
    have hk₀ : k ≤ 578559 := by omega
    have hl : refinedPosNode S k = S - (155 / 10 ^ 8 - 13 / 2 + ((j : ℝ) + 1) / 10240) := by
      dsimp only [refinedPosNode, j]
      rw [Nat.cast_sub hk₀]
      norm_num
      ring
    have hr : refinedPosNode S (k + 1) = refinedPosNode S k + 1 / 10240 := by
      dsimp only [refinedPosNode]
      rw [Nat.cast_add, Nat.cast_one]
      ring
    have h := refined_pos_cell_curvature_endpoints (S := S) hj hp
    rcases he : refinedSplineControls j with ⟨a, b, c, d⟩
    simp only [he] at h
    change _ ≤ refinedPosCost j + _
    unfold refinedPosCost F A
    rw [he, hr, hl]
    exact h
  calc
    _ ≤ ∑ k ∈ Finset.range n, (refinedPosCost (578559 - k) + A * (F (k + 1) - F k)) :=
      Finset.sum_le_sum hcell
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub]

/-- The complete curvature budget between the reflected right support
endpoint and the origin of the unreflected function. -/
theorem refined_pos_curvature_total_le (S : ℝ) :
    (∑ k ∈ Finset.range 512000,
          ∫ x in refinedPosNode S k..refinedPosNode S (k + 1),
            |deriv (deriv (fun y ↦ refinedAppendixRemainder (S - y))) x|) +
        (∫ x in refinedPosNode S 512000..S,
          |deriv (deriv (fun y ↦ refinedAppendixRemainder (S - y))) x|) ≤
      (∑ k ∈ Finset.range 512000, refinedPosCost (578559 - k)) +
        (2 * 10240 * (155 / 10 ^ 8)) * refinedPosCost 66559 +
        (|refinedAppendixJump| / 2) * (1 - Real.exp (-(50 + 155 / 10 ^ 8) / 2)) := by
  let e : ℝ := 155 / 10 ^ 8
  have hlast : refinedPosNode S 512000 = S - e := by
    norm_num [refinedPosNode, e]
    ring
  have hfirst : refinedPosNode S 0 - S = -(50 + e) := by norm_num [refinedPosNode]
  have hfull := refined_pos_curvature_sum_le S (n := 512000) le_rfl
  have hshort := refined_origin_pos_curvature_le S
  rw [hlast, hfirst, sub_sub_cancel_left] at hfull
  rw [hlast]
  rcases he : refinedSplineControls 66559 with ⟨a, b, c, d⟩
  simp only [he] at hshort
  have h := add_le_add hfull hshort
  apply h.trans
  apply le_of_eq
  simp only [refinedPosCost, he]
  dsimp only [e]
  ring

/-- The left slope and integrated exponential curvature telescope
together with the exponential term of the positive convolution cells. -/
theorem refined_tail_boundary_budget (S : ℝ) :
    |refinedTailRefSlope S 0| +
        (∫ x in (0 : ℝ)..refinedPosNode S 0, |refinedTailRefCurvature S x|) =
      (|refinedAppendixJump| / 2) * Real.exp (-(50 + 155 / 10 ^ 8) / 2) := by
  have harg : refinedPosNode S 0 - S = -(50 + 155 / 10 ^ 8) := by norm_num [refinedPosNode]
  change
    |refinedTailRefSlope S 0| +
        (∫ x in (0 : ℝ)..refinedPosNode S 0,
          |(-refinedAppendixJump / 4) * Real.exp ((x - S) / 2)|) =
      _
  rw [refined_exp_curvature_integral, harg]
  simp only [refinedTailRefSlope, abs_mul, abs_div, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos (Real.exp_pos _)]
  ring

/-- The curvature of a continuous slope extension has the same
absolute integral as the actual second derivative on the open cell. -/
theorem integral_abs_curvature_model {f d q : ℝ → ℝ} {l r : ℝ} (hlr : l ≤ r)
    (hfd : ∀ x ∈ Set.Ioo l r, HasDerivAt f (d x) x)
    (hdq : ∀ x ∈ Set.Ioo l r, HasDerivAt d (q x) x) :
    (∫ x in l..r, |q x|) = ∫ x in l..r, |deriv (deriv f) x| := by
  apply intervalIntegral.integral_congr_Ioo_of_le hlr
  intro x hx
  have h : HasDerivAt (deriv f) (q x) x := by
    apply (hdq x hx).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hfd y hy).deriv
  exact congrArg abs h.deriv.symm

/-- The exponential tail, the full positive cells, and the positive part
of the origin cell have a total derivative cost given by the integer
control costs and one half of the exponential jump. -/
theorem refined_pos_model_budget_le (S : ℝ) :
    |refinedTailRefSlope S 0| +
        (∫ x in (0 : ℝ)..refinedPosNode S 0, |refinedTailRefCurvature S x|) +
        (∑ k ∈ Finset.range 512000,
          ∫ x in refinedPosNode S k..refinedPosNode S (k + 1),
            |refinedPosRefCurvature S (578559 - k) x|) +
        (∫ x in refinedPosNode S 512000..S, |refinedPosRefCurvature S 66559 x|) ≤
      (∑ k ∈ Finset.range 512000, refinedPosCost (578559 - k)) +
        (2 * 10240 * (155 / 10 ^ 8)) * refinedPosCost 66559 +
        |refinedAppendixJump| / 2 := by
  let f (x : ℝ) := refinedAppendixRemainder (S - x)
  have hsum :
    (∑ k ∈ Finset.range 512000,
        ∫ x in refinedPosNode S k..refinedPosNode S (k + 1),
          |refinedPosRefCurvature S (578559 - k) x|) =
      ∑ k ∈ Finset.range 512000,
        ∫ x in refinedPosNode S k..refinedPosNode S (k + 1), |deriv (deriv f) x| := by
    apply Finset.sum_congr rfl
    intro k hk
    exact
      integral_abs_curvature_model (refined_pos_node_mono S (Nat.le_succ k))
        (fun _ hx ↦ hasDerivAt_refined_pos_grid_model S (Finset.mem_range.mp hk) hx)
        (fun x _ ↦ hasDerivAt_refined_pos_ref_slope S (578559 - k) x)
  have hlast :
    (∫ x in refinedPosNode S 512000..S, |refinedPosRefCurvature S 66559 x|) =
      ∫ x in refinedPosNode S 512000..S, |deriv (deriv f) x| := by
    rw [refined_pos_node_origin S]
    exact
      integral_abs_curvature_model (sub_le_self S (by positivity))
        (fun _ hx ↦ hasDerivAt_refined_origin_pos_model S hx)
        (fun x _ ↦ hasDerivAt_refined_pos_ref_slope S 66559 x)
  rw [refined_tail_boundary_budget, hsum, hlast]
  have h := refined_pos_curvature_total_le S
  change
    (∑ k ∈ Finset.range 512000,
          ∫ x in refinedPosNode S k..refinedPosNode S (k + 1), |deriv (deriv f) x|) +
        (∫ x in refinedPosNode S 512000..S, |deriv (deriv f) x|) ≤
      _ at h
  linarith only [h]

/-- The sum of the absolute second differences of the integer controls. -/
def refinedPosCostInt (j : ℕ) : ℤ :=
  let (a, b, c, d) := refinedSplineControls j
  |(c - b) - (b - a)| + |(d - c) - (c - b)|

/-- The full-cell curvature budget is the normalized integer difference sum. -/
theorem refined_pos_cost_cast (j : ℕ) :
    refinedPosCost j = (3 / (6 * (10 ^ 15) ^ 2)) * (refinedPosCostInt j : ℝ) := by
  rcases he : refinedSplineControls j with ⟨a, b, c, d⟩
  simp only [refinedPosCost, refinedPosCostInt, he, Int.cast_add, Int.cast_abs, Int.cast_sub]

end PseudoPrime.PrimeTestBounds.MillerRabin
