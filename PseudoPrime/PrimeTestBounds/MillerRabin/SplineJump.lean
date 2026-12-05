/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineConvolution
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # The jump of the fixed spline envelope at the cutoff -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The grid hat sum with the supplied knot values, in the physical coordinate. -/
private noncomputable def splineHatSum (c : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 72321, c k * splineGridHat (1280 * (u + 13 / 2) - k)

/-- Every finite grid hat sum is continuous since the individual hats are continuous. -/
private theorem continuous_spline_hat_sum (c : ℕ → ℝ) : Continuous (splineHatSum c) := by
  apply continuous_finsetSum
  intro k _
  refine continuous_const.mul (continuous_const.max (continuous_const.sub ?_))
  exact ((continuous_const.mul (continuous_id.add continuous_const)).sub continuous_const).abs

/-- On the origin knot, the grid hat sum picks out exactly node 8320. -/
private theorem spline_hat_sum_zero (c : ℕ → ℝ) : splineHatSum c 0 = c 8320 := by
  have h :=
    spline_grid_interpolate (Finset.range 72321) c (k := 8320) (t := 0)
      (Finset.mem_range.mpr (by decide)) (Finset.mem_range.mpr (by decide)) le_rfl zero_le_one
  rw [splineHatSum, show (1280 : ℝ) * (0 + 13 / 2) = 8320 by norm_num only]
  simp only [zero_mul, sub_zero, one_mul, add_zero] at h
  exact h

/-- The negative branch continues up to the origin with its signed knot value. -/
theorem fixed_spline_envelope_left :
    Filter.Tendsto fixedSplineEnvelope (nhdsWithin 0 (Set.Iio 0))
      (nhds (min (splineGridValue 8320) (-splineGridValue 8320 / 3))) := by
  let c (k : ℕ) := min (splineGridValue k) (-splineGridValue k / 3)
  change Filter.Tendsto _ _ (nhds (c 8320))
  rw [← spline_hat_sum_zero c]
  refine
    Filter.Tendsto.congr' ?_
      ((continuous_spline_hat_sum c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Iio 0)] with x hx
  rw [fixedSplineEnvelope, ite_eq_right (Set.mem_Iio.mp hx).not_ge, splineHatSum]

/-- The nonnegative branch is right-continuous with the original origin knot value. -/
theorem fixed_spline_envelope_right :
    Filter.Tendsto fixedSplineEnvelope (nhdsWithin 0 (Set.Ici 0))
      (nhds (splineGridValue 8320)) := by
  rw [← spline_hat_sum_zero splineGridValue]
  refine
    Filter.Tendsto.congr' ?_
      ((continuous_spline_hat_sum splineGridValue).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ici 0)] with x hx
  exact (fixed_spline_envelope_nonneg hx).symm

/-- The right value minus the left limit of the signed envelope at the origin. -/
@[expose]
noncomputable def fixedSplineJump : ℝ :=
  splineGridValue 8320 - min (splineGridValue 8320) (-splineGridValue 8320 / 3)

/-- The jump is nonnegative because the signed left value takes a minimum. -/
theorem fixed_spline_jump_nonneg : 0 ≤ fixedSplineJump := by exact sub_nonneg.mpr (min_le_left _ _)

/-- The jump is four thirds of the positive part of the convolution value
at the origin. This reduces the numerical jump bound to one knot coefficient. -/
theorem fixed_spline_jump_eq : fixedSplineJump = (4 / 3) * max 0 (splineGridValue 8320) := by
  rw [fixedSplineJump]
  rcases le_total 0 (splineGridValue 8320) with h | h
  · rw [max_eq_right h, min_eq_right (by linarith only [h])]
    ring
  · rw [max_eq_left h, min_eq_left (by linarith only [h]), sub_self, mul_zero]

/-- Reflection of the origin coefficient pairs the same squared heights
on the finite support. The inequality `2ab ≤ a²+b²` bounds it by the
squared integral norm of the staircase. -/
theorem fixed_spline_origin_le_norm : splineGridValue 8320 ≤ fixedSplineNormSq := by
  have h :
    ∀ k : ℕ,
      2 * (∑ i ∈ Finset.range (k + 1), splineSample i * splineSample (k - i)) ≤
        2 * (∑ i ∈ Finset.range (k + 1), splineSample i ^ 2) := by
    intro k
    have hs :=
      Finset.sum_le_sum (s := Finset.range (k + 1))
        (fun i _ ↦
          show
            2 * (splineSample i * splineSample (k - i)) ≤
              splineSample i ^ 2 + splineSample (k - i) ^ 2
            by nlinarith only [sq_nonneg (splineSample i - splineSample (k - i))])
    have hr := Finset.sum_range_reflect (fun i ↦ splineSample i ^ 2) (k + 1)
    rw [Nat.add_sub_cancel] at hr
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hr, ← two_mul] at hs
    exact hs
  have hprefix :
    (∑ i ∈ Finset.range 8320, splineSample i * splineSample (8319 - i)) ≤
      ∑ i ∈ Finset.range 8320, splineSample i ^ 2 := by
    linarith only [h 8319]
  have hsum :
    (∑ i ∈ Finset.range 8320, splineSample i ^ 2) ≤ ∑ i ∈ Finset.range 36160, splineSample i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by decide))
      (fun i _ _ ↦ sq_nonneg (splineSample i))
  rw [splineGridValue, ite_eq_right (by decide : (8320 : ℕ) ≠ 0), fixedSplineNormSq,
    fixed_spline_norm_sq]
  apply div_le_div_of_nonneg_right _ (by norm_num only)
  apply Int.cast_le.mpr
  have hi : Finset.Icc 0 8319 = Finset.range 8320 := by
    ext i
    rw [Finset.mem_Icc, Finset.mem_range]
    exact ⟨fun h ↦ Nat.lt_succ_of_le h.2, fun h ↦ ⟨Nat.zero_le _, Nat.le_of_lt_succ h⟩⟩
  rw [splineConvCoeff, show (8320 : ℕ) - 1 = 8319 from rfl, show (8319 : ℕ) - 36159 = 0 from rfl,
    min_eq_left (by decide : (8319 : ℕ) ≤ 36159), hi]
  exact hprefix.trans hsum

/-- The jump is at most four thirds of the squared integral norm.
This avoids evaluating the origin convolution coefficient in tail comparisons. -/
theorem fixed_spline_jump_le_norm : fixedSplineJump ≤ (4 / 3) * fixedSplineNormSq := by
  rw [fixed_spline_jump_eq]
  exact
    mul_le_mul_of_nonneg_left
      (max_le (MeasureTheory.integral_nonneg (fun _ ↦ sq_nonneg _)) fixed_spline_origin_le_norm)
      (by norm_num only)

/-- Subtract the exponentially decaying jump term from the nonnegative
branch of the fixed envelope. This is the continuous function to which
the zeta explicit formula applies. -/
noncomputable def fixedSplineContinuousPart (u : ℝ) : ℝ :=
  if 0 ≤ u then fixedSpline u - fixedSplineJump * Real.exp (-u / 2)
  else splineHatSum (fun k ↦ min (splineGridValue k) (-splineGridValue k / 3)) u

/-- The jump correction is exactly the indicated exponential on the
nonnegative half-line, including the value at the cutoff. -/
theorem fixed_spline_continuous_part_eq (u : ℝ) :
    fixedSplineContinuousPart u =
      fixedSplineEnvelope u -
        (Set.Ici (0 : ℝ)).indicator (fun v ↦ fixedSplineJump * Real.exp (-v / 2)) u := by
  by_cases hu : 0 ≤ u
  · rw [fixedSplineContinuousPart, ite_eq_left hu, fixed_spline_envelope_nonneg hu,
      Set.indicator_of_mem hu]
  · rw [fixedSplineContinuousPart, ite_eq_right hu, fixedSplineEnvelope, ite_eq_right hu,
      Set.indicator_of_notMem hu, sub_zero, splineHatSum]

/-- Subtracting the jump joins the two continuous hat sums at zero.
The extra exponential factor has value one at the joining point. -/
theorem continuous_fixed_spline_part : Continuous fixedSplineContinuousPart := by
  unfold fixedSplineContinuousPart
  apply continuous_if
  · intro u hu
    have hu' : u = (0 : ℝ) := by
      change u ∈ frontier (Set.Ici (0 : ℝ)) at hu
      rw [frontier_Ici, Set.mem_singleton_iff] at hu
      exact hu
    subst u
    change splineHatSum splineGridValue 0 - fixedSplineJump * Real.exp (-(0 : ℝ) / 2) = _
    rw [spline_hat_sum_zero, spline_hat_sum_zero, neg_zero, zero_div, Real.exp_zero, mul_one,
      fixedSplineJump, sub_sub_cancel]
  · have he : Continuous (fun u : ℝ ↦ Real.exp (-u / 2)) :=
      Real.continuous_exp.comp (continuous_id.neg.div_const 2)
    exact ((continuous_spline_hat_sum splineGridValue).sub (continuous_const.mul he)).continuousOn
  · exact (continuous_spline_hat_sum _).continuousOn

/-- Every hat in the sampled finite grid vanishes outside the indicated
compact interval, independently of its knot value. -/
private theorem spline_hat_sum_zero_off (c : ℕ → ℝ) {u : ℝ} (hu : u ∉ Set.Icc (-7 : ℝ) 51) :
    splineHatSum c u = 0 := by
  rw [splineHatSum]
  apply Finset.sum_eq_zero
  intro k hk
  have hk₀ := Nat.cast_nonneg (α := ℝ) k
  have hk₁ : (k : ℝ) ≤ 72320 := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have habs : 1 ≤ |1280 * (u + 13 / 2) - (k : ℝ)| := by
    by_cases h : -7 ≤ u
    · have h' : 51 < u := lt_of_not_ge (fun hle ↦ hu ⟨h, hle⟩)
      exact (by linarith only [h', hk₁] : 1 ≤ 1280 * (u + 13 / 2) - (k : ℝ)).trans (le_abs_self _)
    · exact
        (by linarith only [lt_of_not_ge h, hk₀] : 1 ≤ -(1280 * (u + 13 / 2) - (k : ℝ))).trans
          (neg_le_abs _)
  rw [splineGridHat, max_eq_left (sub_nonpos.mpr habs), mul_zero]

/-- The continuous part vanishes to the left of the original spline support. -/
theorem fixed_spline_part_zero_left {u : ℝ} (hu : u < -7) : fixedSplineContinuousPart u = 0 := by
  rw [fixedSplineContinuousPart, ite_eq_right (by linarith only [hu] : ¬0 ≤ u)]
  exact spline_hat_sum_zero_off _ (fun hm ↦ hu.not_ge hm.1)

/-- To the right of the original support, the continuous part consists of
the negative exponential correction alone. -/
theorem fixed_spline_part_exp_right {u : ℝ} (hu : 51 < u) :
    fixedSplineContinuousPart u = -(fixedSplineJump * Real.exp (-u / 2)) := by
  rw [fixedSplineContinuousPart, ite_eq_left (by linarith only [hu] : 0 ≤ u)]
  change splineHatSum splineGridValue u - _ = _
  rw [spline_hat_sum_zero_off _ (fun hm ↦ hu.not_ge hm.2), zero_sub]

/-- The exponential weight preserves compact support and integrability of
the sampled hat sum. -/
private theorem weighted_hat_sum_integrable (c : ℕ → ℝ) :
    MeasureTheory.Integrable (fun u : ℝ ↦ Real.exp (-u / 2) * splineHatSum c u) := by
  have he : Continuous (fun u : ℝ ↦ Real.exp (-u / 2)) :=
    Real.continuous_exp.comp (continuous_id.neg.div_const 2)
  apply (he.mul (continuous_spline_hat_sum c)).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (K := Set.Icc (-7 : ℝ) 51) isCompact_Icc
  intro u hu
  change Real.exp (-u / 2) * splineHatSum c u = 0
  rw [spline_hat_sum_zero_off c hu, mul_zero]

/-- The Laplace weight times the signed envelope is integrable, by
restricting the two weighted compactly supported hat sums. -/
private theorem weighted_spline_envelope_integrable :
    MeasureTheory.Integrable (fun u : ℝ ↦ Real.exp (-u / 2) * fixedSplineEnvelope u) := by
  let c (k : ℕ) := min (splineGridValue k) (-splineGridValue k / 3)
  have h₁ :=
    (weighted_hat_sum_integrable splineGridValue).indicator (measurableSet_Ici (a := (0 : ℝ)))
  have h₂ := (weighted_hat_sum_integrable c).indicator (measurableSet_Iio (a := (0 : ℝ)))
  apply (h₁.add h₂).congr
  apply Filter.Eventually.of_forall
  intro u
  by_cases hu : 0 ≤ u
  · simp only [Pi.add_apply, Set.indicator_of_mem (show u ∈ Set.Ici (0 : ℝ) from hu),
      Set.indicator_of_notMem (s := Set.Iio 0) (not_lt_of_ge hu), add_zero,
      fixed_spline_envelope_nonneg hu]
    rfl
  · simp only [Pi.add_apply, Set.indicator_of_notMem (show u ∉ Set.Ici (0 : ℝ) from hu),
      Set.indicator_of_mem (s := Set.Iio 0) (lt_of_not_ge hu), zero_add, fixedSplineEnvelope,
      ite_eq_right hu]
    rfl

/-- The Laplace-weighted contribution of the removed exponential jump. -/
private noncomputable def splineJumpDensity : ℝ → ℝ :=
  (Set.Ici (0 : ℝ)).indicator (fun u ↦ fixedSplineJump * Real.exp (-u))

/-- The jump density is integrable by exponential decay on the half-line. -/
private theorem spline_jump_density_integrable : MeasureTheory.Integrable splineJumpDensity := by
  have hgIoi := (integrableOn_exp_neg_Ioi 0).const_mul fixedSplineJump
  have hgIci :
    MeasureTheory.IntegrableOn (fun u : ℝ ↦ fixedSplineJump * Real.exp (-u)) (Set.Ici 0) := by
    rw [MeasureTheory.IntegrableOn, ←
      MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioi_ae_eq_Ici]
    exact hgIoi
  exact (MeasureTheory.integrable_indicator_iff measurableSet_Ici).2 hgIci

/-- Exponential weighting of the continuous part subtracts the jump density. -/
private theorem weighted_continuous_part_eq (u : ℝ) :
    Real.exp (-u / 2) * fixedSplineContinuousPart u =
      Real.exp (-u / 2) * fixedSplineEnvelope u - splineJumpDensity u := by
  rw [fixed_spline_continuous_part_eq, mul_sub, splineJumpDensity]
  congr 1
  by_cases hu : 0 ≤ u
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, mul_left_comm, ← Real.exp_add,
      show -u / 2 + -u / 2 = -u by ring]
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, mul_zero]

/-- The weighted continuous part is integrable as the difference between
the weighted compactly supported envelope and the integrable jump density. -/
theorem weighted_fixed_spline_part_integrable :
    MeasureTheory.Integrable (fun u : ℝ ↦ Real.exp (-u / 2) * fixedSplineContinuousPart u) := by
  simp only [weighted_continuous_part_eq]
  exact weighted_spline_envelope_integrable.sub spline_jump_density_integrable

/-- Under the Laplace weight the removed jump integrates to the jump
height, so the continuous term has mass equal to the envelope mass minus
that height. This identifies the main term in the zeta explicit formula. -/
theorem fixed_spline_continuous_mass :
    (∫ u : ℝ, Real.exp (-u / 2) * fixedSplineContinuousPart u) =
      fixedSplineMass - fixedSplineJump := by
  have hgi : (∫ u : ℝ, splineJumpDensity u) = fixedSplineJump := by
    rw [splineJumpDensity, MeasureTheory.integral_indicator measurableSet_Ici, ←
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioi_ae_eq_Ici,
      MeasureTheory.integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  simp only [weighted_continuous_part_eq]
  rw [MeasureTheory.integral_sub weighted_spline_envelope_integrable spline_jump_density_integrable,
    hgi]
  rfl

/-- At a tested integer the exponential correction cancels its inverse
square-root weight, leaving only the cutoff's inverse square root. -/
private theorem spline_jump_exp_ratio {X v : ℝ} (hX : 0 < X) (hv : 0 < v) :
    Real.exp (-(Real.log X - Real.log v) / 2) = Real.sqrt v / Real.sqrt X := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hv, Real.rpow_def_of_pos hX, ←
    Real.exp_sub]
  congr 1
  ring

/-- The exact prime-sum contribution of the removed jump is the single
Chebyshev value at the cutoff. The finite sum may contain additional
positive integers beyond the cutoff, where the correction vanishes. -/
theorem fixed_spline_prime_sum_split {X : ℝ} (hX : 0 < X) (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m)
    (hcover : Finset.Ioc 0 ⌊X⌋₊ ⊆ M) :
    (∑ m ∈ M,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          fixedSplineEnvelope (Real.log X - Real.log m)) =
      (∑ m ∈ M,
          (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
            fixedSplineContinuousPart (Real.log X - Real.log m)) +
        fixedSplineJump * (Chebyshev.psi X / Real.sqrt X) := by
  let S := Real.log X
  let W (m : ℕ) := ArithmeticFunction.vonMangoldt m / Real.sqrt m
  let E (m : ℕ) :=
    (Set.Ici (0 : ℝ)).indicator (fun v ↦ fixedSplineJump * Real.exp (-v / 2)) (S - Real.log m)
  have he (m : ℕ) :
    fixedSplineEnvelope (S - Real.log m) = fixedSplineContinuousPart (S - Real.log m) + E m := by
    rw [fixed_spline_continuous_part_eq, show E m = _ from rfl, sub_add_cancel]
  change
    (∑ m ∈ M, W m * fixedSplineEnvelope (S - Real.log m)) =
      (∑ m ∈ M, W m * fixedSplineContinuousPart (S - Real.log m)) +
        fixedSplineJump * (Chebyshev.psi X / Real.sqrt X)
  simp only [he, mul_add, Finset.sum_add_distrib, add_right_inj]
  have heq (m : ℕ) (hm : 0 < m) : S - Real.log m ∈ Set.Ici (0 : ℝ) ↔ m ≤ ⌊X⌋₊ := by
    rw [Set.mem_Ici, sub_nonneg, Real.log_le_log_iff (Nat.cast_pos.mpr hm) hX,
      Nat.le_floor_iff hX.le]
  rw [← Finset.sum_subset hcover (fun m hm hn ↦ ?_)]
  · rw [Chebyshev.psi, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hp := (Finset.mem_Ioc.mp hm).1
    have hs := (Real.sqrt_pos.2 (Nat.cast_pos.mpr hp)).ne'
    dsimp only [E]
    rw [Set.indicator_of_mem ((heq m hp).2 (Finset.mem_Ioc.mp hm).2)]
    dsimp only [W, S]
    rw [spline_jump_exp_ratio hX (Nat.cast_pos.mpr hp)]
    simp only [div_eq_mul_inv]
    calc
      _ =
          fixedSplineJump *
            (ArithmeticFunction.vonMangoldt m * (Real.sqrt m)⁻¹ * Real.sqrt m * (Real.sqrt X)⁻¹) :=
        by ring
      _ = _ := by rw [mul_assoc (ArithmeticFunction.vonMangoldt m), inv_mul_cancel₀ hs, mul_one]
  · have hn' : ¬m ≤ ⌊X⌋₊ := fun h ↦ hn (Finset.mem_Ioc.mpr ⟨hM m hm, h⟩)
    dsimp only [E]
    rw [Set.indicator_of_notMem (fun h ↦ hn' ((heq m (hM m hm)).1 h)), mul_zero]

end PseudoPrime.PrimeTestBounds.MillerRabin
