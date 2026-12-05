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
import PseudoPrime.Analysis.IntegerIntervalComputed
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

/-- Sum the exact cell contributions over any prefix of the fixed grid.
The interval endpoint may be the cutoff because singleton values have zero mass. -/
theorem spline_mass_prefix {n : ℕ} (hn : n ≤ 72320) :
    (∫ u in (-13 / 2 : ℝ)..((n : ℝ) / 1280 - 13 / 2), Real.exp (-u / 2) * fixedSplineEnvelope u) =
      ∑ k ∈ Finset.range n,
        let x := (k : ℝ) / 1280 - 13 / 2
        let y := x + 1 / 1280
        let a := splineMassKnot k k
        let b := 1280 * (splineMassKnot k (k + 1) - a)
        2 * (Real.exp (-x / 2) * (a + 2 * b) - Real.exp (-y / 2) * (a + b * (y - x) + 2 * b)) := by
  let grid (k : ℕ) := (k : ℝ) / 1280 - 13 / 2
  have hzero : grid 0 = -13 / 2 := by norm_num only [grid]
  rw [← hzero, ←
    intervalIntegral.sum_integral_adjacent_intervals (a := grid)
      (fun _ _ ↦ weighted_spline_envelope_integrable.intervalIntegrable)]
  apply Finset.sum_congr rfl
  intro k hk
  have hnext : grid (k + 1) = grid k + 1 / 1280 := by
    dsimp only [grid]; rw [Nat.cast_succ]; ring
  rw [hnext]
  exact spline_mass_cell ((Finset.mem_range.mp hk).trans_le hn)

/-- The final grid ordinate is zero because no pair of staircase samples
has indices summing to 72319. -/
private theorem spline_grid_last_zero : splineGridValue 72320 = 0 := by
  have h : Finset.Icc (72319 - 36159 : ℕ) (min 72319 36159) = ∅ :=
    Finset.Icc_eq_empty_of_lt (by decide)
  rw [splineGridValue, ite_eq_right (by decide : (72320 : ℕ) ≠ 0)]
  change ((splineConvCoeff 72319 : ℤ) : ℝ) / _ = 0
  rw [splineConvCoeff, h, Finset.sum_empty, Int.cast_zero, zero_div]

/-- Both choices of knot values used by the signed envelope vanish outside
the exact grid interval. The first and last ordinates contribute zero. -/
private theorem spline_hat_sum_zero_grid (c : ℕ → ℝ) (h₀ : c 0 = 0) (hN : c 72320 = 0) {u : ℝ}
    (hu : u ∉ Set.Ioc (-13 / 2 : ℝ) (72320 / 1280 - 13 / 2)) : splineHatSum c u = 0 := by
  rw [splineHatSum]
  apply Finset.sum_eq_zero
  intro k hk
  by_cases hk₀ : k = 0
  · rw [hk₀, h₀, zero_mul]
  by_cases hkN : k = 72320
  · rw [hkN, hN, zero_mul]
  have hl : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk₀
  have hr : (k : ℝ) ≤ 72319 := by
    have hlt := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hkN
    exact_mod_cast Nat.le_of_lt_succ hlt
  have habs : 1 ≤ |1280 * (u + 13 / 2) - (k : ℝ)| := by
    by_cases hleft : u ≤ -13 / 2
    · exact (by linarith only [hl, hleft] : 1 ≤ -(1280 * (u + 13 / 2) - k)).trans (neg_le_abs _)
    · have hright := lt_of_not_ge (fun h ↦ hu ⟨lt_of_not_ge hleft, h⟩)
      exact (by linarith only [hr, hright] : 1 ≤ 1280 * (u + 13 / 2) - k).trans (le_abs_self _)
  rw [splineGridHat, max_eq_left (sub_nonpos.mpr habs), mul_zero]

/-- The signed envelope vanishes off the grid interval, including its left
endpoint. Thus the weighted integral over the grid equals the whole mass. -/
private theorem spline_envelope_zero_grid {u : ℝ}
    (hu : u ∉ Set.Ioc (-13 / 2 : ℝ) (72320 / 1280 - 13 / 2)) : fixedSplineEnvelope u = 0 := by
  have hz : splineGridValue 0 = 0 := by simp only [splineGridValue, ite_true]
  by_cases h : 0 ≤ u
  · rw [fixed_spline_envelope_nonneg h]
    exact spline_hat_sum_zero_grid _ hz spline_grid_last_zero hu
  · rw [fixedSplineEnvelope, ite_eq_right h]
    exact
      spline_hat_sum_zero_grid _ (by simp only [hz, neg_zero, zero_div, min_self])
        (by simp only [spline_grid_last_zero, neg_zero, zero_div, min_self]) hu

/-- The full Laplace-weighted mass is the sum of the exact contributions
of all 72320 interpolation cells. -/
theorem fixed_spline_mass_sum :
    fixedSplineMass =
      ∑ k ∈ Finset.range 72320,
        let x := (k : ℝ) / 1280 - 13 / 2
        let y := x + 1 / 1280
        let a := splineMassKnot k k
        let b := 1280 * (splineMassKnot k (k + 1) - a)
        2 * (Real.exp (-x / 2) * (a + 2 * b) - Real.exp (-y / 2) * (a + b * (y - x) + 2 * b)) := by
  rw [← spline_mass_prefix (n := 72320) le_rfl, intervalIntegral.integral_of_le (by norm_num only)]
  exact
    (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun u hu ↦ mul_eq_zero_of_right _ (spline_envelope_zero_grid hu))).symm

/-- Express the full weighted mass using a single geometric ratio. The two
endpoint terms in each summand are suitable for interval evaluation. -/
theorem fixed_spline_mass_geometric :
    let r := Real.exp (-1 / 2560)
    fixedSplineMass =
      2 * Real.exp (13 / 4) *
        ∑ k ∈ Finset.range 72320,
          r ^ k *
            (splineMassKnot k k + 2560 * (splineMassKnot k (k + 1) - splineMassKnot k k) -
              r *
                (splineMassKnot k (k + 1) +
                  2560 * (splineMassKnot k (k + 1) - splineMassKnot k k))) := by
  dsimp only
  rw [fixed_spline_mass_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  let x := (k : ℝ) / 1280 - 13 / 2
  change 2 * (Real.exp (-x / 2) * _ - Real.exp (-(x + 1 / 1280) / 2) * _) = _
  have hx : Real.exp (-x / 2) = Real.exp (13 / 4) * Real.exp (-1 / 2560) ^ k := by
    rw [show -x / 2 = 13 / 4 + (k : ℝ) * (-1 / 2560) by
        dsimp only [x]; ring,
      Real.exp_add, Real.exp_natCast_mul]
  rw [show -(x + 1 / 1280) / 2 = -x / 2 + -1 / 2560 by ring, Real.exp_add, hx]
  ring

/-- The signed ordinate as an integer over the common denominator
`3 * 1280 * 10^30`. The cell index selects the side of the cutoff. -/
private def splineMassNumerator (k j : ℕ) : ℤ :=
  let c := if j = 0 then 0 else fixedSplinePackedCoeff (j - 1)
  if k < 8320 then min (3 * c) (-c) else 3 * c

/-- Recover a one-sided ordinate from the integer used by the mass calculation. -/
private theorem spline_mass_knot_ratio (k j : ℕ) :
    splineMassKnot k j = (splineMassNumerator k j : ℝ) / (3 * 1280 * (10 ^ 15 : ℝ) ^ 2) := by
  by_cases hj : j = 0
  · subst j
    simp only [splineMassKnot, splineMassNumerator, splineGridValue, ite_true, mul_zero, neg_zero,
      min_self, Int.cast_zero, zero_div, ite_self]
  by_cases hk : k < 8320
  · simp only [splineMassKnot, splineMassNumerator, splineGridValue, hj, hk, ite_true, ite_false,
      Int.cast_min, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, fixed_spline_packed_coeff_eq]
    rw [← min_div_div_right (by norm_num only : (0 : ℝ) ≤ 3 * 1280 * (10 ^ 15 : ℝ) ^ 2)]
    congr 1 <;> ring
  · simp only [splineMassKnot, splineMassNumerator, splineGridValue, hj, hk, ite_false,
      Int.cast_mul, Int.cast_ofNat, fixed_spline_packed_coeff_eq]
    ring

/-- The two endpoint coefficients in the geometric mass sum, with the
common positive denominator removed. -/
private def splineMassCoeff (right : Bool) (k : ℕ) : ℤ :=
  let a := splineMassNumerator k k
  let b := splineMassNumerator k (k + 1)
  (if right then b else a) + 2560 * (b - a)

/-- Express the mass in terms of a polynomial with integer endpoint
coefficients, so interval arithmetic can work at a fixed integer scale. -/
private theorem fixed_spline_mass_integer :
    let r := Real.exp (-1 / 2560)
    fixedSplineMass =
      (2 * Real.exp (13 / 4) / (3 * 1280 * (10 ^ 15 : ℝ) ^ 2)) *
        ∑ k ∈ Finset.range 72320,
          r ^ k * ((splineMassCoeff false k : ℝ) - r * (splineMassCoeff true k : ℝ)) := by
  dsimp only
  rw [fixed_spline_mass_geometric, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [spline_mass_knot_ratio, splineMassCoeff, Bool.false_eq_true, ite_false, ite_true,
    Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  ring

/-- Tight rational endpoints for the ratio in the mass polynomial, obtained
from eight terms of the exponential series and its absolute remainder. -/
private theorem spline_mass_ratio_bounds :
    0.99960945128401217508933049 ≤ Real.exp (-1 / 2560) ∧
      Real.exp (-1 / 2560) ≤ 0.99960945128401217508933050 := by
  have h := Real.exp_bound (x := (-1 / 2560 : ℝ)) (n := 8) (by norm_num only) (by decide)
  obtain ⟨hl, hu⟩ := abs_le.mp h
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hl hu
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

/-- A rational lower endpoint for the positive exponential factor in the
mass formula, certified by truncating the positive Taylor series. -/
private theorem spline_mass_exp_lower : 25.790339917193062089080107 ≤ Real.exp (13 / 4) := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x := (13 / 4 : ℝ)) (by norm_num only) 45)
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]

/-- The decimal scale shared by the fixed-point intervals in the mass
evaluation. Integer cell coefficients are represented exactly on this scale. -/
private def splineMassScale : ℤ :=
  10 ^ 26

/-- The two certified integer endpoints for the geometric ratio on the
mass calculation scale. -/
private def splineMassRatioInterval : Analysis.IntegerInterval :=
  ⟨99960945128401217508933049, 99960945128401217508933050⟩

/-- Encode an exact integer as a singleton interval on the mass scale. -/
private def splineMassExact (z : ℤ) : Analysis.IntegerInterval :=
  ⟨z * splineMassScale, z * splineMassScale⟩

/-- One Horner step, using the two signed endpoint coefficients of cell `k`. -/
private def splineMassStep (acc : Analysis.IntegerInterval) (k : ℕ) : Analysis.IntegerInterval :=
  (splineMassExact (splineMassCoeff false k)).add
    (Analysis.roundedProduct splineMassScale splineMassRatioInterval
      ((splineMassExact (-splineMassCoeff true k)).add acc))

/-- Evaluate the cells in a consecutive block from right to left. The
starting interval is the Horner result of the cells to the right of it. -/
private def splineMassBlock (n k : ℕ) (acc : Analysis.IntegerInterval) : Analysis.IntegerInterval :=
  (List.range' k n).reverse.foldl splineMassStep acc

/-- Evaluate a block with no cells beyond its right endpoint. -/
private def splineMassInterval (n k : ℕ) : Analysis.IntegerInterval :=
  splineMassBlock n k (splineMassExact 0)

/-- Adjacent blocks compose from right to left. The right block supplies
the initial interval for the left one, without rounding a second time. -/
private theorem spline_mass_block_append (m n k : ℕ) (acc : Analysis.IntegerInterval) :
    splineMassBlock (m + n) k acc = splineMassBlock m k (splineMassBlock n (k + m) acc) := by
  simp only [splineMassBlock, ← List.range'_append_1 (s := k) (m := m) (n := n),
    List.reverse_append, List.foldl_append]

/-- Transfer a checked right block and a checked left block into an
equality for their union. The interface contains only scalar endpoints. -/
private theorem spline_mass_block_join {m n k : ℕ} {acc mid out : Analysis.IntegerInterval}
    (hr : splineMassBlock n (k + m) acc = mid) (hl : splineMassBlock m k mid = out) :
    splineMassBlock (m + n) k acc = out := by rw [spline_mass_block_append, hr, hl]

/-- The reverse traversal implements the Horner recurrence without keeping
a recursive call frame for each cell. -/
private theorem spline_mass_interval_succ (n k : ℕ) :
    splineMassInterval (n + 1) k = splineMassStep (splineMassInterval n (k + 1)) k := by
  rw [splineMassInterval, splineMassBlock, List.range'_succ, List.reverse_cons, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  rfl

/-- The singleton interval contains the real cast of its integer. -/
private theorem spline_mass_exact_contains (z : ℤ) :
    (splineMassExact z).Contains splineMassScale (z : ℝ) := by
  have hG : (splineMassScale : ℝ) ≠ 0 := by norm_num only [splineMassScale]
  simp only [splineMassExact, Analysis.IntegerInterval.Contains, Int.cast_mul,
    mul_div_cancel_right₀ _ hG, le_refl, and_self]

/-- The interval recurrence encloses the corresponding real block, with
both endpoint coefficients handled with their signed values. -/
private theorem spline_mass_interval_contains (n k : ℕ) :
    let r := Real.exp (-1 / 2560)
    (splineMassInterval n k).Contains splineMassScale
      (∑ i ∈ Finset.range n,
        r ^ i *
          ((splineMassCoeff false (k + i) : ℝ) - r * (splineMassCoeff true (k + i) : ℝ))) := by
  dsimp only
  induction n generalizing k with
  | zero =>
    simpa only [Finset.sum_range_zero, splineMassInterval, splineMassBlock, Int.cast_zero,
      List.range'_zero, List.reverse_nil, List.foldl_nil] using spline_mass_exact_contains 0
  | succ n ih =>
    let r := Real.exp (-1 / 2560)
    have hr : splineMassRatioInterval.Contains splineMassScale r := by
      convert spline_mass_ratio_bounds using 1;
      norm_num only [splineMassRatioInterval, splineMassScale, Analysis.IntegerInterval.Contains, r]
    have hG : 0 < splineMassScale := by norm_num only [splineMassScale]
    rw [spline_mass_interval_succ, splineMassStep, Finset.sum_range_succ', pow_zero, one_mul,
      Nat.add_zero]
    convert
      Analysis.IntegerInterval.add_contains (spline_mass_exact_contains (splineMassCoeff false k))
        (Analysis.roundedProduct_contains hG hr
          (Analysis.IntegerInterval.add_contains
            (spline_mass_exact_contains (-splineMassCoeff true k)) (ih (k + 1)))) using
      1
    have hsum :
      (∑ i ∈ Finset.range n,
          r ^ (i + 1) *
            ((splineMassCoeff false (k + (i + 1)) : ℝ) -
              r * (splineMassCoeff true (k + (i + 1)) : ℝ))) =
        r *
          ∑ i ∈ Finset.range n,
            r ^ i *
              ((splineMassCoeff false (k + 1 + i) : ℝ) -
                r * (splineMassCoeff true (k + 1 + i) : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show k + (i + 1) = k + 1 + i by ac_rfl, pow_succ]
      ring
    dsimp only [r] at hsum
    rw [hsum, Int.cast_neg, mul_add, mul_neg]
    dsimp only [r]
    abel

/-- A positive checked lower endpoint of the full polynomial interval
implies a mass bound with a rational prefactor. -/
private theorem spline_mass_lower_of_interval {q : ℝ} (hq : 0 ≤ q)
    (hl : q ≤ ((splineMassInterval 72320 0).lower : ℝ) / splineMassScale) :
    (2 * 25.790339917193062089080107 / (3 * 1280 * (10 ^ 15 : ℝ) ^ 2)) * q ≤ fixedSplineMass := by
  rw [fixed_spline_mass_integer]
  have hp := (spline_mass_interval_contains 72320 0).1
  simp only [Nat.zero_add] at hp
  exact
    mul_le_mul
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left spline_mass_exp_lower zero_le_two)
        (by norm_num only))
      (hl.trans hp) hq (div_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) (by norm_num only))

/-- The stated integer lower endpoint suffices for the tail mass-to-norm
comparison. This reduces the remaining proof to the fixed-point evaluation. -/
private theorem spline_tail_mass_ratio_of_lower
    (hc :
      20402045189923843893803833156703841149049778253783686893495 ≤
        (splineMassInterval 72320 0).lower) :
    fixedSplineNormSq * 1.2828549921807222 ≤ fixedSplineMass := by
  let q : ℝ := 20402045189923843893803833156703841149049778253783686893495 / splineMassScale
  have hcast := (Int.cast_le (R := ℝ)).mpr hc
  have hscale : (0 : ℝ) ≤ splineMassScale := by norm_num only [splineMassScale]
  refine
    le_trans ?_
      (spline_mass_lower_of_interval (q := q) (by norm_num only [q, splineMassScale])
        (div_le_div_of_nonneg_right hcast hscale))
  rw [fixed_spline_norm_exact]
  norm_num only [q, splineMassScale]

/-- Equality of the two integer endpoints determines the computed interval. -/
private theorem spline_mass_interval_ext {a b : Analysis.IntegerInterval} (hl : a.lower = b.lower)
    (hu : a.upper = b.upper) : a = b := by
  cases a
  cases b
  dsimp only at hl hu
  subst_vars
  rfl

/-- The interval computed for cells 1 through 72319 by the numerical run.
Its equality to the checked right-block result is used as the remaining input. -/
private def splineMassFirstInput : Analysis.IntegerInterval :=
  ⟨20410016295581373784667275129585481803166516503006490749896,
    20410016295581373784669525117127243372073582200367620258421⟩

/-- Check the leftmost Horner step using the exact first convolution
coefficient and the supplied interval for the cells to its right. -/
private theorem spline_mass_first_block :
    splineMassBlock 1 0 splineMassFirstInput =
      ⟨20402045189923843893803833156703841149049778253783686893495,
        20402045189923843893806082469616020250532204840245336439514⟩ := by
  have ha : splineMassNumerator 0 0 = 0 := by
    simp only [splineMassNumerator, ite_true, Nat.reduceLT, mul_zero, neg_zero, min_self]
  have hb : splineMassNumerator 0 1 = -134689000000000000 := by
    norm_num only [splineMassNumerator, fixed_spline_packed_coeff_eq, spline_conv_zero, ite_true,
      ite_false, min_def]
  rw [splineMassBlock, List.range'_succ, List.range'_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.foldl_cons, List.foldl_nil]
  simp only [splineMassStep, splineMassCoeff, ha, hb, Bool.false_eq_true, ite_false, ite_true]
  apply spline_mass_interval_ext <;> decide +kernel

/-- The first cell has already been checked. A certificate for the
remaining cells therefore suffices for the tail mass-to-norm ratio. -/
private theorem spline_tail_mass_ratio_of_right
    (hr : splineMassBlock 72319 1 (splineMassExact 0) = splineMassFirstInput) :
    fixedSplineNormSq * 1.2828549921807222 ≤ fixedSplineMass := by
  have hc := spline_mass_block_join (m := 1) (k := 0) hr spline_mass_first_block
  apply spline_tail_mass_ratio_of_lower
  rw [splineMassInterval, hc]

/-- The exact rightmost Horner step starts with the zero interval. The
last grid point is zero and the previous point uses the final sample square. -/
private theorem spline_mass_last_block :
    splineMassBlock 1 72319 (splineMassExact 0) =
      ⟨1949285029876004618088325706967924125867520,
        1949285029876004618343855663284582945664000⟩ := by
  have ha : splineMassNumerator 72319 72319 = 99816389186194851483 := by
    norm_num only [splineMassNumerator, fixed_spline_packed_coeff_eq, spline_conv_last, ite_true,
      ite_false]
  have hz : splineConvCoeff 72319 = 0 := by
    rw [splineConvCoeff, Finset.Icc_eq_empty_of_lt (by decide), Finset.sum_empty]
  have hb : splineMassNumerator 72319 72320 = 0 := by
    norm_num only [splineMassNumerator, fixed_spline_packed_coeff_eq, hz, ite_true, ite_false]
  rw [splineMassBlock, List.range'_succ, List.range'_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.foldl_cons, List.foldl_nil]
  simp only [splineMassStep, splineMassCoeff, ha, hb, Bool.false_eq_true, ite_false, ite_true]
  apply spline_mass_interval_ext <;> decide +kernel

/-- With the first and last cells checked, only the interior Horner block
must be supplied to finish the tail mass-to-norm comparison. -/
private theorem spline_tail_mass_ratio_of_middle
    (hm :
      splineMassBlock 72318 1
          ⟨1949285029876004618088325706967924125867520,
            1949285029876004618343855663284582945664000⟩ =
        splineMassFirstInput) :
    fixedSplineNormSq * 1.2828549921807222 ≤ fixedSplineMass := by
  apply spline_tail_mass_ratio_of_right
  have hc := spline_mass_block_join (m := 72318) (n := 1) (k := 1) spline_mass_last_block hm
  simpa only [Nat.reduceAdd] using hc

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
