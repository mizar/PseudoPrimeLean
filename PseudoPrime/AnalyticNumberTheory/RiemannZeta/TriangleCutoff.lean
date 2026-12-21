/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.MeasureTheory.Measure.Stieltjes
public import PseudoPrime.Analysis.TriangleModulus
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleReciprocal

/-! # Stieltjes measure of the triangular cutoff -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The cumulative mass 1-K(max(t,0)) is continuous even at zero.
There the variance bound squeezes the modulus between two functions
with common limit one. -/
private theorem triangle_cdf_continuous :
    Continuous (fun t : ℝ ↦ 1 - Analysis.triangleModulus (max t 0)) := by
  apply continuous_const.sub
  apply continuous_iff_continuousAt.mpr
  intro t
  have hc : ContinuousAt (fun x : ℝ ↦ max x 0) t := continuousAt_id.max continuousAt_const
  rcases (le_max_right t 0).eq_or_lt with h | h
  · have hl := (continuousAt_const (y := (1 : ℝ))).sub ((hc.pow 2).div_const 36)
    have he := hl.tendsto
    simp only [Pi.sub_apply, Pi.pow_apply, ← h] at he
    norm_num only at he
    change Filter.Tendsto _ _ (nhds (Analysis.triangleModulus (max t 0)))
    rw [← h, Analysis.triangleModulus_zero]
    exact
      he.squeeze tendsto_const_nhds (fun x ↦ Analysis.triangleModulus_lower (max x 0))
        (fun x ↦ Analysis.triangleModulus_le_one (le_max_right x 0))
  · exact (Analysis.triangleModulus_continuousAt h).comp (f := fun x ↦ max x 0) hc

/-- Distribution function whose survival probabilities are the triangular
Fourier moduli. Truncating the argument at zero puts all mass on [0,∞). -/
noncomputable def triangleCDF : StieltjesFunction ℝ where
  toFun t := 1 - Analysis.triangleModulus (max t 0)
  mono' := by
    intro x y hxy
    apply sub_le_sub_left
    rcases (le_max_right x 0).eq_or_lt with h | h
    · rw [← h, Analysis.triangleModulus_zero]
      exact Analysis.triangleModulus_le_one (le_max_right y 0)
    · have ht := show max x 0 ≤ max y 0 from max_le_max hxy le_rfl
      exact Analysis.triangleModulus_antitone h (h.trans_le ht) ht
  right_continuous' := fun _ ↦ triangle_cdf_continuous.continuousWithinAt

/-- The distribution vanishes on the negative axis. -/
private theorem triangle_cdf_bot : Filter.Tendsto triangleCDF Filter.atBot (nhds 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with t ht
  change 0 = 1 - Analysis.triangleModulus (max t 0)
  rw [max_eq_right ht, Analysis.triangleModulus_zero, sub_self]

/-- The decay of the modulus gives total mass one. -/
private theorem triangle_cdf_top : Filter.Tendsto triangleCDF Filter.atTop (nhds 1) := by
  have h :
    Filter.Tendsto (fun t : ℝ ↦ Analysis.triangleModulus (max t 0)) Filter.atTop (nhds 0) := by
    apply
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_const_nhds (x := (6 : ℝ))).div_atTop Filter.tendsto_id)
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
      exact (Analysis.triangleModulus_pos ((zero_lt_one.trans_le ht).trans_le (le_max_left t 0))).le
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
      rw [max_eq_left (zero_le_one.trans ht)]
      exact Analysis.triangleModulus_tail ht
  have he := h.const_sub 1
  rw [sub_zero] at he
  exact he

/-- The Stieltjes measure of the triangular cutoff is a probability
measure by the limits of its distribution function at both ends. -/
instance triangleCDF_probability : MeasureTheory.IsProbabilityMeasure triangleCDF.measure :=
  triangleCDF.isProbabilityMeasure triangle_cdf_bot triangle_cdf_top

/-- The random cutoff is positive almost surely. There is no atom at zero. -/
theorem triangleCDF_positive : ∀ᵐ y ∂triangleCDF.measure, 0 < y := by
  rw [MeasureTheory.ae_iff]
  simp only [not_lt]
  change triangleCDF.measure (Set.Iic 0) = 0
  rw [triangleCDF.measure_Iic triangle_cdf_bot]
  change ENNReal.ofReal (1 - Analysis.triangleModulus (max 0 0) - 0) = 0
  rw [max_self, Analysis.triangleModulus_zero, sub_self, sub_zero, ENNReal.ofReal_zero]

/-- At every nonnegative height the closed upper tail has mass K(y).
Continuity identifies the left limit, including at y = 0. -/
theorem triangleCDF_tail {y : ℝ} (hy : 0 ≤ y) :
    triangleCDF.measure.real (Set.Ici y) = Analysis.triangleModulus y := by
  have hc : Continuous (triangleCDF : ℝ → ℝ) := triangle_cdf_continuous
  rw [MeasureTheory.measureReal_def, triangleCDF.measure_Ici triangle_cdf_top,
    (hc.continuousWithinAt (s := Set.Iic y) (x := y)).leftLim_eq]
  change (ENNReal.ofReal (1 - (1 - Analysis.triangleModulus (max y 0)))).toReal = _
  rw [max_eq_left hy, sub_sub_cancel, ENNReal.toReal_ofReal]
  rcases hy.eq_or_lt with h | h
  · rw [← h, Analysis.triangleModulus_zero]
    exact zero_le_one
  · exact (Analysis.triangleModulus_pos h).le

/-- Scaling the cutoff by 1/a makes its survival function K(at).
This realizes the triangular Fourier weight as an average over heights. -/
theorem triangle_map_tail {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    (triangleCDF.measure.map (fun y ↦ y / a)).real (Set.Ici t) =
      Analysis.triangleModulus (a * t) := by
  have he : (fun y : ℝ ↦ y / a) ⁻¹' Set.Ici t = Set.Ici (a * t) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Ici, le_div_iff₀ ha, mul_comm t a]
  rw [MeasureTheory.measureReal_def,
    MeasureTheory.Measure.map_apply
      (show Measurable (fun y : ℝ ↦ y / a) from measurable_id.div_const a) measurableSet_Ici,
    he]
  exact triangleCDF_tail (mul_nonneg ha.le ht)

/-- The two logarithmic moments needed to evaluate the averaged
reciprocal bound. Integrability rules out the totalized zero integral.
The constants are upper bounds for the first and second raw moments. -/
@[expose]
def TriangleLogMoments : Prop :=
  MeasureTheory.Integrable Real.log triangleCDF.measure ∧
    MeasureTheory.Integrable (fun y ↦ Real.log y ^ 2) triangleCDF.measure ∧
    (∫ y, Real.log y ∂triangleCDF.measure) ≤ 1.711829 ∧
    (∫ y, Real.log y ^ 2 ∂triangleCDF.measure) ≤ 4.0448

/-- Expand a shifted square before integration and use the two moment bounds. -/
private theorem shifted_log_square (hm : TriangleLogMoments) {q : ℝ} (hq : 0 ≤ q) :
    (∫ y, q ^ 2 + 2 * q * Real.log y + Real.log y ^ 2 ∂triangleCDF.measure) ≤
      q ^ 2 + 2 * q * 1.711829 + 4.0448 := by
  obtain ⟨hl, hs, h₁, h₂⟩ := hm
  have hc := MeasureTheory.integrable_const (μ := triangleCDF.measure) (q ^ 2)
  have hd := hl.const_mul (2 * q)
  have hh : MeasureTheory.Integrable (fun x ↦ q ^ 2 + 2 * q * Real.log x) triangleCDF.measure :=
    hc.add hd
  rw [MeasureTheory.integral_add hh hs, MeasureTheory.integral_add hc hd,
    MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
    MeasureTheory.integral_const_mul]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (mul_nonneg two_pos.le hq))) h₂

/-- The two moment bounds control the mean logarithmic square after scaling.
The coefficient of the first moment is nonnegative when 2πa ≤ 1. -/
private theorem triangle_mean_square (hm : TriangleLogMoments) {a : ℝ} (ha : 0 < a)
    (hq : 0 ≤ -Real.log (2 * Real.pi * a)) :
    let q := -Real.log (2 * Real.pi * a)
    let μ := triangleCDF.measure.map (fun y ↦ y / a)
    MeasureTheory.Integrable reciprocalMain μ ∧
      (∫ t, reciprocalMain t ∂μ) ≤ (q ^ 2 + 2 * q * 1.711829 + 4.0448) / (2 * Real.pi) := by
  intro q μ
  have hl := hm.1
  have hs := hm.2.1
  have hf : Measurable (fun y : ℝ ↦ y / a) := measurable_id.div_const a
  have hg : Measurable reciprocalMain := by
    unfold reciprocalMain
    exact (((measurable_id.div_const (2 * Real.pi)).log).pow_const 2).div_const _
  have he :
    (fun t ↦ reciprocalMain (t / a)) =ᵐ[triangleCDF.measure]
      (fun t ↦ (q ^ 2 + 2 * q * Real.log t + Real.log t ^ 2) / (2 * Real.pi)) := by
    filter_upwards [triangleCDF_positive] with t ht
    unfold reciprocalMain
    rw [show t / a / (2 * Real.pi) = t / (2 * Real.pi * a) by ring,
      Real.log_div ht.ne' (mul_pos (mul_pos two_pos Real.pi_pos) ha).ne']
    dsimp only [q]
    ring
  have hc := MeasureTheory.integrable_const (μ := triangleCDF.measure) (q ^ 2)
  have hd := hl.const_mul (2 * q)
  constructor
  · apply (MeasureTheory.integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable).mpr
    exact (((hc.add hd).add hs).div_const _).congr he.symm
  · rw [MeasureTheory.integral_map hf.aemeasurable hg.aestronglyMeasurable,
      MeasureTheory.integral_congr_ae he, MeasureTheory.integral_div]
    exact div_le_div_of_nonneg_right (shifted_log_square hm hq) (mul_pos two_pos Real.pi_pos).le

/-- Multiplicity-weighted reciprocal ordinate with one-sided triangular
damping at scale a. The value vanishes off the nontrivial zero set. -/
noncomputable def triangleZeroWeight (a : ℝ) (ρ : ℂ) : ℝ :=
  if riemannZeta ρ = 0 ∧ 0 ≤ ρ.re then
    Analysis.triangleModulus (a * |ρ.im|) * ((riemannZetaZeroMultiplicity ρ : ℝ) / |ρ.im|)
  else 0

/-- Under RH and the two triangular moment estimates the damped
reciprocal series converges. For 0 < a ≤ 0.0066 its upper bound
retains the saving from the four finite cutoff corrections. -/
theorem triangle_zero_sum_le (hRH : RiemannHypothesis) (hm : TriangleLogMoments) {a : ℝ}
    (ha : 0 < a) (hu : a ≤ 0.0066) :
    let q := -Real.log (2 * Real.pi * a)
    Summable (triangleZeroWeight a) ∧
      ∑' ρ, triangleZeroWeight a ρ ≤
        (q ^ 2 + 2 * q * 1.711829 + 4.0448) / (2 * Real.pi) - 7 / 10000 := by
  intro q
  have hq : 0 ≤ q := by
    apply neg_nonneg.mpr
    apply Real.log_nonpos (mul_pos (mul_pos two_pos Real.pi_pos) ha).le
    linarith only [mul_le_mul_of_nonneg_right Real.pi_lt_four.le ha.le, hu]
  let μ := triangleCDF.measure.map (fun y ↦ y / a)
  have hf : Measurable (fun y : ℝ ↦ y / a) := measurable_id.div_const a
  have : MeasureTheory.IsProbabilityMeasure μ := by
    constructor
    unfold μ
    rw [MeasureTheory.Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ,
      MeasureTheory.measure_univ]
  have hp : ∀ᵐ t ∂μ, 0 ≤ t := by
    apply (MeasureTheory.ae_map_iff hf.aemeasurable measurableSet_Ici).mpr
    exact triangleCDF_positive.mono fun _ ht ↦ (div_pos ht ha).le
  obtain ⟨hi, he⟩ := triangle_mean_square hm ha hq
  have hk (t : ℝ) (ht : 0 ≤ t) : 1 - (a * t) ^ 2 / 36 ≤ μ.real (Set.Ici t) :=
    (Analysis.triangleModulus_lower _).trans_eq (triangle_map_tail ha ht).symm
  have h := reciprocal_triangle_sum hRH μ hp hi ha.le hu hk
  have hw (ρ : ℂ) : μ.real (Set.Ici |ρ.im|) = Analysis.triangleModulus (a * |ρ.im|) :=
    triangle_map_tail ha (abs_nonneg _)
  simp only [hw] at h
  exact ⟨h.1, h.2.trans (sub_le_sub he le_rfl)⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
