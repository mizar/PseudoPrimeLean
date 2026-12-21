/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleCutoff
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Triangular logarithmic moments as ordinary integrals -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The signed tail integrand for a test derivative f. Below one we
subtract the mass of the whole distribution. Above one we use K alone. -/
@[expose]
noncomputable def triangleIntegrand (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 1 < t then Analysis.triangleModulus t * f t else (Analysis.triangleModulus t - 1) * f t

/-- Orient the interval from one to y. Integrating in t gives the
primitive increment, while averaging in y gives the signed tail. -/
private noncomputable def oriented (f : ℝ → ℝ) (t y : ℝ) : ℝ :=
  if 1 < t then (if t ≤ y then f t else 0) else (if y < t then -f t else 0)

/-- The upper and lower cells are measurable half-planes. -/
private theorem measurable_oriented {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (Function.uncurry (oriented f)) := by
  exact
    Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (Measurable.ite (measurableSet_le measurable_fst measurable_snd) (hf.comp measurable_fst)
        measurable_const)
      (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (hf.comp measurable_fst).neg
        measurable_const)

/-- At each height the random integrand is a constant times an indicator.
The mean absolute value equals the absolute mean since the sign is fixed. -/
private theorem oriented_slice (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.Integrable (oriented f t) triangleCDF.measure ∧
      (∫ y, oriented f t y ∂triangleCDF.measure) = triangleIntegrand f t ∧
      (∫ y, ‖oriented f t y‖ ∂triangleCDF.measure) = ‖triangleIntegrand f t‖ := by
  have aux (s : Set ℝ) (hs : MeasurableSet s) (v : ℝ) (he : oriented f t = s.indicator (fun _ ↦ v))
    (hv : triangleIntegrand f t = triangleCDF.measure.real s * v) :
    MeasureTheory.Integrable (oriented f t) triangleCDF.measure ∧
      (∫ y, oriented f t y ∂triangleCDF.measure) = triangleIntegrand f t ∧
      (∫ y, ‖oriented f t y‖ ∂triangleCDF.measure) = ‖triangleIntegrand f t‖ := by
    rw [he, hv]
    refine ⟨(MeasureTheory.integrable_const v).indicator hs, ?_, ?_⟩
    · rw [MeasureTheory.integral_indicator_const v hs, smul_eq_mul]
    · simp only [Set.indicator, apply_ite norm, norm_zero]
      change (∫ y, s.indicator (fun _ ↦ ‖v‖) y ∂triangleCDF.measure) = _
      rw [MeasureTheory.integral_indicator_const _ hs, smul_eq_mul, norm_mul,
        Real.norm_of_nonneg MeasureTheory.measureReal_nonneg]
  by_cases h : 1 < t
  · apply aux (Set.Ici t) measurableSet_Ici (f t)
    · funext y
      simp only [oriented, ite_eq_left h, Set.indicator, Set.mem_Ici]
    · rw [triangleIntegrand, ite_eq_left h, triangleCDF_tail ht.le]
  · apply aux (Set.Iio t) measurableSet_Iio (-f t)
    · funext y
      simp only [oriented, ite_eq_right h, Set.indicator, Set.mem_Iio]
    · rw [triangleIntegrand, ite_eq_right h, ← Set.compl_Ici,
        MeasureTheory.measureReal_compl measurableSet_Ici, MeasureTheory.probReal_univ,
        triangleCDF_tail ht.le]
      ring

/-- For each positive y, the signed slice integrates to the interval
integral from one to y, including the reversed orientation below one. -/
private theorem oriented_integral (f : ℝ → ℝ) {y : ℝ} (hy : 0 < y) :
    (∫ t in Set.Ioi (0 : ℝ), oriented f t y) = ∫ t in (1 : ℝ)..y, f t := by
  rcases le_total 1 y with h | h
  · have he : (fun t ↦ oriented f t y) = (Set.Ioc 1 y).indicator f := by
      funext t
      by_cases ht : 1 < t
      · simp only [oriented, ite_true, Set.indicator, Set.mem_Ioc, ht, true_and]
      · have hn : ¬y < t := not_lt.mpr ((le_of_not_gt ht).trans h)
        simp only [oriented, ite_eq_right hn, Set.indicator, Set.mem_Ioc, ht, false_and, ite_false]
    rw [he, MeasureTheory.integral_indicator measurableSet_Ioc,
      MeasureTheory.Measure.restrict_restrict_of_subset
        (show Set.Ioc 1 y ⊆ Set.Ioi (0 : ℝ) from fun _ ht ↦ zero_lt_one.trans ht.1),
      intervalIntegral.integral_of_le h]
  · have he : (fun t ↦ oriented f t y) = (Set.Ioc y 1).indicator (fun t ↦ -f t) := by
      funext t
      by_cases ht : 1 < t
      · have hn : ¬t ≤ y := not_le.mpr (h.trans_lt ht)
        simp only [oriented, ite_eq_left ht, ite_eq_right hn, Set.indicator, Set.mem_Ioc,
          not_le.mpr ht, and_false, ite_false]
      · simp only [oriented, ite_eq_right ht, Set.indicator, Set.mem_Ioc, le_of_not_gt ht, and_true]
    rw [he, MeasureTheory.integral_indicator measurableSet_Ioc,
      MeasureTheory.Measure.restrict_restrict_of_subset
        (show Set.Ioc y 1 ⊆ Set.Ioi (0 : ℝ) from fun _ ht ↦ hy.trans ht.1),
      MeasureTheory.integral_neg, intervalIntegral.integral_symm, intervalIntegral.integral_of_le h]

/-- Fubini converts a primitive vanishing at one to the signed tail integral.
Absolute integrability of that single real integral suffices for both conclusions. -/
theorem triangle_primitive {f F : ℝ → ℝ} (hf : Measurable f)
    (hi : MeasureTheory.IntegrableOn (triangleIntegrand f) (Set.Ioi 0))
    (hp : ∀ y : ℝ, 0 < y → (∫ t in (1 : ℝ)..y, f t) = F y) :
    MeasureTheory.Integrable F triangleCDF.measure ∧
      (∫ y, F y ∂triangleCDF.measure) = ∫ t in Set.Ioi (0 : ℝ), triangleIntegrand f t := by
  have h :
    MeasureTheory.Integrable (Function.uncurry (oriented f))
      ((MeasureTheory.volume.restrict (Set.Ioi 0)).prod triangleCDF.measure) := by
    apply (MeasureTheory.integrable_prod_iff (measurable_oriented hf).aestronglyMeasurable).mpr
    constructor
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      exact (oriented_slice f ht).1
    · apply hi.norm.congr
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      exact (oriented_slice f ht).2.2.symm
  have he : (fun y ↦ ∫ t in Set.Ioi (0 : ℝ), oriented f t y) =ᵐ[triangleCDF.measure] F := by
    filter_upwards [triangleCDF_positive] with y hy
    exact (oriented_integral f hy).trans (hp y hy)
  refine ⟨h.integral_prod_right.congr he, ?_⟩
  rw [← MeasureTheory.integral_congr_ae he, ← MeasureTheory.integral_integral_swap h]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  exact (oriented_slice f ht).2.1

/-- An integrable envelope for both large-height integrands follows by
differentiating -(log t + 2)/t and evaluating its limit at infinity. -/
private theorem log_tail_integrable :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ (1 + Real.log t) / t ^ 2) (Set.Ioi 1) := by
  apply
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' (g := fun t ↦ -(Real.log t + 2) / t) (l := 0)
  · intro t ht
    have hp : 0 < t := zero_lt_one.trans_le ht
    have hd := ((Real.hasDerivAt_log hp.ne').add_const 2).neg.div (hasDerivAt_id' t) hp.ne'
    convert hd using 1
    rw [neg_mul, inv_mul_cancel₀ hp.ne', Pi.neg_apply]
    ring
  · intro t ht
    exact div_nonneg (add_nonneg zero_le_one (Real.log_nonneg (le_of_lt ht))) (sq_nonneg _)
  · have he := (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero
    simp only [Real.rpow_one] at he
    have hd :=
      (Filter.tendsto_id :
          Filter.Tendsto (fun x : ℝ ↦ x) Filter.atTop Filter.atTop) |>.const_div_atTop
        2
    simpa only [id_eq, zero_add, neg_zero, neg_div, add_div] using (he.add hd).neg

/-- Near zero the quadratic deficit of K compensates for the singular
test derivative. Above one the tail is bounded by an integrable log weight. -/
theorem triangle_integrable {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi 0))
    (hs : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖f t‖ ≤ 1 / t ^ 2)
    (hu : ∀ t : ℝ, 1 < t → ‖f t‖ ≤ (1 + Real.log t) / t) :
    MeasureTheory.IntegrableOn (triangleIntegrand f) (Set.Ioi 0) := by
  have hc : ContinuousOn Analysis.triangleModulus (Set.Ioi 0) := fun _ ht ↦
    (Analysis.triangleModulus_continuousAt ht).continuousWithinAt
  have h₁ : MeasureTheory.IntegrableOn (triangleIntegrand f) (Set.Ioc 0 1) := by
    have he : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ (1 / 36 : ℝ)) (Set.Ioc 0 1) :=
      MeasureTheory.integrableOn_const
    have hi :=
      ((hc.sub (continuousOn_const (c := (1 : ℝ)))).mul hf).mono
        (show Set.Ioc 0 1 ⊆ Set.Ioi (0 : ℝ) from fun _ h ↦ h.1)
    apply MeasureTheory.Integrable.mono' he
    · apply (hi |>.aestronglyMeasurable measurableSet_Ioc).congr
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      rw [triangleIntegrand, ite_eq_right (not_lt.mpr ht.2), Pi.mul_apply, Pi.sub_apply]
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      rw [triangleIntegrand, ite_eq_right (not_lt.mpr ht.2), norm_mul,
        Real.norm_of_nonpos (sub_nonpos.mpr (Analysis.triangleModulus_le_one ht.1.le))]
      have hb : -(Analysis.triangleModulus t - 1) ≤ t ^ 2 / 36 := by
        linarith only [Analysis.triangleModulus_lower t]
      apply
        (mul_le_mul hb (hs t ht.1 ht.2) (norm_nonneg _)
            (div_nonneg (sq_nonneg _) (by norm_num only))).trans_eq
      rw [div_mul_div_comm, mul_comm (36 : ℝ), mul_div_mul_left _ _ (pow_ne_zero 2 ht.1.ne')]
  have h₂ : MeasureTheory.IntegrableOn (triangleIntegrand f) (Set.Ioi 1) := by
    have hi := (hc.mul hf).mono (Set.Ioi_subset_Ioi (show (0 : ℝ) ≤ 1 from zero_le_one))
    apply MeasureTheory.Integrable.mono' (MeasureTheory.Integrable.const_mul log_tail_integrable 6)
    · apply (hi.aestronglyMeasurable measurableSet_Ioi).congr
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      rw [triangleIntegrand, ite_eq_left (show 1 < t from ht), Pi.mul_apply]
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have hp : 0 < t := zero_lt_one.trans ht
      rw [triangleIntegrand, ite_eq_left (show 1 < t from ht), norm_mul,
        Real.norm_of_nonneg (Analysis.triangleModulus_pos hp).le]
      apply
        (mul_le_mul (Analysis.triangleModulus_tail (le_of_lt ht)) (hu t ht) (norm_nonneg _)
            (div_nonneg (by norm_num only) hp.le)).trans_eq
      ring
  rw [← Set.Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 from zero_le_one)]
  exact h₁.union h₂

/-- Absolute convergence of the integral for the first logarithmic moment. -/
theorem triangle_log_integrable :
    MeasureTheory.IntegrableOn (triangleIntegrand fun t ↦ 1 / t) (Set.Ioi 0) := by
  apply
    triangle_integrable (f := fun t ↦ 1 / t)
      (continuousOn_const.div continuousOn_id fun _ ht ↦ (ne_of_gt (show 0 < _ from ht)))
  · intro t ht hu
    rw [Real.norm_of_nonneg (one_div_nonneg.mpr ht.le)]
    exact
      one_div_le_one_div_of_le (pow_pos ht 2)
        (by linarith only [mul_le_mul_of_nonneg_left hu ht.le])
  · intro t ht
    have hp := (zero_lt_one.trans ht).le
    rw [Real.norm_of_nonneg (one_div_nonneg.mpr hp)]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Real.log_nonneg ht.le)) hp

/-- Absolute convergence of the log-weighted integral. The estimate
-log t ≤ 1/t - 1 handles the singularity at zero. -/
theorem triangle_log_sq_integrable :
    MeasureTheory.IntegrableOn (triangleIntegrand fun t ↦ Real.log t / t) (Set.Ioi 0) := by
  have hn (x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) : x ≠ 0 := ne_of_gt hx
  apply
    triangle_integrable (f := fun t ↦ Real.log t / t)
      ((continuousOn_id.log hn).div continuousOn_id hn)
  · intro t ht hu
    have he := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    rw [Real.log_inv] at he
    rw [Real.norm_of_nonpos (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos ht.le hu) ht.le), ←
      neg_div, sq, ← div_div]
    exact
      div_le_div_of_nonneg_right
        (by
          rw [one_div]; linarith only [he])
        ht.le
  · intro t ht
    have hp := (zero_lt_one.trans ht).le
    rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg ht.le) hp)]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hp

/-- The first logarithmic moment is the integral of the signed tail divided by t.
The identity also proves integrability with respect to the cutoff law. -/
theorem triangle_log_eq :
    MeasureTheory.Integrable Real.log triangleCDF.measure ∧
      (∫ y, Real.log y ∂triangleCDF.measure) =
        ∫ t in Set.Ioi (0 : ℝ), triangleIntegrand (fun u ↦ 1 / u) t := by
  apply
    triangle_primitive (f := fun t ↦ 1 / t) (measurable_const.div measurable_id)
      triangle_log_integrable
  intro y hy
  have hp (x : ℝ) (hx : x ∈ Set.uIcc 1 y) : x ≠ 0 :=
    (lt_of_lt_of_le (lt_min zero_lt_one hy) hx.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.log) (f' := fun t ↦ 1 / t)
      (fun x hx ↦ by
        rw [one_div]; exact Real.hasDerivAt_log (hp x hx))
      ((continuousOn_const.div continuousOn_id hp).intervalIntegrable),
    Real.log_one, sub_zero]

/-- Half the second moment is the signed tail integral weighted by log t / t.
The primitive vanishes at one, so no boundary constant remains. -/
theorem triangle_log_sq_eq :
    MeasureTheory.Integrable (fun y ↦ Real.log y ^ 2 / 2) triangleCDF.measure ∧
      (∫ y, Real.log y ^ 2 / 2 ∂triangleCDF.measure) =
        ∫ t in Set.Ioi (0 : ℝ), triangleIntegrand (fun u ↦ Real.log u / u) t := by
  apply
    triangle_primitive (f := fun t ↦ Real.log t / t) (Real.measurable_log.div measurable_id)
      triangle_log_sq_integrable
  intro y hy
  have hp (x : ℝ) (hx : x ∈ Set.uIcc 1 y) : x ≠ 0 :=
    (lt_of_lt_of_le (lt_min zero_lt_one hy) hx.1).ne'
  have hd (x : ℝ) (hx : x ∈ Set.uIcc 1 y) :
    HasDerivAt (fun u ↦ Real.log u ^ 2 / 2) (Real.log x / x) x := by
    convert ((Real.hasDerivAt_log (hp x hx)).pow 2).div_const 2 using 1
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuousOn_id.log hp).div continuousOn_id hp).intervalIntegrable),
    Real.log_one]
  ring

/-- The two ordinary integrals from the triangular smoothing argument.
Their convergence follows from the quadratic deficit and the tail bound. -/
@[expose]
def TriangleIntegralBounds : Prop :=
  (∫ t in Set.Ioi (0 : ℝ), triangleIntegrand (fun u ↦ 1 / u) t) ≤ 1.711829 ∧
    (∫ t in Set.Ioi (0 : ℝ), triangleIntegrand (fun u ↦ Real.log u / u) t) ≤ 2.0224

/-- The ordinary integrals give the required bounds on both raw moments.
The second primitive is half the square, hence the factor two. -/
theorem triangle_moments_of_integrals (hb : TriangleIntegralBounds) : TriangleLogMoments := by
  obtain ⟨h₁, he⟩ := triangle_log_eq
  obtain ⟨h₂, hf⟩ := triangle_log_sq_eq
  have hs : MeasureTheory.Integrable (fun y ↦ Real.log y ^ 2) triangleCDF.measure := by
    simpa only [div_mul_cancel₀ _ (by norm_num only : (2 : ℝ) ≠ 0)] using h₂.mul_const 2
  rw [MeasureTheory.integral_div] at hf
  exact ⟨h₁, hs, he.trans_le hb.1, by linarith only [hf, hb.2]⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
