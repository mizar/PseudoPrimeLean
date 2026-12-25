/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCosineMellin

/-! # Interchanging a cell average with the cosine Mellin integral -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The unit square carries independent uniform coordinates for a cell.
The half-open convention matches interval integration. -/
private noncomputable abbrev squareMeasure : MeasureTheory.Measure (ℝ × ℝ) :=
  (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
    (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))

/-- Continuous functions are integrable on the square by extension
to its compact closure. This applies to the integrated power as well. -/
private theorem square_integrable {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    MeasureTheory.Integrable f squareMeasure := by
  rw [squareMeasure, MeasureTheory.Measure.prod_restrict]
  exact
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

/-- The scaled complement at frequency u and distance x includes the
factor p so that its integral is exactly the reflected power moment. -/
@[expose]
noncomputable def cosineWeight (p u x : ℝ) : ℝ :=
  p * (u ^ (-p - 1) * (1 - Real.cos (u * x)))

/-- The scalar transform gives the integral of the normalized weight
at each distance. This is the row formula for the square integral. -/
private theorem weight_integral {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    (∫ u in Set.Ioi (0 : ℝ), cosineWeight p u x) =
      Real.Gamma (1 - p) * Real.cos (Real.pi * p / 2) * |x| ^ p := by
  unfold cosineWeight
  rw [MeasureTheory.integral_const_mul, mellin_cosine_complement hp]

/-- Every row is integrable because its integral is positive off the
diagonal, and the integrand vanishes identically on the diagonal. -/
private theorem weight_integrable {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    MeasureTheory.IntegrableOn (fun u ↦ cosineWeight p u x) (Set.Ioi 0) := by
  by_cases hx : x = 0
  · simp only [hx, cosineWeight, mul_zero, Real.cos_zero, sub_self]
    exact MeasureTheory.integrable_zero _ _ _
  have hc :=
    Real.cos_pos_of_mem_Ioo
      (show Real.pi * p / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans (half_pos (mul_pos Real.pi_pos hp.1)),
          div_lt_div_of_pos_right (mul_lt_of_lt_one_right Real.pi_pos hp.2) two_pos⟩)
  by_contra h
  exact
    (mul_pos (mul_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hp.2)) hc)
          (Real.rpow_pos_of_pos (abs_pos.mpr hx) p)).ne'
      ((weight_integral hp x).symm.trans (MeasureTheory.integral_undef h))

/-- For a continuous distance function on the square, nonnegativity
reduces absolute integrability to the continuous power moment. -/
private theorem square_weight_integrable {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {d : ℝ × ℝ → ℝ}
    (hd : Continuous d) :
    MeasureTheory.Integrable (Function.uncurry fun z u ↦ cosineWeight p u (d z))
      (squareMeasure.prod (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))) := by
  have hm : Measurable (Function.uncurry fun z u ↦ cosineWeight p u (d z)) :=
    measurable_const.mul
      ((measurable_snd.pow_const (-p - 1)).mul
        (measurable_const.sub (measurable_snd.mul (hd.measurable.comp measurable_fst)).cos))
  refine
    (MeasureTheory.integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun z ↦ weight_integrable hp (d z), ?_⟩
  have hi :=
    square_integrable
      (continuous_const.mul (hd.abs.rpow_const (p := p) fun _ ↦ Or.inr hp.1.le) (f := fun _ ↦
        Real.Gamma (1 - p) * Real.cos (Real.pi * p / 2)))
  apply hi.congr
  refine Filter.Eventually.of_forall fun z ↦ ?_
  dsimp only [Pi.mul_apply]
  rw [← weight_integral hp]
  apply MeasureTheory.integral_congr_ae
  refine (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_
  exact
    (Real.norm_of_nonneg
        (mul_nonneg hp.1.le
          (mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _)
            (sub_nonneg.mpr (Real.cos_le_one _))))).symm

/-- A cell difference is continuous in the two uniform coordinates.
This permits integration on the square before averaging over cells. -/
private theorem cell_continuous (i j : ℕ) :
    Continuous (fun z : ℝ × ℝ ↦ ((i : ℝ) + z.1 - (j + z.2)) / 48) := by
  exact
    ((continuous_const.add continuous_fst).sub (continuous_const.add continuous_snd)).div_const _

/-- For a continuous test function, the cell average is the product integral
of its value at the cell difference, by Fubini on the unit square. -/
private theorem cell_square (i j : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    pairCell i j f = ∫ z, f (((i : ℝ) + z.1 - (j + z.2)) / 48) ∂squareMeasure := by
  have h := MeasureTheory.integral_prod _ (square_integrable (hf.comp (cell_continuous i j)))
  simpa only [pairCell, intervalIntegral.integral_of_le zero_le_one, Function.comp_apply] using
    h.symm

/-- In each cell the frequency integral is absolutely convergent and
equals the power moment times the reflected Gamma factor. Both claims
follow from product integrability and the scalar transform. -/
theorem cell_mellin {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (i j : ℕ) :
    MeasureTheory.IntegrableOn (fun u ↦ pairCell i j (cosineWeight p u)) (Set.Ioi 0) ∧
      (∫ u in Set.Ioi (0 : ℝ), pairCell i j (cosineWeight p u)) =
        Real.Gamma (1 - p) * Real.cos (Real.pi * p / 2) * pairCell i j (fun x ↦ |x| ^ p) := by
  have hi := square_weight_integrable hp (cell_continuous i j)
  have hc (u : ℝ) : Continuous (cosineWeight p u) :=
    continuous_const.mul
      (continuous_const.mul
        (continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
  simp only [cell_square i j (hc _)]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← MeasureTheory.integral_integral_swap hi,
    cell_square i j (f := fun x ↦ |x| ^ p) (continuous_id.abs.rpow_const fun _ ↦ Or.inr hp.1.le), ←
    MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ weight_integral hp _)

/-- A cell has unit mass. For fixed frequency, linearity of the square
integral therefore subtracts the cosine average from one. -/
theorem cell_weight_eq (i j : ℕ) (p u : ℝ) :
    pairCell i j (cosineWeight p u) =
      p * (u ^ (-p - 1) * (1 - pairCell i j (fun x ↦ Real.cos (u * x)))) := by
  have hc : Continuous (fun x : ℝ ↦ Real.cos (u * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hw : Continuous (cosineWeight p u) :=
    continuous_const.mul (continuous_const.mul (continuous_const.sub hc))
  have ho : (∫ _z, (1 : ℝ) ∂squareMeasure) = 1 := by
    have h := cell_square i j (f := fun _ ↦ (1 : ℝ)) continuous_const
    simpa only [pairCell, intervalIntegral.integral_const, sub_zero, one_smul] using h.symm
  have hi :
    MeasureTheory.Integrable (fun z ↦ Real.cos (u * (((i : ℝ) + z.1 - (j + z.2)) / 48)))
      squareMeasure :=
    square_integrable (hc.comp (cell_continuous i j))
  rw [cell_square i j hw, cell_square i j hc]
  unfold cosineWeight
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub (square_integrable continuous_const) hi, ho]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
