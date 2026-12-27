/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.MeanSquareCauchySchwarz

/-! # From local complex amplitudes to a lower bound for a weighted square integral -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- For a continuous complex function on [a,b] with a ≤ b, the square
of the integral norm is at most the length times the integral of the
squared norm. Use interval Cauchy-Schwarz with the constant one.
This form uses the same closed sets as the disjoint union step. -/
theorem norm_integral_Icc_sq_le {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ‖∫ t in Set.Icc a b, f t‖ ^ 2 ≤ (b - a) * ∫ t in Set.Icc a b, ‖f t‖ ^ 2 := by
  have h :=
    ExponentialMeanSquare.norm_intervalIntegral_mul_sq_le hab (f := fun _ => (1 : ℂ))
      continuousOn_const hf
  simpa only [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    one_mul, norm_one, one_pow, MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le hab,
    smul_eq_mul, mul_one] using h

/-- On [a,b], weight the square of the norm of a continuous complex
function by c+t. The left endpoint gives a lower bound for this
weight. This is the local estimate for translated averages. -/
theorem integral_sq_le_affine {f : ℝ → ℂ} {a b c : ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    (c + a) * (∫ t in Set.Icc a b, ‖f t‖ ^ 2) ≤ ∫ t in Set.Icc a b, (c + t) * ‖f t‖ ^ 2 := by
  have hs : ContinuousOn (fun t => ‖f t‖ ^ 2) (Set.Icc a b) := hf.norm.pow 2
  rw [← MeasureTheory.integral_const_mul]
  exact
    MeasureTheory.setIntegral_mono_on (continuousOn_const.mul hs).integrableOn_Icc
      ((continuousOn_const.add continuousOn_id).mul hs).integrableOn_Icc measurableSet_Icc
      fun t ht => mul_le_mul_of_nonneg_right (add_le_add_right ht.1 c) (sq_nonneg _)

/-- The sum of the integrals on a finite disjoint family of measurable
subsets is bounded by the integral of a nonnegative integrable function
on a measurable outer set. Integrate over the union, then restrict.
This combines local amplitude estimates without listing the subsets. -/
theorem sum_local_integrals_le {ι : Type*} [Fintype ι] {f : ℝ → ℝ} {s : ι → Set ℝ} {u : Set ℝ}
    (hu : MeasurableSet u) (hi : MeasureTheory.IntegrableOn f u) (hp : ∀ x ∈ u, 0 ≤ f x)
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise fun i j => Disjoint (s i) (s j))
    (hsub : ∀ i, s i ⊆ u) : ∑ i, ∫ t in s i, f t ≤ ∫ t in u, f t := by
  rw [← MeasureTheory.integral_iUnion_fintype hs hd (fun i => hi.mono_set (hsub i))]
  exact
    MeasureTheory.setIntegral_mono_set hi (MeasureTheory.ae_restrict_of_forall_mem hu hp)
      (Filter.Eventually.of_forall fun _ ht => Set.iUnion_subset hsub ht)

end PseudoPrime.Analysis
