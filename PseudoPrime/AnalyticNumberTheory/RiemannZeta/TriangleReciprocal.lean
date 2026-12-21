/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroReciprocalIntegratedRH
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroReciprocal100Brackets
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100Signs
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroCountBudgetRH
import PseudoPrime.Analysis.LogTaylorBounds
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroReciprocalFrom40

/-! # Averaging reciprocal zero sums with a triangular cutoff -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The certified first 29 positive ordinates give both the count and
the reciprocal sum at 100. This supplies the common anchor for the tail. -/
theorem reciprocal_anchor_of_RH (hRH : RiemannHypothesis) :
    zeroCount 100 = 58 ∧ zeroReciprocalSum 100 ≤ 11846 / 10000 := by
  obtain ⟨g, hm, hp, hu, hz, hl, _⟩ := low_zero_100_exists
  exact head100_of_count hRH g hm hp hu hz (count_100_eq_58_of_RH hRH).le hl

/-- For T ≥ 256 use the tangent at 256 to control both error terms
in the integrated reciprocal formula by linear functions of T. -/
private theorem log_tangent_256 {T : ℝ} (hT : 256 ≤ T) : Real.log T ≤ T / 256 + 4.55 := by
  have hp : 0 < T := by linarith only [hT]
  have h := Real.log_le_sub_one_of_pos (div_pos hp (by norm_num only : (0 : ℝ) < 256))
  rw [Real.log_div hp.ne' (by norm_num only)] at h
  have he : Real.log 256 = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num only, Real.log_pow, Nat.cast_ofNat]
  linarith only [h, he, Real.log_two_lt_d9]

/-- A tangent at 400 bounds log T on the last band. -/
private theorem log_tangent_400 {T : ℝ} (hT : 400 ≤ T) : Real.log T ≤ T / 400 + 5 := by
  have hp : 0 < T := by linarith only [hT]
  have h := Real.log_le_sub_one_of_pos (div_pos hp (by norm_num only : (0 : ℝ) < 400))
  rw [Real.log_div hp.ne' (by norm_num only)] at h
  have he :=
    Analysis.rationalLogIntervalCheck_sound (N := 400) (j := 9) (n := 14) (lo := 5) (hi := 6)
      (by decide +kernel)
  norm_num only [Rat.cast_ofNat] at he
  linarith only [h, he.2]

/-- Transfer upper bounds for the count and integrated errors to the
reciprocal sum using the negative limiting constant at the anchor. -/
private theorem reciprocal_with_errors (hRH : RiemannHypothesis) {T c r : ℝ} (hT : 256 ≤ T)
    (hc : 3 / 4 * Real.log T + 16 / 5 + 1 / 500 ≤ c * T)
    (hr : 16 + 7 / 5 * Real.log T + 9 / 10 ≤ r * T ^ 2) :
    zeroReciprocalSum T ≤
      (Real.log (T / (2 * Real.pi))) ^ 2 / (2 * Real.pi) - 317 / 10000 + c + r := by
  have hp : 0 < T := by linarith only [hT]
  have hbase : 2 * Real.pi * Real.exp 1 ≤ T := by
    have h :=
      mul_le_mul Real.pi_lt_four.le Real.exp_one_lt_three.le (Real.exp_pos 1).le
        (by norm_num only : (0 : ℝ) ≤ 4)
    linarith only [h, hT]
  have h := zero_count_budget_of_RH hRH hbase
  change |zeroCountError T| ≤ _ at h
  have hr' : 2 / (5 * T) ≤ 1 / 500 := by
    apply (div_le_iff₀ (by linarith only [hp] : 0 < 5 * T)).mpr
    linarith only [hT]
  have hq : zeroCountError T / T ≤ c := by
    apply (div_le_iff₀ hp).mpr
    linarith only [(abs_le.mp h).2, hc, hr']
  obtain ⟨hcount, hs⟩ := reciprocal_anchor_of_RH hRH
  have he := zeroReciprocalConstant_anchor_error hRH (show 100 ≤ T by linarith only [hT])
  have ha := (div_le_iff₀ (sq_pos_of_pos hp)).mpr hr
  rw [Real.log_div hp.ne' (mul_pos two_pos Real.pi_pos).ne']
  linarith only [(abs_le.mp he).1, ha, hq, zeroReciprocalConstant_le_sharp hRH hcount hs]

/-- Beyond 256 the logarithmic main term overestimates the reciprocal
sum by at least 0.002, by the count and integrated error budgets. -/
theorem reciprocal_gap_256 (hRH : RiemannHypothesis) {T : ℝ} (hT : 256 ≤ T) :
    zeroReciprocalSum T ≤ (Real.log (T / (2 * Real.pi))) ^ 2 / (2 * Real.pi) - 2 / 1000 := by
  have hp : 0 ≤ T := by linarith only [hT]
  apply (reciprocal_with_errors hRH hT (c := 0.029) (r := 0.0007) ?_ ?_).trans
  · linarith only
  · linarith only [log_tangent_256 hT, hT]
  · linarith only [log_tangent_256 hT, mul_le_mul_of_nonneg_right hT hp, hT]

/-- At and above height 400 the same calculation leaves a saving
of 0.012, enough to absorb the contributions at all lower cutoffs. -/
theorem reciprocal_gap_400 (hRH : RiemannHypothesis) {T : ℝ} (hT : 400 ≤ T) :
    zeroReciprocalSum T ≤ (Real.log (T / (2 * Real.pi))) ^ 2 / (2 * Real.pi) - 12 / 1000 := by
  have hp : 0 ≤ T := by linarith only [hT]
  apply
    (reciprocal_with_errors hRH (show 256 ≤ T by linarith only [hT]) (c := 0.0193) (r := 0.0004) ?_
        ?_).trans
  · linarith only
  · linarith only [log_tangent_400 hT, hT]
  · linarith only [log_tangent_400 hT, mul_le_mul_of_nonneg_right hT hp, hT]

/-- The logarithmic main term for both signs of the zero ordinates,
as a function of the cutoff used in partial summation. -/
@[expose]
noncomputable def reciprocalMain (T : ℝ) : ℝ :=
  (Real.log (T / (2 * Real.pi))) ^ 2 / (2 * Real.pi)

/-- Subtract the high-cutoff saving and add the successive differences
of the low-height error bounds, only below the corresponding cutoffs. -/
private theorem reciprocal_bands (hRH : RiemannHypothesis) {T : ℝ} (ht : 0 ≤ T) :
    zeroReciprocalSum T ≤
      reciprocalMain T - 12 / 1000 + (Set.Iio (400 : ℝ)).indicator (fun _ ↦ (10 : ℝ) / 1000) T +
        (Set.Iio (256 : ℝ)).indicator (fun _ ↦ (43 : ℝ) / 1000) T +
        (Set.Iio (100 : ℝ)).indicator (fun _ ↦ (359 : ℝ) / 1000) T +
        (Set.Iio (40 : ℝ)).indicator (fun _ ↦ (7846 : ℝ) / 10000) T := by
  obtain ⟨hc, hh⟩ := reciprocal_anchor_of_RH hRH
  simp only [reciprocalMain, Set.indicator, Set.mem_Iio]
  rcases lt_or_ge T 40 with h | h
  · rw [ite_eq_left h, ite_eq_left (show T < 100 by linarith only [h]),
      ite_eq_left (show T < 256 by linarith only [h]),
      ite_eq_left (show T < 400 by linarith only [h])]
    have he : zeroReciprocalSum T ≤ zeroReciprocalSum 100 := by
      rw [zeroReciprocalSum_eq, zeroReciprocalSum_eq]
      exact
        Finset.sum_le_sum_of_subset_of_nonneg (zerosUpTo_mono ht (by linarith only [h]))
          (fun _ _ _ ↦ div_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
    linarith only [he, hh,
      div_nonneg (sq_nonneg (Real.log (T / (2 * Real.pi)))) (mul_pos two_pos Real.pi_pos).le]
  rw [ite_eq_right (not_lt.mpr h)]
  rcases lt_or_ge T 100 with hb | hb
  · rw [ite_eq_left hb, ite_eq_left (show T < 256 by linarith only [hb]),
      ite_eq_left (show T < 400 by linarith only [hb])]
    linarith only [zeroReciprocal_bound_two_fifths hRH h]
  rw [ite_eq_right (not_lt.mpr hb)]
  rcases lt_or_ge T 256 with hd | hd
  · rw [ite_eq_left hd, ite_eq_left (show T < 400 by linarith only [hd])]
    linarith only [reciprocal_sum_of_head100 hRH hc (by linarith only [hh]) hb]
  rw [ite_eq_right (not_lt.mpr hd)]
  rcases lt_or_ge T 400 with he | he
  · rw [ite_eq_left he]
    linarith only [reciprocal_gap_256 hRH hd]
  · rw [ite_eq_right (not_lt.mpr he)]
    linarith only [reciprocal_gap_400 hRH he]

/-- Restrict a finite set of nontrivial zeros to the sampled cutoff.
All remaining summands occur with the same multiplicities in the closed sum. -/
private theorem reciprocal_restrict (S : Finset ℂ) (hz : ∀ ρ ∈ S, riemannZeta ρ = 0)
    (hr : ∀ ρ ∈ S, 0 ≤ ρ.re) {T : ℝ} (ht : 0 ≤ T) :
    ∑ ρ ∈ S, (Set.Ici |ρ.im|).indicator (fun _ ↦ (riemannZetaZeroMultiplicity ρ : ℝ) / |ρ.im|) T ≤
      zeroReciprocalSum T := by
  simp only [Set.indicator, Set.mem_Ici, ← Finset.sum_filter]
  rw [zeroReciprocalSum_eq]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ρ h
    obtain ⟨hm, hi⟩ := Finset.mem_filter.mp h
    exact (mem_zerosUpTo ht).mpr ⟨hz ρ hm, hr ρ hm, hi⟩
  · exact fun _ _ _ ↦ div_nonneg (Nat.cast_nonneg _) (abs_nonneg _)

/-- A probability measure on nonnegative cutoffs weights each zero by
the probability that the cutoff reaches it. Integrate the five pointwise
bounds, retaining the low-height corrections and the high-height saving. -/
theorem reciprocal_average_le (hRH : RiemannHypothesis) (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] (hp : ∀ᵐ T ∂μ, 0 ≤ T)
    (hi : MeasureTheory.Integrable reciprocalMain μ) (S : Finset ℂ)
    (hz : ∀ ρ ∈ S, riemannZeta ρ = 0) (hr : ∀ ρ ∈ S, 0 ≤ ρ.re) :
    ∑ ρ ∈ S, μ.real (Set.Ici |ρ.im|) * ((riemannZetaZeroMultiplicity ρ : ℝ) / |ρ.im|) ≤
      (∫ T, reciprocalMain T ∂μ) - 12 / 1000 + μ.real (Set.Iio 400) * (10 / 1000) +
        μ.real (Set.Iio 256) * (43 / 1000) +
        μ.real (Set.Iio 100) * (359 / 1000) +
        μ.real (Set.Iio 40) * (7846 / 10000) := by
  let f := fun ρ : ℂ ↦
    (Set.Ici |ρ.im|).indicator (fun _ ↦ (riemannZetaZeroMultiplicity ρ : ℝ) / |ρ.im|)
  have hf (ρ : ℂ) (_ : ρ ∈ S) : MeasureTheory.Integrable (f ρ) μ :=
    (MeasureTheory.integrable_const _).indicator measurableSet_Ici
  have ha :=
    (MeasureTheory.integrable_const (μ := μ) (43 / 1000 : ℝ)).indicator
      (measurableSet_Iio (a := (256 : ℝ)))
  have hb :=
    (MeasureTheory.integrable_const (μ := μ) (359 / 1000 : ℝ)).indicator
      (measurableSet_Iio (a := (100 : ℝ)))
  have hd :=
    (MeasureTheory.integrable_const (μ := μ) (10 / 1000 : ℝ)).indicator
      (measurableSet_Iio (a := (400 : ℝ)))
  have hj :=
    (MeasureTheory.integrable_const (μ := μ) (7846 / 10000 : ℝ)).indicator
      (measurableSet_Iio (a := (40 : ℝ)))
  have hc := MeasureTheory.integrable_const (μ := μ) (12 / 1000 : ℝ)
  have hi' := (hi.sub hc).add hd
  have he :=
    MeasureTheory.integral_mono_ae (MeasureTheory.integrable_finsetSum S hf)
      (((hi'.add ha).add hb).add hj)
      (hp.mono fun _ ht ↦ (reciprocal_restrict S hz hr ht).trans (reciprocal_bands hRH ht))
  rw [MeasureTheory.integral_finsetSum S hf] at he
  rw [MeasureTheory.integral_add' ((hi'.add ha).add hb) hj,
    MeasureTheory.integral_add' (hi'.add ha) hb, MeasureTheory.integral_add' hi' ha,
    MeasureTheory.integral_add' (hi.sub hc) hd, MeasureTheory.integral_sub' hi hc] at he
  simp only [f, MeasureTheory.integral_indicator_const _ measurableSet_Ici,
    MeasureTheory.integral_indicator_const _ measurableSet_Iio, MeasureTheory.integral_const,
    MeasureTheory.probReal_univ, smul_eq_mul, one_mul] at he
  exact he

/-- For a cutoff with survival function bounded below by the quadratic
triangle estimate, the loss below each positive T is at most (aT)²/36. -/
private theorem cutoff_loss {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μ]
    {a : ℝ} (hk : ∀ t : ℝ, 0 ≤ t → 1 - (a * t) ^ 2 / 36 ≤ μ.real (Set.Ici t)) {T : ℝ} (ht : 0 ≤ T) :
    μ.real (Set.Iio T) ≤ (a * T) ^ 2 / 36 := by
  rw [← Set.compl_Ici, MeasureTheory.probReal_compl_eq_one_sub measurableSet_Ici]
  linarith only [hk T ht]

/-- At scales up to 0.0066 the four low-cutoff losses are absorbed by
the integrated saving, with 0.0007 left over for the triangular estimate.
The pointwise bounds below 256 allow positive additive errors. -/
theorem reciprocal_triangle_finite (hRH : RiemannHypothesis) (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] (hp : ∀ᵐ T ∂μ, 0 ≤ T)
    (hi : MeasureTheory.Integrable reciprocalMain μ) {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 0.0066)
    (hk : ∀ t : ℝ, 0 ≤ t → 1 - (a * t) ^ 2 / 36 ≤ μ.real (Set.Ici t)) (S : Finset ℂ)
    (hz : ∀ ρ ∈ S, riemannZeta ρ = 0) (hr : ∀ ρ ∈ S, 0 ≤ ρ.re) :
    ∑ ρ ∈ S, μ.real (Set.Ici |ρ.im|) * ((riemannZetaZeroMultiplicity ρ : ℝ) / |ρ.im|) ≤
      (∫ T, reciprocalMain T ∂μ) - 7 / 10000 := by
  apply (reciprocal_average_le hRH μ hp hi S hz hr).trans
  linarith only [cutoff_loss hk (by norm_num only : (0 : ℝ) ≤ 256),
    cutoff_loss hk (by norm_num only : (0 : ℝ) ≤ 100),
    cutoff_loss hk (by norm_num only : (0 : ℝ) ≤ 40),
    cutoff_loss hk (by norm_num only : (0 : ℝ) ≤ 400), pow_le_pow_left₀ ha hu 2]

/-- Under RH, weight the reciprocal height of each nontrivial zero by
the survival probability of a nonnegative cutoff. For the quadratic
small-scale loss, the resulting series converges and satisfies the
averaged log-square bound with a saving of 0.0007. -/
theorem reciprocal_triangle_sum (hRH : RiemannHypothesis) (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] (hp : ∀ᵐ T ∂μ, 0 ≤ T)
    (hi : MeasureTheory.Integrable reciprocalMain μ) {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 0.0066)
    (hk : ∀ t : ℝ, 0 ≤ t → 1 - (a * t) ^ 2 / 36 ≤ μ.real (Set.Ici t)) :
    let f := fun ρ : ℂ ↦
      if riemannZeta ρ = 0 ∧ 0 ≤ ρ.re then
        μ.real (Set.Ici |ρ.im|) * ((riemannZetaZeroMultiplicity ρ : ℝ) / |ρ.im|)
      else 0
    Summable f ∧ ∑' ρ, f ρ ≤ (∫ T, reciprocalMain T ∂μ) - 7 / 10000 := by
  intro f
  have hf : 0 ≤ f := by
    intro ρ
    change 0 ≤ f ρ
    unfold f
    split
    · exact
        mul_nonneg MeasureTheory.measureReal_nonneg (div_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
    · exact le_rfl
  have he (S : Finset ℂ) : ∑ ρ ∈ S, f ρ ≤ (∫ T, reciprocalMain T ∂μ) - 7 / 10000 := by
    simp only [f, ← Finset.sum_filter]
    apply reciprocal_triangle_finite hRH μ hp hi ha hu hk
    · exact fun _ h ↦ (Finset.mem_filter.mp h).2.1
    · exact fun _ h ↦ (Finset.mem_filter.mp h).2.2
  exact ⟨summable_of_sum_le hf he, Real.tsum_le_of_sum_le hf he⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
