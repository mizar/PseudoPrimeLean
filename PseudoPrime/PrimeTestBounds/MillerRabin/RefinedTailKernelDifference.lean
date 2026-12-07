/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeUpper
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeUpper
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineClipEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted differences of the translated convolution in the decay region -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rounding the decay step cannot increase a nonnegative integer sample. -/
private theorem refined_sample_decay_antitone {i j : ℕ} (hi : 66561 ≤ i) (hij : i ≤ j) :
    refinedSplineSample j ≤ refinedSplineSample i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    refine le_trans ?_ ih
    have hn := refined_mid_decay_sample_nonneg (hi.trans hj)
    by_cases hmax : j + 1 < 289280
    · rw [refined_spline_sample_decay (hi.trans hj) hmax]
      have h := (abs_le.mp (refined_round_error_le (40959 * refinedSplineSample j)
        (by decide : 0 < (40961 : ℕ)))).2
      push_cast at h
      have hq : (0 : ℚ) ≤ refinedSplineSample j := by exact_mod_cast hn
      have hlt : (refinedRoundQuotient (40959 * refinedSplineSample j) 40961 : ℚ) <
          (refinedSplineSample j : ℚ) + 1 := by linarith only [h, hq]
      exact Int.lt_add_one_iff.mp (by exact_mod_cast hlt)
    · rw [refinedSplineSample, ite_eq_left (Or.inr (le_of_not_gt hmax))]
      exact hn

/-- A tail point before the right endpoint lies in an interpolated decay cell. -/
private theorem refined_decay_cell_at {u : ℝ} (hu : 3.2501 ≤ u) (hv : u < 25) :
    let z := 10240 * (u + 13 / 4)
    let i := ⌊z⌋₊
    let t := z - i
    66561 ≤ i ∧ i < 289280 ∧ 0 ≤ t ∧ t ≤ 1 ∧
      refinedSplineLinear u =
        ((1 - t) * (refinedSplineSample i : ℝ) +
          t * (refinedSplineSample (i + 1) : ℝ)) / 10 ^ 15 := by
  let z : ℝ := 10240 * (u + 13 / 4)
  have hz₀ : 0 ≤ z := by dsimp only [z]; linarith only [hu]
  have hz₁ : z < 289280 := by dsimp only [z]; linarith only [hv]
  let i := ⌊z⌋₊
  let t := z - i
  have hi : i < 289280 := (Nat.floor_lt hz₀).mpr hz₁
  have hstart : 66561 ≤ i := (Nat.le_floor_iff hz₀).mpr (by dsimp only [z]; linarith only [hu])
  have ht₀ : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hz₀)
  have ht₁ : t ≤ 1 := (sub_le_iff_le_add.mpr
    (by simpa only [add_comm] using (Nat.lt_floor_add_one z).le))
  have hcoord : ((i : ℝ) + t) / 10240 - 13 / 4 = u := by
    dsimp only [t, z]
    ring
  refine ⟨hstart, hi, ht₀, ht₁, ?_⟩
  simpa only [hcoord] using refined_spline_linear_cell hi ht₀ ht₁

/-- The interpolated exponential samples are nonincreasing throughout the tail. -/
private theorem refined_decay_antitone {u v : ℝ} (hu : 3.2501 ≤ u) (huv : u ≤ v) :
    refinedSplineLinear v ≤ refinedSplineLinear u := by
  rcases le_or_gt 25 v with hv | hv
  · rw [refined_spline_linear_zero (Or.inr hv)]
    exact refined_mid_decay_nonneg hu
  let zu : ℝ := 10240 * (u + 13 / 4)
  let zv : ℝ := 10240 * (v + 13 / 4)
  let i := ⌊zu⌋₊
  let j := ⌊zv⌋₊
  let t := zu - (i : ℝ)
  let s := zv - (j : ℝ)
  obtain ⟨hi, _, ht₀, ht₁, hEqU⟩ := refined_decay_cell_at hu (huv.trans_lt hv)
  obtain ⟨hj, _, hs₀, hs₁, hEqV⟩ := refined_decay_cell_at (hu.trans huv) hv
  have hz : zu ≤ zv := by dsimp only [zu, zv]; linarith only [huv]
  have hij : i ≤ j := Nat.floor_mono hz
  have hi' : (refinedSplineSample (i + 1) : ℝ) ≤ refinedSplineSample i := by
    exact_mod_cast refined_sample_decay_antitone (show 66561 ≤ i from hi) (Nat.le_succ i)
  have hj' : (refinedSplineSample (j + 1) : ℝ) ≤ refinedSplineSample j := by
    exact_mod_cast refined_sample_decay_antitone (show 66561 ≤ j from hj) (Nat.le_succ j)
  rw [hEqU, hEqV]
  apply div_le_div_of_nonneg_right _ (by norm_num only)
  change (1 - s) * (refinedSplineSample j : ℝ) + s * (refinedSplineSample (j + 1) : ℝ) ≤
    (1 - t) * (refinedSplineSample i : ℝ) + t * (refinedSplineSample (i + 1) : ℝ)
  rcases lt_or_eq_of_le hij with hl | he
  · have hmid : (refinedSplineSample j : ℝ) ≤ refinedSplineSample (i + 1) := by
      exact_mod_cast refined_sample_decay_antitone (hi.trans (Nat.le_succ i)) hl
    have hs : 0 ≤ s := hs₀
    have ht : t ≤ 1 := ht₁
    nlinarith only [hmid, mul_nonneg hs (sub_nonneg.mpr hj'),
      mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hi')]
  · have hts : t ≤ s := by dsimp only [t, s]; rw [he]; exact sub_le_sub_right hz _
    rw [← he]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hts) (sub_nonneg.mpr hi')]

/-- The weighted integral of a backward tail difference is bounded by the
mass crossing the lower endpoint and the change in the exponential weight. -/
private theorem refined_decay_difference_mass {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 3) :
    (∫ z in (3.2501 : ℝ)..25,
      Real.exp (z / 2) * (refinedSplineLinear z - refinedSplineLinear (z + y))) ≤
      1.6 * (y + 22 * (1 - Real.exp (-y / 2))) := by
  let a : ℝ := 3.2501
  let g (z : ℝ) := Real.exp (z / 2) * refinedSplineLinear z
  have hG : Continuous g := (Real.continuous_exp.comp (continuous_id.div_const _)).mul
    continuous_refined_spline_linear
  have hle : a + y ≤ 25 := by dsimp only [a]; linarith only [hy']
  have hg₁ (z : ℝ) (hz : a ≤ z) : g z ≤ 1.6 := by
    simpa only [g, abs_of_nonneg (refined_mid_decay_nonneg hz), mul_comm] using
      refined_mid_decay_weighted_le hz
  have ha₁ : (∫ z in a..a + y, g z) ≤ 1.6 * y := by
    have ha : a ≤ a + y := le_add_of_nonneg_right hy
    refine (intervalIntegral.integral_mono_on ha (hG.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun z hz ↦ hg₁ z hz.1)).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_comm]
  have ha₂ : (∫ z in a..25, g z) ≤ 1.6 * 22 := by
    refine (intervalIntegral.integral_mono_on (by norm_num only [a]) (hG.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun z hz ↦ hg₁ z hz.1)).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    norm_num only [a]
  have hzero : (∫ z in (25 : ℝ)..25 + y, g z) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le (le_add_of_nonneg_right hy)] at hz
    simp only [g, refined_spline_linear_zero (Or.inr hz.1), mul_zero]
  have hShift :
      (∫ z in a..25, Real.exp (z / 2) * refinedSplineLinear (z + y)) =
      Real.exp (-y / 2) * ∫ z in a + y..25, g z := by
    have h (z : ℝ) : Real.exp (z / 2) * refinedSplineLinear (z + y) =
        Real.exp (-y / 2) * g (z + y) := by
      dsimp only [g]
      rw [← mul_assoc, ← Real.exp_add, show -y / 2 + (z + y) / 2 = z / 2 by ring]
    simp only [h, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_add_right]
    congr 1
    rw [← intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable (a + y) 25)
      (hG.intervalIntegrable 25 (25 + y)), hzero, add_zero]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hG.intervalIntegrable a (a + y)) (hG.intervalIntegrable (a + y) 25)
  have hpos : 0 ≤ 1 - Real.exp (-y / 2) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [hy]))
  have hmass : (∫ z in a..25, g z) -
      Real.exp (-y / 2) * (∫ z in a + y..25, g z) ≤ 1.6 * (y + 22 * (1 - Real.exp (-y / 2))) := by
    have hr : (∫ z in a + y..25, g z) =
        (∫ z in a..25, g z) - (∫ z in a..a + y, g z) := by linarith only [hsplit]
    rw [hr]
    have h₁ := mul_le_mul_of_nonneg_left ha₁ (Real.exp_nonneg (-y / 2))
    have h₂ := mul_le_mul_of_nonneg_left ha₂ hpos
    have h₃ := mul_le_mul_of_nonneg_left (show Real.exp (-y / 2) ≤ 1 by linarith only [hpos])
      (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 1.6) hy)
    nlinarith only [h₁, h₂, h₃]
  have hC : Continuous (fun z : ℝ ↦ Real.exp (z / 2) * refinedSplineLinear (z + y)) :=
    (Real.continuous_exp.comp (continuous_id.div_const _)).mul
      (continuous_refined_spline_linear.comp (continuous_id.add_const _))
  change (∫ z in a..25, _) ≤ _
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub (hG.intervalIntegrable _ _) (hC.intervalIntegrable _ _), hShift]
  simpa only [mul_sub] using hmass

/-- The translated kernel at two nearby tail cutoffs is nonincreasing.
The weighted difference is bounded by the one-dimensional tail difference. -/
theorem refined_tail_kernel_difference {x y : ℝ} (hx : 28.251 ≤ x)
    (hy : 0 ≤ y) (hy' : y ≤ 3) :
    |refinedSplineTranslatedKernel (155 / 10 ^ 8) x -
      refinedSplineTranslatedKernel (155 / 10 ^ 8) (x + y)| ≤
      (2.57 * (y + 22 * (1 - Real.exp (-y / 2)))) * Real.exp (-x / 2) := by
  let a : ℝ := 3.2501
  let e : ℝ := 155 / 10 ^ 8
  let f := refinedSplineLinear
  let q (z : ℝ) := f (x - e - z) * (f z - f (z + y))
  have hC := continuous_refined_spline_linear
  have hi (w : ℝ) : MeasureTheory.Integrable (fun z ↦ f z * f (w - z)) :=
    (hC.mul (hC.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      refined_spline_compact.mul_right
  have hshift : (∫ z : ℝ, f z * f (x + y - e - z)) =
      ∫ z : ℝ, f (x - e - z) * f (z + y) := by
    have h := (MeasureTheory.volume.measurePreserving_sub_left (x - e)).integral_comp
      (Homeomorph.subLeft (x - e)).measurableEmbedding (fun z ↦ f z * f (x + y - e - z))
    rw [← h]
    apply MeasureTheory.integral_congr_ae
    exact Filter.Eventually.of_forall fun z ↦ by
      change f (x - e - z) * f (x + y - e - (x - e - z)) = _
      rw [show x + y - e - (x - e - z) = z + y by ring]
  have hI : MeasureTheory.Integrable (fun z ↦ f (x - e - z) * f (z + y)) :=
    ((hC.comp (continuous_const.sub continuous_id)).mul
      (hC.comp (continuous_id.add_const _))).integrable_of_hasCompactSupport
      (refined_spline_compact.comp_homeomorph (Homeomorph.subLeft (x - e))).mul_right
  have hE : refinedSplineTranslatedKernel e x - refinedSplineTranslatedKernel e (x + y) =
      ∫ z : ℝ, q z := by
    rw [refinedSplineTranslatedKernel, refinedSplineTranslatedKernel, hshift]
    rw [show (∫ z : ℝ, f z * f (x - e - z)) = ∫ z : ℝ, f (x - e - z) * f z by
      simp only [mul_comm]]
    simp only [q, mul_sub]
    rw [MeasureTheory.integral_sub ((hi (x - e)).congr
      (Filter.Eventually.of_forall (fun z ↦ mul_comm (f z) (f (x - e - z))))) hI]
  have hzero (z : ℝ) (hz : z ∉ Set.Icc a 25) : q z = 0 := by
    rcases not_and_or.mp hz with h | h
    · have h' : 25 ≤ x - e - z := by
        have := lt_of_not_ge h
        dsimp only [a, e] at *
        linarith only [hx, this]
      simp only [q, f, refined_spline_linear_zero (Or.inr h'), zero_mul]
    · have h' : 25 ≤ z := (lt_of_not_ge h).le
      have h'' : 25 ≤ z + y := by linarith only [h', hy]
      simp only [q, f, refined_spline_linear_zero (Or.inr h'),
        refined_spline_linear_zero (Or.inr h''), sub_zero, mul_zero]
  have hv (z : ℝ) (hz : z ≤ 25) : 3.2501 ≤ x - e - z := by
    dsimp only [e]
    linarith only [hz, hx]
  have hqnonneg (z : ℝ) (hz : z ∈ Set.Icc a 25) : 0 ≤ q z :=
    mul_nonneg (refined_mid_decay_nonneg (hv z hz.2))
      (sub_nonneg.mpr (refined_decay_antitone hz.1 (le_add_of_nonneg_right hy)))
  rw [hE, ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    abs_of_nonneg (MeasureTheory.setIntegral_nonneg measurableSet_Icc hqnonneg),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
      (by norm_num only [a] : a ≤ 25)]
  let D := 1.6 * Real.exp (-(x - e) / 2)
  let g (z : ℝ) := Real.exp (z / 2) * (f z - f (z + y))
  have hBound (z : ℝ) (hz : z ∈ Set.Icc a 25) : q z ≤ D * g z := by
    have hfv := refined_mid_decay_weighted_le (hv z hz.2)
    rw [abs_of_nonneg (refined_mid_decay_nonneg (hv z hz.2))] at hfv
    have h : f (x - e - z) ≤ 1.6 * Real.exp (-(x - e - z) / 2) := by
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
      exact (le_div_iff₀ (Real.exp_pos _)).mpr hfv
    rw [show -(x - e - z) / 2 = -(x - e) / 2 + z / 2 by ring, Real.exp_add, ← mul_assoc] at h
    change f (x - e - z) * (f z - f (z + y)) ≤ D * (Real.exp (z / 2) * (f z - f (z + y)))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h
      (sub_nonneg.mpr (refined_decay_antitone hz.1 (le_add_of_nonneg_right hy)))
  have hqc : Continuous q := (hC.comp (continuous_const.sub continuous_id)).mul
    (hC.sub (hC.comp (continuous_id.add_const _)))
  have hgc : Continuous g := (Real.continuous_exp.comp (continuous_id.div_const _)).mul
    (hC.sub (hC.comp (continuous_id.add_const _)))
  have hG := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (by norm_num only [a] : a ≤ 25)
    (hqc.intervalIntegrable a 25) ((hgc.const_mul D).intervalIntegrable a 25) hBound
  rw [intervalIntegral.integral_const_mul] at hG
  have hd := mul_le_mul_of_nonneg_left (refined_decay_difference_mass hy hy')
    (mul_nonneg (by norm_num only) (Real.exp_nonneg _) : 0 ≤ D)
  have he : Real.exp (e / 2) ≤ 1.001 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num only [e])
      (by norm_num only [e])).trans (by norm_num only [e])
  have hdecay : Real.exp (-y / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hy])
  have hw : 0 ≤ y + 22 * (1 - Real.exp (-y / 2)) :=
    add_nonneg hy (mul_nonneg (by norm_num only) (sub_nonneg.mpr hdecay))
  change (∫ z in a..25, q z) ≤ _
  refine hG.trans (hd.trans ?_)
  rw [show -(x - e) / 2 = -x / 2 + e / 2 by ring, Real.exp_add]
  nlinarith only [mul_nonneg (mul_nonneg (Real.exp_nonneg (-x / 2)) hw)
    (sub_nonneg.mpr he), mul_nonneg (Real.exp_nonneg (-x / 2)) hw]

end PseudoPrime.PrimeTestBounds.MillerRabin
