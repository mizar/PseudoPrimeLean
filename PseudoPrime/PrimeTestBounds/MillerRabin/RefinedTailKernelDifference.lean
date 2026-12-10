/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeUpper
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeUpper
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineClipEnvelope
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleOverlapMass
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedRemainderBound
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedWeightedSplineHeights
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
      have h :=
        (abs_le.mp
            (refined_round_error_le (40959 * refinedSplineSample j)
              (by decide : 0 < (40961 : ℕ)))).2
      push_cast at h
      have hq : (0 : ℚ) ≤ refinedSplineSample j := by exact_mod_cast hn
      have hlt :
        (refinedRoundQuotient (40959 * refinedSplineSample j) 40961 : ℚ) <
          (refinedSplineSample j : ℚ) + 1 := by
        linarith only [h, hq]
      exact Int.lt_add_one_iff.mp (by exact_mod_cast hlt)
    · rw [refinedSplineSample, ite_eq_left (Or.inr (le_of_not_gt hmax))]
      exact hn

/-- A tail point before the right endpoint lies in an interpolated decay cell. -/
private theorem refined_decay_cell_at {u : ℝ} (hu : 3.2501 ≤ u) (hv : u < 25) :
    let z := 10240 * (u + 13 / 4)
    let i := ⌊z⌋₊
    let t := z - i
    66561 ≤ i ∧
      i < 289280 ∧
      0 ≤ t ∧
      t ≤ 1 ∧
      refinedSplineLinear u =
        ((1 - t) * (refinedSplineSample i : ℝ) + t * (refinedSplineSample (i + 1) : ℝ)) /
          10 ^ 15 := by
  let z : ℝ := 10240 * (u + 13 / 4)
  have hz₀ : 0 ≤ z := by
    dsimp only [z]; linarith only [hu]
  have hz₁ : z < 289280 := by
    dsimp only [z]; linarith only [hv]
  let i := ⌊z⌋₊
  let t := z - i
  have hi : i < 289280 := (Nat.floor_lt hz₀).mpr hz₁
  have hstart : 66561 ≤ i :=
    (Nat.le_floor_iff hz₀).mpr
      (by
        dsimp only [z]; linarith only [hu])
  have ht₀ : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hz₀)
  have ht₁ : t ≤ 1 :=
    (sub_le_iff_le_add.mpr (by simpa only [add_comm] using (Nat.lt_floor_add_one z).le))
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
  have hz : zu ≤ zv := by
    dsimp only [zu, zv]; linarith only [huv]
  have hij : i ≤ j := Nat.floor_mono hz
  have hi' : (refinedSplineSample (i + 1) : ℝ) ≤ refinedSplineSample i := by
    exact_mod_cast refined_sample_decay_antitone (show 66561 ≤ i from hi) (Nat.le_succ i)
  have hj' : (refinedSplineSample (j + 1) : ℝ) ≤ refinedSplineSample j := by
    exact_mod_cast refined_sample_decay_antitone (show 66561 ≤ j from hj) (Nat.le_succ j)
  rw [hEqU, hEqV]
  apply div_le_div_of_nonneg_right _ (by norm_num only)
  change
    (1 - s) * (refinedSplineSample j : ℝ) + s * (refinedSplineSample (j + 1) : ℝ) ≤
      (1 - t) * (refinedSplineSample i : ℝ) + t * (refinedSplineSample (i + 1) : ℝ)
  rcases lt_or_eq_of_le hij with hl | he
  · have hmid : (refinedSplineSample j : ℝ) ≤ refinedSplineSample (i + 1) := by
      exact_mod_cast refined_sample_decay_antitone (hi.trans (Nat.le_succ i)) hl
    have hs : 0 ≤ s := hs₀
    have ht : t ≤ 1 := ht₁
    nlinarith only [hmid, mul_nonneg hs (sub_nonneg.mpr hj'),
      mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hi')]
  · have hts : t ≤ s := by
      dsimp only [t, s]; rw [he]; exact sub_le_sub_right hz _
    rw [← he]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hts) (sub_nonneg.mpr hi')]

/-- The weighted integral of a backward tail difference is bounded by the
mass crossing the lower endpoint and the change in the exponential weight. -/
private theorem refined_decay_difference_mass {A B L y : ℝ} (hA : 3.2501 ≤ A) (hAB : A ≤ B)
    (hL : 0 ≤ L) (hspan : min B 25 - A ≤ L) (hy : 0 ≤ y) :
    (∫ z in A..B, Real.exp (z / 2) * (refinedSplineLinear z - refinedSplineLinear (z + y))) ≤
      1.6 * (y + L * (1 - Real.exp (-y / 2))) := by
  let g (z : ℝ) := Real.exp (z / 2) * refinedSplineLinear z
  have hG : Continuous g :=
    (Real.continuous_exp.comp (continuous_id.div_const _)).mul continuous_refined_spline_linear
  have hg (z : ℝ) (hz : A ≤ z) : 0 ≤ g z ∧ g z ≤ 1.6 := by
    have hn := refined_mid_decay_nonneg (hA.trans hz)
    exact
      ⟨mul_nonneg (Real.exp_nonneg _) hn, by
        simpa only [g, abs_of_nonneg hn, mul_comm] using
          refined_mid_decay_weighted_le (hA.trans hz)⟩
  have him {a b : ℝ} (ha : A ≤ a) (hab : a ≤ b) : (∫ z in a..b, g z) ≤ 1.6 * (b - a) := by
    refine
      (intervalIntegral.integral_mono_on hab (hG.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _)
            (fun z hz ↦ (hg z (ha.trans hz.1)).2)).trans_eq
        ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hzero {a b : ℝ} (ha : 25 ≤ a) (hab : a ≤ b) : (∫ z in a..b, g z) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le hab] at hz
    simp only [g, refined_spline_linear_zero (Or.inr (ha.trans hz.1)), mul_zero]
  have ha₁ : (∫ z in A..A + y, g z) ≤ 1.6 * y := by
    simpa only [add_sub_cancel_left] using him (a := A) le_rfl (le_add_of_nonneg_right hy)
  have ha₂ : (∫ z in A..B, g z) ≤ 1.6 * L := by
    rcases le_or_gt 25 A with h | h
    · rw [hzero h hAB]
      exact mul_nonneg (by norm_num only) hL
    rcases le_or_gt B 25 with hb | hb
    · exact
        (him le_rfl hAB).trans
          (mul_le_mul_of_nonneg_left (by simpa only [min_eq_left hb] using hspan)
            (by norm_num only))
    rw [←
      intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable A 25)
        (hG.intervalIntegrable 25 B),
      hzero le_rfl hb.le, add_zero]
    exact
      (him le_rfl h.le).trans
        (mul_le_mul_of_nonneg_left (by simpa only [min_eq_right hb.le] using hspan)
          (by norm_num only))
  have hShift :
    (∫ z in A..B, Real.exp (z / 2) * refinedSplineLinear (z + y)) =
      Real.exp (-y / 2) * ∫ z in A + y..B + y, g z := by
    have h (z : ℝ) :
      Real.exp (z / 2) * refinedSplineLinear (z + y) = Real.exp (-y / 2) * g (z + y) := by
      dsimp only [g]
      rw [← mul_assoc, ← Real.exp_add, show -y / 2 + (z + y) / 2 = z / 2 by ring]
    simp only [h, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right]
  have h₁ :=
    intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hG.intervalIntegrable A (A + y)) (hG.intervalIntegrable (A + y) (B + y))
  have h₂ :=
    intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hG.intervalIntegrable A B) (hG.intervalIntegrable B (B + y))
  have hb : 0 ≤ (∫ z in B..B + y, g z) :=
    intervalIntegral.integral_nonneg (le_add_of_nonneg_right hy)
      (fun z hz ↦ (hg z (hAB.trans hz.1)).1)
  have hr : (∫ z in A..B, g z) - (∫ z in A..A + y, g z) ≤ (∫ z in A + y..B + y, g z) := by
    linarith only [h₁, h₂, hb]
  have hpos : 0 ≤ 1 - Real.exp (-y / 2) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [hy]))
  have hC : Continuous (fun z : ℝ ↦ Real.exp (z / 2) * refinedSplineLinear (z + y)) :=
    (Real.continuous_exp.comp (continuous_id.div_const _)).mul
      (continuous_refined_spline_linear.comp (continuous_id.add_const _))
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub (hG.intervalIntegrable _ _) (hC.intervalIntegrable _ _), hShift]
  have h₃ := mul_le_mul_of_nonneg_left hr (Real.exp_nonneg (-y / 2))
  have h₄ := mul_le_mul_of_nonneg_left ha₁ (Real.exp_nonneg (-y / 2))
  have h₅ := mul_le_mul_of_nonneg_left ha₂ hpos
  have h₆ :=
    mul_le_mul_of_nonneg_left (show Real.exp (-y / 2) ≤ 1 by linarith only [hpos])
      (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 1.6) hy)
  linarith only [h₃, h₄, h₅, h₆]

/-- The translated kernel at two nearby tail cutoffs is nonincreasing.
The weighted difference is bounded by the one-dimensional tail difference. -/
theorem refined_tail_kernel_difference {x y : ℝ} (hx : 28.251 ≤ x) (hy : 0 ≤ y) (_hy' : y ≤ 3) :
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
  have hshift : (∫ z : ℝ, f z * f (x + y - e - z)) = ∫ z : ℝ, f (x - e - z) * f (z + y) := by
    have h :=
      (MeasureTheory.volume.measurePreserving_sub_left (x - e)).integral_comp
        (Homeomorph.subLeft (x - e)).measurableEmbedding (fun z ↦ f z * f (x + y - e - z))
    rw [← h]
    apply MeasureTheory.integral_congr_ae
    exact
      Filter.Eventually.of_forall fun z ↦ by
        change f (x - e - z) * f (x + y - e - (x - e - z)) = _
        rw [show x + y - e - (x - e - z) = z + y by ring]
  have hI : MeasureTheory.Integrable (fun z ↦ f (x - e - z) * f (z + y)) :=
    ((hC.comp (continuous_const.sub continuous_id)).mul
          (hC.comp (continuous_id.add_const _))).integrable_of_hasCompactSupport
      (refined_spline_compact.comp_homeomorph (Homeomorph.subLeft (x - e))).mul_right
  have hE :
    refinedSplineTranslatedKernel e x - refinedSplineTranslatedKernel e (x + y) = ∫ z : ℝ, q z := by
    rw [refinedSplineTranslatedKernel, refinedSplineTranslatedKernel, hshift]
    rw [show (∫ z : ℝ, f z * f (x - e - z)) = ∫ z : ℝ, f (x - e - z) * f z by simp only [mul_comm]]
    simp only [q, mul_sub]
    rw [MeasureTheory.integral_sub
        ((hi (x - e)).congr (Filter.Eventually.of_forall (fun z ↦ mul_comm (f z) (f (x - e - z)))))
        hI]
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
    MeasureTheory.integral_Icc_eq_integral_Ioc, ←
    intervalIntegral.integral_of_le (by norm_num only [a] : a ≤ 25)]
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
    exact
      mul_le_mul_of_nonneg_right h
        (sub_nonneg.mpr (refined_decay_antitone hz.1 (le_add_of_nonneg_right hy)))
  have hqc : Continuous q :=
    (hC.comp (continuous_const.sub continuous_id)).mul
      (hC.sub (hC.comp (continuous_id.add_const _)))
  have hgc : Continuous g :=
    (Real.continuous_exp.comp (continuous_id.div_const _)).mul
      (hC.sub (hC.comp (continuous_id.add_const _)))
  have hG :=
    intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num only [a] : a ≤ 25)
      (hqc.intervalIntegrable a 25) ((hgc.const_mul D).intervalIntegrable a 25) hBound
  rw [intervalIntegral.integral_const_mul] at hG
  have hd :=
    mul_le_mul_of_nonneg_left
      (refined_decay_difference_mass (A := a) (B := 25) (L := 22) le_rfl (by norm_num only [a])
        (by norm_num only) (by norm_num only [a, min_self]) hy)
      (mul_nonneg (by norm_num only) (Real.exp_nonneg _) : 0 ≤ D)
  have he : Real.exp (e / 2) ≤ 1.001 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num only [e]) (by norm_num only [e])).trans
      (by norm_num only [e])
  have hdecay : Real.exp (-y / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hy])
  have hw : 0 ≤ y + 22 * (1 - Real.exp (-y / 2)) :=
    add_nonneg hy (mul_nonneg (by norm_num only) (sub_nonneg.mpr hdecay))
  change (∫ z in a..25, q z) ≤ _
  refine hG.trans (hd.trans ?_)
  rw [show -(x - e) / 2 = -x / 2 + e / 2 by ring, Real.exp_add]
  nlinarith only [mul_nonneg (mul_nonneg (Real.exp_nonneg (-x / 2)) hw) (sub_nonneg.mpr he),
    mul_nonneg (Real.exp_nonneg (-x / 2)) hw]

/-- Symmetry expresses the convolution as twice its integral up to the midpoint. -/
private theorem refined_kernel_half (x : ℝ) (hx : (0 : ℝ) ≤ x - 155 / 10 ^ 8) :
    refinedSplineTranslatedKernel (155 / 10 ^ 8) x =
      2 *
        ∫ v in (-(13 / 4) : ℝ)..(x - 155 / 10 ^ 8) / 2,
          refinedSplineLinear v * refinedSplineLinear (x - 155 / 10 ^ 8 - v) := by
  let c : ℝ := x - 155 / 10 ^ 8
  let l : ℝ := -(13 / 4)
  let m := c / 2
  let g (v : ℝ) := refinedSplineLinear v * refinedSplineLinear (c - v)
  have h₁ : l ≤ m := by
    dsimp only [l, m, c]; linarith only [hx]
  have h₂ : m ≤ c - l := by
    dsimp only [l, m, c]; linarith only [hx]
  have hg : Continuous g :=
    continuous_refined_spline_linear.mul
      (continuous_refined_spline_linear.comp (continuous_const.sub continuous_id))
  have hz (v : ℝ) (hv : v ∉ Set.Icc l (c - l)) : g v = 0 := by
    rcases not_and_or.mp hv with hl | hr
    · have h : v ≤ -(13 / 4 : ℝ) := (lt_of_not_ge hl).le
      rw [← neg_div] at h
      simp only [g, refined_spline_linear_zero (Or.inl h), zero_mul]
    · have h : c - v ≤ l := by linarith only [lt_of_not_ge hr]
      dsimp only [l] at h
      rw [← neg_div] at h
      simp only [g, refined_spline_linear_zero (Or.inl h), mul_zero]
  have hRef : (∫ v in m..c - l, g v) = ∫ v in l..m, g v := by
    have h := intervalIntegral.integral_comp_sub_left (a := l) (b := m) (f := g) c
    have hp (v : ℝ) : g (c - v) = g v := by
      dsimp only [g]
      rw [show c - (c - v) = v by ring, mul_comm]
    rw [show c - m = m by
        dsimp only [m]; ring] at h
    simpa only [hp] using h.symm
  change (∫ v : ℝ, g v) = 2 * ∫ v in l..m, g v
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (h₁.trans h₂), ←
    intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable l m)
      (hg.intervalIntegrable m (c - l)),
    hRef, two_mul]

/-- A band of the half-convolution shares the weighted difference bound
on the reflected portion of the decay tail. -/
private theorem refined_kernel_half_band {c a b y L W : ℝ} (hab : a ≤ b) (hdecay : 3.2501 ≤ c - b)
    (hy : 0 ≤ y) (hL : 0 ≤ L) (hspan : min (c - a) 25 - (c - b) ≤ L) (hW : 0 ≤ W)
    (hw : ∀ v ∈ Set.Icc a b, |refinedSplineLinear v| * Real.exp (v / 2) ≤ W) :
    |∫ v in a..b,
          refinedSplineLinear v * (refinedSplineLinear (c - v) - refinedSplineLinear (c + y - v))| ≤
      (W * 1.6 * (y + L * (1 - Real.exp (-y / 2)))) * Real.exp (-c / 2) := by
  let f := refinedSplineLinear
  let d (v : ℝ) := f v * (f (c - v) - f (c + y - v))
  let g (z : ℝ) := Real.exp (z / 2) * (f z - f (z + y))
  let w := W * Real.exp (-c / 2)
  have hC := continuous_refined_spline_linear
  have hd : Continuous d :=
    hC.mul
      ((hC.comp (continuous_const.sub continuous_id)).sub
        (hC.comp (continuous_const.sub continuous_id)))
  have hg : Continuous g :=
    (Real.continuous_exp.comp (continuous_id.div_const _)).mul
      (hC.sub (hC.comp (continuous_id.add_const _)))
  have hU (v : ℝ) (hv : v ∈ Set.Icc a b) : |d v| ≤ w * g (c - v) := by
    have hu := hdecay.trans (sub_le_sub_left hv.2 c)
    have harg : c + y - v = c - v + y := by ring
    have hn := sub_nonneg.mpr (refined_decay_antitone hu (le_add_of_nonneg_right hy))
    have hbnd : |f v| ≤ W * Real.exp (-v / 2) := by
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
      exact (le_div_iff₀ (Real.exp_pos _)).mpr (hw v hv)
    dsimp only [d, g]
    rw [harg, abs_mul, abs_of_nonneg hn]
    refine (mul_le_mul_of_nonneg_right hbnd hn).trans_eq ?_
    dsimp only [w]
    have he : Real.exp (-v / 2) = Real.exp (-c / 2) * Real.exp ((c - v) / 2) := by
      rw [← Real.exp_add, show -c / 2 + (c - v) / 2 = -v / 2 by ring]
    rw [he]
    ring
  have hgc : Continuous (fun v : ℝ ↦ w * g (c - v)) :=
    (hg.comp (continuous_const.sub continuous_id)).const_mul _
  change |∫ v in a..b, d v| ≤ _
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  refine
    (intervalIntegral.integral_mono_on hab (hd.abs.intervalIntegrable a b)
          (hgc.intervalIntegrable a b) hU).trans
      ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left g]
  refine
    (mul_le_mul_of_nonneg_left
          (refined_decay_difference_mass hdecay (sub_le_sub_left hab c) hL hspan hy)
          (mul_nonneg hW (Real.exp_nonneg _) : 0 ≤ w)).trans_eq
      ?_
  ring

/-- At the moving midpoint both arguments lie in the decay tail, so
the boundary strip is bounded by its length times the product of two heights. -/
private theorem refined_kernel_midpoint_strip {c y : ℝ} (hc : 21 ≤ c) (hy : 0 ≤ y) :
    |∫ v in c / 2..(c + y) / 2, refinedSplineLinear v * refinedSplineLinear (c + y - v)| ≤
      (2.56 * (y / 2)) * Real.exp (-c / 2) := by
  let f := refinedSplineLinear
  let g (v : ℝ) := f v * f (c + y - v)
  let w := 2.56 * Real.exp (-c / 2)
  have hc' : c / 2 ≤ (c + y) / 2 := by linarith only [hy]
  have h := continuous_refined_spline_linear
  have hg : Continuous g := h.mul (h.comp (continuous_const.sub continuous_id))
  have hU (v : ℝ) (hv : v ∈ Set.Icc (c / 2) ((c + y) / 2)) : |g v| ≤ w := by
    have h₁ : 3.2501 ≤ v := by linarith only [hv.1, hc]
    have h₂ : 3.2501 ≤ c + y - v := by linarith only [hv.2, hc, hy]
    have hb (z : ℝ) (hz : 3.2501 ≤ z) : |f z| ≤ 1.6 * Real.exp (-z / 2) := by
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
      exact (le_div_iff₀ (Real.exp_pos _)).mpr (refined_mid_decay_weighted_le hz)
    rw [show g v = f v * f (c + y - v) from rfl, abs_mul]
    calc
      _ ≤ (1.6 * Real.exp (-v / 2)) * (1.6 * Real.exp (-(c + y - v) / 2)) :=
        mul_le_mul (hb _ h₁) (hb _ h₂) (abs_nonneg _)
          (mul_nonneg (by norm_num only) (Real.exp_nonneg _))
      _ = 2.56 * Real.exp (-(c + y) / 2) := by
        rw [show
            (1.6 * Real.exp (-v / 2)) * (1.6 * Real.exp (-(c + y - v) / 2)) =
              2.56 * (Real.exp (-v / 2) * Real.exp (-(c + y - v) / 2))
            by ring,
          ← Real.exp_add, show -v / 2 + -(c + y - v) / 2 = -(c + y) / 2 by ring]
      _ ≤ w :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hy])) (by norm_num only)
  change |∫ v in c / 2..(c + y) / 2, g v| ≤ _
  calc
    _ ≤ ∫ v in c / 2..(c + y) / 2, |g v| := intervalIntegral.abs_integral_le_integral_abs hc'
    _ ≤ ∫ _ in c / 2..(c + y) / 2, w :=
      intervalIntegral.integral_mono_on hc' (hg.abs.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) hU
    _ = _ := by
      rw [intervalIntegral.integral_const, smul_eq_mul, show (c + y) / 2 - c / 2 = y / 2 by ring]
      dsimp only [w]
      ring

/-- Bound the short difference by the lengths of the two reflected bands. -/
private theorem refined_kernel_difference_of_spans {x y A B C : ℝ} (hx : 22 ≤ x) (hy : 0 ≤ y)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hspanA : 25 - (x - 155 / 10 ^ 8 - 3.2501) ≤ A)
    (hspanB : 25 - (x - 155 / 10 ^ 8) / 2 ≤ B) (hC : 1.001 * (7.04 * A + 5.12 * B) ≤ C)
    (hweighted : ∀ v : ℝ, |refinedSplineLinear v| * Real.exp (v / 2) ≤ 2.2) :
    |refinedSplineTranslatedKernel (155 / 10 ^ 8) x -
          refinedSplineTranslatedKernel (155 / 10 ^ 8) (x + y)| ≤
      (15 * y + C * (1 - Real.exp (-y / 2))) * Real.exp (-x / 2) := by
  let e : ℝ := 155 / 10 ^ 8
  let c := x - e
  let a : ℝ := 3.2501
  let l : ℝ := -(13 / 4)
  let m := c / 2
  let f := refinedSplineLinear
  let d (v : ℝ) := f v * (f (c - v) - f (c + y - v))
  let g (v : ℝ) := f v * f (c + y - v)
  have hc : 21 ≤ c := by
    dsimp only [c, e]; linarith only [hx]
  have hm : a ≤ m := by
    dsimp only [a, m]; linarith only [hc]
  have hl : l ≤ a := by norm_num only [l, a]
  have hda : 3.2501 ≤ c - a := by
    dsimp only [a]; linarith only [hc]
  have hdm : 3.2501 ≤ c - m := by
    dsimp only [m]; linarith only [hc]
  have hs₁ : min (c - l) 25 - (c - a) ≤ A := (sub_le_sub_right (min_le_right _ _) _).trans hspanA
  have hs₂ : min (c - a) 25 - (c - m) ≤ B := by
    refine (sub_le_sub_right (min_le_right _ _) _).trans ?_
    dsimp only [m, c, e]
    linarith only [hspanB]
  have hLow :=
    refined_kernel_half_band hl hda hy hA hs₁ (by norm_num only : (0 : ℝ) ≤ 2.2)
      (fun v _ ↦ hweighted v)
  have hHigh :=
    refined_kernel_half_band hm hdm hy hB hs₂ (by norm_num only : (0 : ℝ) ≤ 1.6)
      (fun _ hv ↦ refined_mid_decay_weighted_le hv.1)
  have hd : Continuous d :=
    continuous_refined_spline_linear.mul
      ((continuous_refined_spline_linear.comp (continuous_const.sub continuous_id)).sub
        (continuous_refined_spline_linear.comp (continuous_const.sub continuous_id)))
  have hg : Continuous g :=
    continuous_refined_spline_linear.mul
      (continuous_refined_spline_linear.comp (continuous_const.sub continuous_id))
  have hf : Continuous (fun v ↦ f v * f (c - v)) :=
    continuous_refined_spline_linear.mul
      (continuous_refined_spline_linear.comp (continuous_const.sub continuous_id))
  have hHalf :
    refinedSplineTranslatedKernel e x - refinedSplineTranslatedKernel e (x + y) =
      2 * ((∫ v in l..a, d v) + (∫ v in a..m, d v) - ∫ v in m..(c + y) / 2, g v) := by
    rw [refined_kernel_half x (by linarith only [hc] : 0 ≤ c),
      refined_kernel_half (x + y)
        (by
          dsimp only [c, e] at hc; linarith only [hc, hy])]
    rw [show x + y - e = c + y by
        dsimp only [c, e]; ring]
    change 2 * (∫ v in l..m, f v * f (c - v)) - 2 * (∫ v in l..(c + y) / 2, g v) = _
    rw [←
      intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable l m)
        (hg.intervalIntegrable m ((c + y) / 2)),
      intervalIntegral.integral_add_adjacent_intervals (hd.intervalIntegrable l a)
        (hd.intervalIntegrable a m)]
    have hD (v : ℝ) : d v = f v * f (c - v) - g v := mul_sub _ _ _
    rw [show (∫ v in l..m, d v) = ∫ v in l..m, (f v * f (c - v) - g v) by simp only [hD],
      intervalIntegral.integral_sub (hf.intervalIntegrable l m) (hg.intervalIntegrable l m)]
    ring
  rw [hHalf, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
  have hStrip := refined_kernel_midpoint_strip hc hy
  have hTri :=
    (abs_sub ((∫ v in l..a, d v) + ∫ v in a..m, d v) (∫ v in m..(c + y) / 2, g v)).trans
      (add_le_add (abs_add_le (∫ v in l..a, d v) (∫ v in a..m, d v)) le_rfl)
  refine (mul_le_mul_of_nonneg_left hTri zero_le_two).trans ?_
  have hd₀ : 0 ≤ 1 - Real.exp (-y / 2) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [hy]))
  have he : Real.exp (e / 2) ≤ 1.001 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num only [e]) (by norm_num only [e])).trans
      (by norm_num only [e])
  change |∫ v in l..a, d v| ≤ _ at hLow
  change |∫ v in a..m, d v| ≤ _ at hHigh
  change |∫ v in m..(c + y) / 2, g v| ≤ _ at hStrip
  refine
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hLow hHigh) hStrip) zero_le_two).trans ?_
  let d₀ := 1 - Real.exp (-y / 2)
  let K := 7.04 * A + 5.12 * B
  have hK : 0 ≤ K := by
    dsimp only [K]; linarith only [hA, hB]
  have hbase : 0 ≤ 14.72 * y + K * d₀ :=
    add_nonneg (mul_nonneg (by norm_num only) hy) (mul_nonneg hK hd₀)
  rw [show -c / 2 = -x / 2 + e / 2 by
      dsimp only [c]; ring,
    Real.exp_add]
  calc
    _ = ((14.72 * y + K * d₀) * Real.exp (e / 2)) * Real.exp (-x / 2) := by
      dsimp only [K, d₀]
      ring
    _ ≤ ((14.72 * y + K * d₀) * 1.001) * Real.exp (-x / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hbase) (Real.exp_nonneg _)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      change (14.72 * y + K * d₀) * 1.001 ≤ 15 * y + C * d₀
      nlinarith only [hy, mul_le_mul_of_nonneg_right (show 1.001 * K ≤ C from hC) hd₀]

/-- The translated convolution has a short weighted difference bound
even when one factor crosses the start of the monotone decay region. -/
theorem refined_mid_kernel_difference {x y : ℝ} (hx : 27.251 ≤ x) (hy : 0 ≤ y)
    (hweighted : ∀ v : ℝ, |refinedSplineLinear v| * Real.exp (v / 2) ≤ 2.2) :
    |refinedSplineTranslatedKernel (155 / 10 ^ 8) x -
          refinedSplineTranslatedKernel (155 / 10 ^ 8) (x + y)| ≤
      (15 * y + 69 * (1 - Real.exp (-y / 2))) * Real.exp (-x / 2) := by
  exact
    refined_kernel_difference_of_spans (A := 1) (B := 12) (by linarith only [hx]) hy
      (by norm_num only) (by norm_num only) (by linarith only [hx]) (by linarith only [hx])
      (by norm_num only) hweighted

/-- For shifts starting at 22, the wider decay bands give a difference
bound with coefficient 127 for the exponential term. -/
theorem refined_low_kernel_difference {x y : ℝ} (hx : 22 ≤ x) (hy : 0 ≤ y)
    (hweighted : ∀ v : ℝ, |refinedSplineLinear v| * Real.exp (v / 2) ≤ 2.2) :
    |refinedSplineTranslatedKernel (155 / 10 ^ 8) x -
          refinedSplineTranslatedKernel (155 / 10 ^ 8) (x + y)| ≤
      (15 * y + 127 * (1 - Real.exp (-y / 2))) * Real.exp (-x / 2) := by
  exact
    refined_kernel_difference_of_spans (A := 7) (B := 15) hx hy (by norm_num only)
      (by norm_num only) (by linarith only [hx]) (by linarith only [hx]) (by norm_num only)
      hweighted

/-- The midpoint split bounds the weighted kernel on the low comparison
range by the positive-weight overlap mass and the length of the double tail. -/
theorem refined_low_kernel_weighted_le {x : ℝ} (hx : 23 ≤ x) :
    |refinedSplineTranslatedKernel (155 / 10 ^ 8) x| * Real.exp (x / 2) ≤ 61 + 2.47 * (x - 23) := by
  let e : ℝ := 155 / 10 ^ 8
  let c := x - e
  let a : ℝ := 3.2501
  let l : ℝ := -(13 / 4)
  let m := c / 2
  let f := refinedSplineLinear
  let g (v : ℝ) := |f v| * Real.exp (v / 2)
  let q (v : ℝ) := g v * g (c - v)
  have hc : 22 ≤ c := by
    dsimp only [c, e]; linarith only [hx]
  have hm : a ≤ m := by
    dsimp only [a, m]; linarith only [hc]
  have hl : l ≤ a := by norm_num only [l, a]
  have hG : Continuous g :=
    continuous_refined_spline_linear.abs.mul (Real.continuous_exp.comp (continuous_id.div_const _))
  have hQ : Continuous q := hG.mul (hG.comp (continuous_const.sub continuous_id))
  have hN (v : ℝ) : 0 ≤ g v := mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
  have hU (v : ℝ) : g v ≤ 2.2 := refined_spline_linear_weighted_le refined_weighted_sample v
  have hSharp (v : ℝ) (hv : a ≤ v) : g v ≤ 1.57 := refined_decay_weighted_le_sharp hv
  have hMass : (∫ v in l..a, g v) ≤ 6.291 := by
    have hb : (∫ v in l..(2 : ℝ), g v) ≤ 3.54 := by
      rw [intervalIntegral.integral_of_le (by norm_num only [l] : l ≤ 2), ←
        MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact refined_mid_positive_mass_certified
    have hd : (∫ v in (2 : ℝ)..a, g v) ≤ 2.2 * (a - 2) := by
      refine
        (intervalIntegral.integral_mono_on (by norm_num only [a] : (2 : ℝ) ≤ a)
              (hG.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
              (fun v _ ↦ hU v)).trans_eq
          ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [←
      intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable l 2)
        (hG.intervalIntegrable 2 a)]
    dsimp only [a] at hd
    linarith only [hb, hd]
  have hlow : (∫ v in l..a, q v) ≤ 1.57 * 6.291 := by
    have h :=
      intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hl (hQ.intervalIntegrable l a)
        ((hG.const_mul 1.57).intervalIntegrable l a)
        (fun v hv ↦ by
          change g v * g (c - v) ≤ 1.57 * g v
          rw [mul_comm (1.57 : ℝ)]
          exact
            mul_le_mul_of_nonneg_left
              (hSharp _
                (by
                  have ha := hv.2
                  dsimp only [a] at ha ⊢
                  linarith only [hc, ha]))
              (hN v))
    rw [intervalIntegral.integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hMass (by norm_num only))
  have hhigh : (∫ v in a..m, q v) ≤ 1.57 ^ 2 * (m - a) := by
    refine
      (intervalIntegral.integral_mono_on (g := fun _ ↦ (1.57 : ℝ) ^ 2) hm
            (hQ.intervalIntegrable a m) (continuous_const.intervalIntegrable a m) ?_).trans_eq
        ?_
    · intro v hv
      change g v * g (c - v) ≤ (1.57 : ℝ) ^ 2
      rw [pow_two]
      have hp : a ≤ c - v := by
        have hv' := hv.2
        dsimp only [m] at hv'
        dsimp only [a]
        linarith only [hc, hv']
      exact mul_le_mul (hSharp v hv.1) (hSharp _ hp) (hN _) (by norm_num only)
    · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hB : (∫ v in l..m, q v) ≤ 1.57 * 6.291 + 1.57 ^ 2 * (m - a) := by
    rw [←
      intervalIntegral.integral_add_adjacent_intervals (hQ.intervalIntegrable l a)
        (hQ.intervalIntegrable a m)]
    exact add_le_add hlow hhigh
  have hMain :
    |refinedSplineTranslatedKernel e x| * Real.exp (c / 2) ≤
      2 * (1.57 * 6.291 + 1.57 ^ 2 * (m - a)) := by
    have hq (v : ℝ) : Real.exp (c / 2) * |f v * f (c - v)| = q v := by
      dsimp only [q, g]
      rw [abs_mul, ←
        show Real.exp (v / 2) * Real.exp ((c - v) / 2) = Real.exp (c / 2) by
          rw [← Real.exp_add, show v / 2 + (c - v) / 2 = c / 2 by ring]]
      ring
    rw [refined_kernel_half x (by linarith only [hc] : 0 ≤ c), abs_mul,
      abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    calc
      _ ≤ (∫ v in l..m, |f v * f (c - v)|) * Real.exp (c / 2) :=
        mul_le_mul_of_nonneg_right (intervalIntegral.abs_integral_le_integral_abs (hl.trans hm))
          (Real.exp_nonneg _)
      _ = ∫ v in l..m, q v := by
        rw [mul_comm, ← intervalIntegral.integral_const_mul]
        simp only [hq]
      _ ≤ _ := hB
  have he : Real.exp (e / 2) ≤ 1.001 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num only [e]) (by norm_num only [e])).trans
      (by norm_num only [e])
  have hn : 0 ≤ 2 * (1.57 * 6.291 + 1.57 ^ 2 * (m - a)) :=
    mul_nonneg zero_le_two
      (add_nonneg (by norm_num only) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hm)))
  change |refinedSplineTranslatedKernel e x| * Real.exp (x / 2) ≤ _
  rw [show x / 2 = c / 2 + e / 2 by
      dsimp only [c]; ring,
    Real.exp_add, ← mul_assoc]
  refine (mul_le_mul hMain he (Real.exp_nonneg _) hn).trans ?_
  dsimp only [m, a, c, e]
  linarith only [hx]

end PseudoPrime.PrimeTestBounds.MillerRabin
