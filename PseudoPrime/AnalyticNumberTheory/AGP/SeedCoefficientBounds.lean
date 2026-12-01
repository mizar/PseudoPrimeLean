/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.Real.GoldenRatio
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Rational margins for the asymptotic seed parameters -/

public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- Entropy of retaining a fraction `r` of the initial primorial factors. -/
@[expose]
noncomputable def seedEntropy (r : ℝ) : ℝ :=
  -(r * Real.log r + (1 - r) * Real.log (1 - r))

/-- The entropy at one third equals the normalized coefficient of the
weighted binomial lower bound. -/
theorem seedEntropy_third : seedEntropy (1 / 3) = Real.log (27 / 4) / 3 := by
  unfold seedEntropy
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num only]
  rw [Real.log_div (by norm_num only : (1 : ℝ) ≠ 0) (by norm_num only),
    Real.log_div (by norm_num only : (2 : ℝ) ≠ 0) (by norm_num only),
    Real.log_div (by norm_num only : (27 : ℝ) ≠ 0) (by norm_num only),
    show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num only, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num only,
    Real.log_pow, Real.log_pow, Real.log_one]
  push_cast
  ring

/-- Certified rational entropy lower bound for the one-third construction. -/
theorem seedEntropy_third_lower : (1273 / 2000 : ℝ) < seedEntropy (1 / 3) := by
  rw [seedEntropy_third, Real.log_div (by norm_num only : (27 : ℝ) ≠ 0) (by norm_num only),
    show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num only, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num only,
    Real.log_pow, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [Real.log_three_gt_d9, Real.log_two_lt_d9]

/-- Express the three-eighths entropy by the three logarithms in the
weighted binomial expansion. -/
theorem seedEntropy_three_eighths_eq :
    seedEntropy (3 / 8) = 3 * Real.log 2 - (3 / 8) * Real.log 3 - (5 / 8) * Real.log 5 := by
  unfold seedEntropy
  rw [show (1 : ℝ) - 3 / 8 = 5 / 8 by norm_num only,
    Real.log_div (by norm_num only : (3 : ℝ) ≠ 0) (by norm_num only),
    Real.log_div (by norm_num only : (5 : ℝ) ≠ 0) (by norm_num only),
    show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num only, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only

/-- Certified rational entropy lower bound for the three-eighths construction. -/
theorem seedEntropy_three_eighths : (1323 / 2000 : ℝ) < seedEntropy (3 / 8) := by
  rw [seedEntropy_three_eighths_eq]
  linarith only [Real.log_three_lt_d9, Real.log_five_lt_d9, Real.log_two_gt_d9]

/-- Rational comparison for the baseline unconditional coefficient `2.36`. -/
theorem seed_coefficient_236 :
    (1 : ℝ) + (1 - 2 / 5) * ((1 / 3) / (2 / 5) + 1 / 100000) <
      (59 / 25) * (999 / 1000) * seedEntropy (1 / 3) := by
  linarith only [seedEntropy_third_lower]

/-- Rational comparison for coefficient `2.31` with distribution exponent `83/200`. -/
theorem seed_coefficient_231 :
    (1 : ℝ) + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000) <
      (231 / 100) * (9999 / 10000) * seedEntropy (1 / 3) := by
  linarith only [seedEntropy_third_lower]

/-- Rational comparison for coefficient `2.08` at the distribution exponent
used in the GRH branch. This arithmetic comparison has no analytic hypothesis. -/
theorem seed_coefficient_208 :
    (1 : ℝ) + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000) <
      (52 / 25) * (99999 / 100000) * seedEntropy (3 / 8) := by
  linarith only [seedEntropy_three_eighths]

private theorem weighted_log_ratio_le {r p : ℝ} (hr : 0 < r) (hp : 0 < p) :
    r * (Real.log p - Real.log r) ≤ p - r := by
  rw [← Real.log_div hp.ne' hr.ne']
  have h := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hp hr)) hr.le
  rw [sub_mul, div_mul_cancel₀ _ hr.ne', one_mul, mul_comm] at h
  exact h

/-- On the open unit interval the seed entropy lies below its tangent at p.
This gives the sharp coefficient when the affine numerator matches the tangent. -/
theorem seedEntropy_le_crossEntropy {r p : ℝ} (hr : 0 < r) (hr' : r < 1) (hp : 0 < p)
    (hp' : p < 1) : seedEntropy r ≤ -(r * Real.log p + (1 - r) * Real.log (1 - p)) := by
  unfold seedEntropy
  linarith only [weighted_log_ratio_le hr hp,
    weighted_log_ratio_le (sub_pos.mpr hr') (sub_pos.mpr hp')]

/-- The minimum GRH entropy coefficient is the reciprocal logarithm of the golden ratio,
attained when the retained fraction is the reciprocal of its square. -/
theorem grh_entropy_coefficient_min :
    IsLeast ((fun r : ℝ => (1 + r) / seedEntropy r) '' Set.Ioo 0 (1 / 2))
      (1 / Real.log Real.goldenRatio) := by
  let φ := Real.goldenRatio
  let p := (φ ^ 2)⁻¹
  have hφ : 1 < φ := Real.one_lt_goldenRatio
  have hφ₀ := zero_lt_one.trans hφ
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hp : 0 < p := inv_pos.mpr (sq_pos_of_pos hφ₀)
  have hhalf : p < 1 / 2 := by
    rw [show p = 1 / φ ^ 2 by rw [one_div]]
    exact one_div_lt_one_div_of_lt (by norm_num only) (by linarith only [hφ, hsq])
  have hcomp : 1 - p = φ⁻¹ := by
    change 1 - (φ ^ 2)⁻¹ = φ⁻¹
    apply (mul_left_inj' (sq_pos_of_pos hφ₀).ne').mp
    rw [sub_mul, one_mul, inv_mul_cancel₀ (sq_pos_of_pos hφ₀).ne', pow_two, ← mul_assoc,
      inv_mul_cancel₀ hφ₀.ne', one_mul]
    nlinarith only [hsq]
  have he (r : ℝ) : -(r * Real.log p + (1 - r) * Real.log (1 - p)) = (1 + r) * Real.log φ := by
    simp only [hcomp, p, Real.log_inv, Real.log_pow, Nat.cast_ofNat]
    ring
  have hl := Real.log_pos hφ
  refine ⟨⟨p, ⟨hp, hhalf⟩, ?_⟩, ?_⟩
  · have hEnt : seedEntropy p = (1 + p) * Real.log φ := he p
    change (1 + p) / seedEntropy p = 1 / Real.log φ
    rw [hEnt, ← div_div, div_self (by linarith only [hp] : 1 + p ≠ 0)]
  · rintro _ ⟨r, ⟨hr, hrh⟩, rfl⟩
    have hr' : r < 1 := by linarith only [hrh]
    have hent : 0 < seedEntropy r := by
      unfold seedEntropy
      exact
        neg_pos.mpr
          (add_neg (mul_neg_of_pos_of_neg hr (Real.log_neg hr hr'))
            (mul_neg_of_pos_of_neg (sub_pos.mpr hr')
              (Real.log_neg (sub_pos.mpr hr') (by linarith only [hr]))))
    apply (div_le_div_iff₀ hl hent).mpr
    rw [one_mul]
    exact (seedEntropy_le_crossEntropy hr hr' hp (by linarith only [hhalf])).trans_eq (he r)

/-- The infimum over the admissible retained fractions equals the attained GRH coefficient. -/
theorem grh_entropy_coefficient_inf :
    sInf ((fun r : ℝ => (1 + r) / seedEntropy r) '' Set.Ioo 0 (1 / 2)) =
      1 / Real.log Real.goldenRatio := by
  exact grh_entropy_coefficient_min.csInf_eq

/-- The unconditional variational coefficient is attained at a retained fraction
satisfying `p^5 = (1-p)^12`. The polynomial sign change locates it between one
third and two fifths, and the entropy tangent certifies global minimality. -/
theorem unconditional_entropy_coefficient_min :
    ∃ p ∈ Set.Icc (1 / 3 : ℝ) (2 / 5),
      p ^ 5 = (1 - p) ^ 12 ∧
        IsLeast ((fun r : ℝ => (1 + 7 / 5 * r) / seedEntropy r) '' Set.Ioo 0 (1 / 2))
          (1 / (-Real.log (1 - p))) := by
  let f (p : ℝ) := p ^ 5 - (1 - p) ^ 12
  have hf : Continuous f := by
    unfold f; fun_prop
  have hz : 0 ∈ Set.Icc (f (1 / 3)) (f (2 / 5)) := by constructor <;> norm_num only [f]
  obtain ⟨p, hp, hroot⟩ := intermediate_value_Icc (by norm_num only) hf.continuousOn hz
  have hpow := sub_eq_zero.mp hroot
  have hp₀ : 0 < p := (by norm_num only : (0 : ℝ) < 1 / 3).trans_le hp.1
  have hp₂ : p < 1 / 2 := hp.2.trans_lt (by norm_num only)
  have hp₁ : p < 1 := hp₂.trans (by norm_num only)
  have hlog := congrArg Real.log hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  have htangent (r : ℝ) :
    -(r * Real.log p + (1 - r) * Real.log (1 - p)) = (1 + 7 / 5 * r) * (-Real.log (1 - p)) := by
    have h : Real.log p = 12 / 5 * Real.log (1 - p) := by
      norm_num only [Nat.cast_ofNat] at hlog
      linarith only [hlog]
    rw [h]
    ring
  have hl := neg_pos.mpr (Real.log_neg (sub_pos.mpr hp₁) (sub_lt_self 1 hp₀))
  refine ⟨p, hp, hpow, ⟨p, ⟨hp₀, hp₂⟩, ?_⟩, ?_⟩
  · have he : seedEntropy p = _ := htangent p
    change (1 + 7 / 5 * p) / seedEntropy p = _
    rw [he, ← div_div, div_self (by linarith only [hp₀] : 1 + 7 / 5 * p ≠ 0)]
  · rintro _ ⟨r, ⟨hr, hr₂⟩, rfl⟩
    have hr₁ : r < 1 := hr₂.trans (by norm_num only)
    have hpos : 0 < seedEntropy r := by
      unfold seedEntropy
      exact
        neg_pos.mpr
          (add_neg (mul_neg_of_pos_of_neg hr (Real.log_neg hr hr₁))
            (mul_neg_of_pos_of_neg (sub_pos.mpr hr₁)
              (Real.log_neg (sub_pos.mpr hr₁) (sub_lt_self 1 hr))))
    apply (div_le_div_iff₀ hl hpos).mpr
    rw [one_mul]
    exact (seedEntropy_le_crossEntropy hr hr₁ hp₀ hp₁).trans_eq (htangent r)

/-- The polynomial characterizing the unconditional optimum has at most one
root in the unit interval: the left power increases and the right power decreases. -/
theorem seed_fraction_unique {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (he : p ^ 5 = (1 - p) ^ 12) (hf : q ^ 5 = (1 - q) ^ 12) : p = q := by
  have mono {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (h : x < y) :
    x ^ 5 - (1 - x) ^ 12 < y ^ 5 - (1 - y) ^ 12 := by
    linarith only [pow_lt_pow_left₀ h hx (by decide : (5 : ℕ) ≠ 0),
      pow_le_pow_left₀ (sub_nonneg.mpr hy) (sub_le_sub_left h.le 1) 12]
  apply le_antisymm
  · by_contra! h
    have hm := mono hq.1 hp.2 h
    rw [he, hf, sub_self, sub_self] at hm
    exact (lt_irrefl _) hm
  · by_contra! h
    have hm := mono hp.1 hq.2 h
    rw [he, hf, sub_self, sub_self] at hm
    exact (lt_irrefl _) hm

/-- At the unique optimizing fraction the reciprocal logarithm gives the exact
infimum used by the unconditional seed parameter theorem. -/
theorem unconditional_entropy_coefficient_inf {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (he : p ^ 5 = (1 - p) ^ 12) :
    sInf ((fun r : ℝ => (1 + 7 / 5 * r) / seedEntropy r) '' Set.Ioo 0 (1 / 2)) =
      1 / (-Real.log (1 - p)) := by
  obtain ⟨q, hq, hf, hmin⟩ := unconditional_entropy_coefficient_min
  have hq' : q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(by norm_num only : (0 : ℝ) ≤ 1 / 3).trans hq.1, hq.2.trans (by norm_num only)⟩
  exact seed_fraction_unique hp hq' he hf ▸ hmin.csInf_eq

/-- A strict coefficient margin at the limiting distribution exponent survives simultaneous
losses in distribution, retained entropy, and seed size. The scale K then satisfies both
strict inequalities needed for rounding. -/
theorem exists_seed_parameters {r θ₀ A : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) (hθ : 0 < θ₀)
    (hθ' : θ₀ ≤ 1) (hA : (1 + (1 - θ₀) * (r / θ₀)) / seedEntropy r < A) :
    ∃ θ α η K : ℝ,
      0 < θ ∧
        θ < θ₀ ∧
        0 < α ∧
        α < 1 ∧ 0 < η ∧ 1 < α * seedEntropy r * K ∧ (1 + (1 - θ) * (r / θ + η)) * K < A := by
  have hr₁ : r < 1 := by linarith only [hr']
  have he : 0 < seedEntropy r := by
    unfold seedEntropy
    exact
      neg_pos.mpr
        (add_neg (mul_neg_of_pos_of_neg hr (Real.log_neg hr hr₁))
          (mul_neg_of_pos_of_neg (sub_pos.mpr hr₁)
            (Real.log_neg (sub_pos.mpr hr₁) (by linarith only [hr]))))
  let f (t : ℝ) := 1 + (1 - (θ₀ - t)) * (r / (θ₀ - t) + t)
  let g (t : ℝ) := A * ((1 - t) * seedEntropy r)
  have hf : ContinuousAt f 0 := by
    dsimp only [f]
    fun_prop (disch := simpa only [sub_zero] using hθ.ne')
  have hg : ContinuousAt g 0 := by
    dsimp only [g]; fun_prop
  have hfg : f 0 < g 0 := by
    simpa only [f, g, sub_zero, add_zero, one_mul] using (div_lt_iff₀ he).mp hA
  have hev := hf.eventually_lt hg hfg
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hδ (lt_min hθ zero_lt_one))
  have htδ := lt_of_lt_of_le ht' (min_le_left _ _)
  have htθ := lt_of_lt_of_le ht' ((min_le_right _ _).trans (min_le_left _ _))
  have ht₁ := lt_of_lt_of_le ht' ((min_le_right _ _).trans (min_le_right _ _))
  have hdist : dist t 0 < δ := by simpa only [Real.dist_eq, sub_zero, abs_of_pos ht] using htδ
  have hgap := hball hdist
  have hden := mul_pos (sub_pos.mpr ht₁) he
  have hnum : 0 < f t :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (by linarith only [hθ', ht]) (add_nonneg (div_pos hr (sub_pos.mpr htθ)).le ht.le))
  have hinter : 1 / ((1 - t) * seedEntropy r) < A / f t := by
    apply (div_lt_div_iff₀ hden hnum).mpr
    simpa only [one_mul, g] using hgap
  obtain ⟨K, hlow, hhigh⟩ := exists_between hinter
  exact
    ⟨θ₀ - t, 1 - t, t, K, sub_pos.mpr htθ, sub_lt_self _ ht, sub_pos.mpr ht₁, sub_lt_self _ ht, ht,
      (mul_comm K _ ▸ (div_lt_iff₀ hden).mp hlow), (mul_comm K _ ▸ (lt_div_iff₀ hnum).mp hhigh)⟩

/-- Every coefficient strictly above the unconditional variational threshold admits
a retained fraction and strict seed margins below distribution exponent 5/12. -/
theorem exists_unconditional_seed_parameters {A : ℝ}
    (hA : sInf ((fun r : ℝ => (1 + 7 / 5 * r) / seedEntropy r) '' Set.Ioo 0 (1 / 2)) < A) :
    ∃ r ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∃ θ α η K : ℝ,
        0 < θ ∧
          θ < 5 / 12 ∧
          0 < α ∧
          α < 1 ∧ 0 < η ∧ 1 < α * seedEntropy r * K ∧ (1 + (1 - θ) * (r / θ + η)) * K < A := by
  have hn : (Set.Ioo (0 : ℝ) (1 / 2)).Nonempty := ⟨1 / 3, by constructor <;> norm_num only⟩
  obtain ⟨_, ⟨r, hr, rfl⟩, h⟩ := exists_lt_of_csInf_lt (hn.image _) hA
  refine ⟨r, hr, exists_seed_parameters hr.1 hr.2 (by norm_num only) (by norm_num only) ?_⟩
  rwa [show (1 - 5 / 12) * (r / (5 / 12)) = 7 / 5 * r by ring]

/-- The unconditional variational threshold lies strictly between 2.30130172259
and 2.30130172261. Polynomial signs bracket the optimizer, and rational Taylor
certificates at the two endpoints bound its reciprocal logarithm. -/
theorem unconditional_coefficient_interval :
    sInf ((fun r : ℝ => (1 + 7 / 5 * r) / seedEntropy r) '' Set.Ioo 0 (1 / 2)) ∈
      Set.Ioo (230130172259 / 100000000000) (230130172261 / 100000000000) := by
  let f (p : ℝ) := p ^ 5 - (1 - p) ^ 12
  have hf : Continuous f := by
    unfold f; fun_prop
  let l : ℝ := 352435369898 / 1000000000000
  let u : ℝ := 352435369899 / 1000000000000
  have hz : 0 ∈ Set.Icc (f l) (f u) := by constructor <;> norm_num only [f, l, u]
  obtain ⟨p, hp, hroot⟩ := intermediate_value_Icc (by norm_num only [l, u]) hf.continuousOn hz
  have hp' : p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(by norm_num only [l] : 0 ≤ l).trans hp.1, hp.2.trans (by norm_num only [u])⟩
  rw [unconditional_entropy_coefficient_inf hp' (sub_eq_zero.mp hroot)]
  have hlo :=
    (Analysis.rationalLogIntervalCheck_sound
        (by decide +kernel :
          Analysis.rationalLogIntervalCheck (647564630101 / 1000000000000) 0 34
              (-434536675562 / 1000000000000) 0 =
            true)).1
  have hhi :=
    (Analysis.rationalLogIntervalCheck_sound
        (by decide +kernel :
          Analysis.rationalLogIntervalCheck (647564630102 / 1000000000000) 0 34 (-1)
              (-434536675560 / 1000000000000) =
            true)).2
  norm_num only [Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at hlo hhi
  have hl := Real.log_le_log (by norm_num only [u] : 0 < 1 - u) (sub_le_sub_left hp.2 1)
  have hu :=
    Real.log_le_log ((by norm_num only [u] : 0 < 1 - u).trans_le (sub_le_sub_left hp.2 1))
      (sub_le_sub_left hp.1 1)
  norm_num only [l, u] at hl hu
  have hpos : 0 < -Real.log (1 - p) := by linarith only [hu, hhi]
  constructor
  · apply (lt_div_iff₀ hpos).mpr
    linarith only [hl, hlo]
  · apply (div_lt_iff₀ hpos).mpr
    linarith only [hu, hhi]

/-- The rational coefficient 2.30131 admits simultaneous strict seed-count and
size margins below the limiting distribution exponent 5/12. -/
theorem seed_parameters_230131 :
    ∃ r ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∃ θ α η K : ℝ,
        0 < θ ∧
          θ < 5 / 12 ∧
          0 < α ∧
          α < 1 ∧
          0 < η ∧
          1 < α * seedEntropy r * K ∧ (1 + (1 - θ) * (r / θ + η)) * K < 230131 / 100000 := by
  exact
    exists_unconditional_seed_parameters
      (unconditional_coefficient_interval.2.trans (by norm_num only))

/-- Above the reciprocal logarithm of the golden ratio there are strict seed margins
with distribution exponent below one half and a retained fraction attaining the minimum. -/
theorem exists_grh_seed_parameters {A : ℝ} (hA : 1 / Real.log Real.goldenRatio < A) :
    ∃ r ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∃ θ α η K : ℝ,
        0 < θ ∧
          θ < 1 / 2 ∧
          0 < α ∧
          α < 1 ∧ 0 < η ∧ 1 < α * seedEntropy r * K ∧ (1 + (1 - θ) * (r / θ + η)) * K < A := by
  obtain ⟨r, hr, he⟩ := grh_entropy_coefficient_min.1
  refine ⟨r, hr, exists_seed_parameters hr.1 hr.2 (by norm_num only) (by norm_num only) ?_⟩
  change (1 + r) / seedEntropy r = _ at he
  rw [show (1 - 1 / 2) * (r / (1 / 2)) = r by ring, he]
  exact hA

/-- At the smooth-modulus parameters the target divisor rate is strictly below entropy
and strictly above the rate required for coefficient 2.25088. Rational Taylor bounds
control the two logarithms in the entropy. -/
theorem smooth_seed_margins_225088 :
    let r : ℝ := 358709 / 1000000
    let θ : ℝ := 433333 / 1000000
    let ρ := r / θ + 1 / 10000000
    let c : ℝ := 6526717 / 10000000
    c < seedEntropy r ∧ 1 + (1 - θ) * ρ < (225088 / 100000) * c := by
  intro r θ ρ c
  have hr :=
    (Analysis.rationalLogIntervalCheck_sound
        (by decide +kernel :
          Analysis.rationalLogIntervalCheck (358709 / 1000000) 0 48 (-2) (-102524380 / 100000000) =
            true)).2
  have hs :=
    (Analysis.rationalLogIntervalCheck_sound
        (by decide +kernel :
          Analysis.rationalLogIntervalCheck (641291 / 1000000) 0 30 (-1) (-44427194 / 100000000) =
            true)).2
  norm_num only [Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at hr hs
  constructor
  · unfold seedEntropy
    rw [show 1 - r = 641291 / 1000000 by norm_num only [r]]
    dsimp only [r, c]
    linarith only [hr, hs]
  · norm_num only [r, θ, ρ, c]

end PseudoPrime.AnalyticNumberTheory.AGP
