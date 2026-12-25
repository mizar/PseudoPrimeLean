/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalKernelIntegral
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalWindow
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroCount100RH
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroCountBudgetRH
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroCountArgumentRH

/-! # Two-sided zero-count discrepancy in the optimal kernel integral -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Count discrepancy without the constant 7/4. Extend the count by
its value at zero on negative inputs for global measurability. Only
positive heights are used by the Stieltjes integrals. -/
@[expose]
noncomputable def countRemainder (t : ℝ) : ℝ :=
  zeroCount (max t 0) - (1 / Real.pi) * t * (Real.log t - Real.log (2 * Real.pi) - 1)

/-- At nonnegative heights the remainder restores the constant
removed by the existing zero-count error convention. -/
theorem count_remainder_eq {t : ℝ} (ht : 0 ≤ t) : countRemainder t = zeroCountError t + 7 / 4 := by
  rw [countRemainder, max_eq_left ht, zeroCountError]
  ring

/-- Monotonicity of the closed zero count on nonnegative heights
gives a measurable extension and hence a measurable remainder. -/
theorem count_remainder_measurable : Measurable countRemainder := by
  have h : Monotone (fun t : ℝ ↦ zeroCount (max t 0)) := fun _ _ ht ↦
    zeroCount_mono (le_max_right _ _) (max_le_max ht le_rfl)
  exact
    h.measurable.sub
      ((measurable_const.mul measurable_id).mul
        ((Real.measurable_log.sub measurable_const).sub measurable_const))

/-- Before 2πe the smooth count is nonpositive and bounded below
by -2 via the logarithm inequality at the reciprocal argument. -/
private theorem count_main_low {t : ℝ} (ht : 0 < t) (hu : t ≤ 2 * Real.pi * Real.exp 1) :
    (1 / Real.pi) * t * (Real.log t - Real.log (2 * Real.pi) - 1) ∈ Set.Icc (-2 : ℝ) 0 := by
  have hp := mul_pos two_pos Real.pi_pos
  have hl := Real.log_le_sub_one_of_pos (div_pos hp ht)
  rw [Real.log_div hp.ne' ht.ne'] at hl
  have h := mul_le_mul_of_nonneg_left hl ht.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ ht.ne', mul_one] at h
  have he := Real.log_le_log ht hu
  rw [Real.log_mul hp.ne' (Real.exp_pos 1).ne', Real.log_exp] at he
  rw [one_div, mul_assoc, inv_mul_eq_div]
  exact
    ⟨(le_div_iff₀ Real.pi_pos).mpr (by linarith only [h]),
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith only [he]))
        Real.pi_pos.le⟩

/-- Combine the finite count at 100 with the argument bound from
2πe onward. The comparison height Y absorbs the positive logarithm. -/
theorem count_remainder_bound (hRH : RiemannHypothesis) {t Y : ℝ} (ht : 0 < t) (hy : 1 ≤ Y)
    (hty : t ≤ Y) : |countRemainder t| ≤ 100 + 10 * Real.log Y := by
  have hlog := Real.log_nonneg hy
  rcases le_total t (2 * Real.pi * Real.exp 1) with h | h
  · have hp :=
      mul_le_mul Real.pi_lt_four.le Real.exp_one_lt_three.le (Real.exp_pos 1).le (by norm_num only)
    have hc :=
      (zeroCount_mono ht.le (show t ≤ 100 by linarith only [h, hp])).trans
        (zero_count_100_le_64 hRH)
    have hn : 0 ≤ zeroCount t := by
      rw [zeroCount_eq_sum]
      exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hm := count_main_low ht h
    rw [countRemainder, max_eq_left ht.le]
    exact abs_le.mpr ⟨by linarith only [hn, hm.2, hlog], by linarith only [hc, hm.1, hlog]⟩
  · have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) Real.pi_pos.le
    have hi : 2 / (5 * t) ≤ 1 :=
      (div_le_iff₀ (mul_pos (by norm_num only) ht)).mpr (by linarith only [h, he, Real.pi_gt_three])
    have hb := zero_count_budget_of_RH hRH h
    rw [count_remainder_eq ht.le, zeroCountError]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num only : (0 : ℝ) < 7 / 4)]
    linarith only [hb, hi, hlog, Real.log_le_log ht hty]

/-- Sum of the absolute Stieltjes error integrals in frequency
coordinates, including the outer scaling H. The first piece is
regularized by subtracting one before dividing by the frequency. -/
@[expose]
noncomputable def kernelCountCost (H : ℝ) : ℝ :=
  H *
    ((∫ x in Set.Ioc (0 : ℝ) 1,
        |countRemainder (x / H) * deriv (fun y ↦ (differenceKernel y - 1) / y) x|) +
      ∫ x in Set.Ioi (1 : ℝ), |countRemainder (x / H) * deriv (fun y ↦ differenceKernel y / y) x|)

/-- At width H in (0,1], both parts are absolutely integrable.
Use 1/H as comparison height on the head and x/H on the tail. -/
theorem kernel_count_parts (hRH : RiemannHypothesis) {H : ℝ} (hh : H ∈ Set.Ioc (0 : ℝ) 1) :
    let E := fun x ↦ countRemainder (x / H)
    let A := 100 + 10 * Real.log (1 / H)
    let f := fun x ↦ E x * deriv (fun y ↦ (differenceKernel y - 1) / y) x
    let g := fun x ↦ E x * deriv (fun y ↦ differenceKernel y / y) x
    (MeasureTheory.IntegrableOn f (Set.Ioc 0 1) ∧ (∫ x in Set.Ioc (0 : ℝ) 1, |f x|) ≤ A * (3 / 2)) ∧
      (MeasureTheory.IntegrableOn g (Set.Ioi 1) ∧
        (∫ x in Set.Ioi (1 : ℝ), |g x|) ≤ A * (14 + 49 / 3) + 10 * (14 + 49 / 9)) := by
  intro E A f g
  have ht : 1 ≤ 1 / H :=
    (le_div_iff₀ hh.1).mpr
      (by
        rw [one_mul]; exact hh.2)
  have ha : 0 ≤ A :=
    add_nonneg (by norm_num only) (mul_nonneg (by norm_num only) (Real.log_nonneg ht))
  have he : Measurable E := count_remainder_measurable.comp (measurable_id.div_const H)
  constructor
  · exact
      kernel_head_error ha he fun x hx ↦
        count_remainder_bound hRH (div_pos hx.1 hh.1) ht (div_le_div_of_nonneg_right hx.2 hh.1.le)
  · apply kernel_tail_error ha he
    intro x hx
    have hp := zero_lt_one.trans (Set.mem_Ioi.mp hx)
    have hy := ht.trans (div_le_div_of_nonneg_right (Set.mem_Ioi.mp hx).le hh.1.le)
    refine (count_remainder_bound hRH (div_pos hp hh.1) hy le_rfl).trans_eq ?_
    rw [Real.log_div hp.ne' hh.1.ne', show A = 100 + 10 * Real.log (1 / H) from rfl,
      Real.log_div one_ne_zero hh.1.ne', Real.log_one]
    ring

/-- The exact point-count contribution is linear in H and H log(1/H).
This combines the head and tail with the two-sided count convention. -/
theorem kernel_count_cost_le (hRH : RiemannHypothesis) {H : ℝ} (hh : H ∈ Set.Ioc (0 : ℝ) 1) :
    kernelCountCost H ≤
      H * ((100 + 10 * Real.log (1 / H)) * (1.5 + 14 + 49 / 3) + 10 * (14 + 49 / 9)) := by
  obtain ⟨⟨_, h⟩, ⟨_, k⟩⟩ := kernel_count_parts hRH hh
  apply mul_le_mul_of_nonneg_left _ hh.1.le
  exact (add_le_add h k).trans_eq (by ring)

/-- The medium and high windows have normalized width between
one and L/2. Compare their denominators to 2 and L respectively. -/
private theorem count_width_range {L K : ℝ} (hl : 43 ≤ L) (hk : K ∈ Set.Icc (0.38 : ℝ) 0.4) :
    L / (2 * Real.pi * K) ∈ Set.Icc 1 (L / 2) := by
  have hb : 2 ≤ 2 * Real.pi * K := by
    linarith only [Real.pi_gt_three, mul_le_mul_of_nonneg_left hk.1 Real.pi_pos.le]
  have hu : 2 * Real.pi * K ≤ L := by
    linarith only [Real.pi_lt_four, mul_le_mul_of_nonneg_left hk.2 Real.pi_pos.le, hl]
  exact
    ⟨(le_div_iff₀ (two_pos.trans_le hb)).mpr
        (by
          rw [one_mul]; exact hu),
      div_le_div_of_nonneg_left (by linarith only [hl]) two_pos hb⟩

/-- For log height at least 43 the factor H L is at most one
millionth. The lower bound on the width controls log(1/H). -/
theorem kernel_scale_range {x K : ℝ} (hx : 0 < x) (hl : 43 ≤ Real.log x)
    (hk : K ∈ Set.Icc (0.38 : ℝ) 0.4) :
    let H := Real.log x / (2 * Real.pi * K) / Real.sqrt x
    H ∈ Set.Ioc (0 : ℝ) 1 ∧ H * Real.log x ≤ 0.000001 ∧ Real.log (1 / H) ≤ Real.log x / 2 := by
  intro H
  have hw := count_width_range hl hk
  have hp := Real.sqrt_pos_of_pos hx
  have hh : 0 < H := div_pos (zero_lt_one.trans_le hw.1) hp
  have hL : 1 ≤ Real.log x := by linarith only [hl]
  have hm : H * Real.log x ≤ 0.000001 := by
    unfold H
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    linarith only [window_sqrt_lower hx hl, mul_le_mul_of_nonneg_right hw.2 (zero_le_one.trans hL)]
  have h₁ : 1 / H ≤ Real.sqrt x := by
    rw [div_le_iff₀ hh, show Real.sqrt x * H = _ from mul_div_cancel₀ _ hp.ne']
    exact hw.1
  refine ⟨⟨hh, by linarith only [hm, mul_le_mul_of_nonneg_left hL hh.le]⟩, hm, ?_⟩
  exact (Real.log_le_log (div_pos one_pos hh) h₁).trans_eq (Real.log_sqrt hx.le)

/-- For both window scales and every log height at least 43 the
integrated two-sided count discrepancy costs less than 0.001. -/
theorem kernel_count_budget (hRH : RiemannHypothesis) {x K : ℝ} (hx : 0 < x) (hl : 43 ≤ Real.log x)
    (hk : K ∈ Set.Icc (0.38 : ℝ) 0.4) :
    kernelCountCost (Real.log x / (2 * Real.pi * K) / Real.sqrt x) < 0.001 := by
  obtain ⟨hh, hm, ht⟩ := kernel_scale_range hx hl hk
  refine (kernel_count_cost_le hRH hh).trans_lt ?_
  linarith only [hm, mul_le_mul_of_nonneg_left ht hh.1.le, mul_le_mul_of_nonneg_left hl hh.1.le]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
