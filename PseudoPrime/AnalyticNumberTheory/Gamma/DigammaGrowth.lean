/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Gamma.LogShift

/-! # Vertical growth of digamma -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Gamma

/-- The mirror of `norm_digamma_one_add_mul_I_le`,
generalized from `Re s = 1` to any
`Re s = 1 + r` with `r ≥ 0` real (not necessarily an integer). The bound uses
`max(Γ(r+1/2), Γ(r+3/2)) + 1` (a harmless `+1` slack) in place of `√π`, so that the center
strict-inequality step doesn't need strict convexity of `Γ`.
Needed for the zeta-side estimate's horizontal-edge
bound, whose real part ranges continuously over an interval. -/
theorem norm_digamma_shift_add_mul_I_le (r : ℝ) (hr : 0 ≤ r) (t : ℝ) :
    ‖Complex.digamma ((1 + r : ℝ) + (t : ℂ) * Complex.I)‖ ≤
      8 *
        (Real.log (max (Real.Gamma (r + 1 / 2)) (Real.Gamma (r + 3 / 2)) + 1) -
          Real.log ‖Complex.Gamma ((1 + r : ℝ) + (t : ℂ) * Complex.I)‖) := by
  set c : ℂ := (1 + r : ℝ) + (t : ℂ) * Complex.I with hc_def
  have hcre : c.re = 1 + r := by
    simp only [hc_def, Complex.ofReal_add, Complex.ofReal_one, Complex.add_re, Complex.one_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      mul_one, sub_self, add_zero]
  have hre_bound : ∀ w : ℂ, w ∈ Metric.ball c (1 / 2 : ℝ) → |w.re - (1 + r)| < 1 / 2 := by
    intro w hw
    have hd : ‖w - c‖ < 1 / 2 := by simpa only [Metric.mem_ball, Complex.dist_eq] using hw
    have hle := Complex.abs_re_le_norm (w - c)
    rw [Complex.sub_re, hcre] at hle
    exact lt_of_le_of_lt hle hd
  have hball : ∀ w ∈ Metric.ball c (1 / 2 : ℝ), 0 < w.re := by
    intro w hw
    have := (abs_lt.mp (hre_bound w hw)).1
    linarith only [this, hr]
  obtain ⟨g, hg', hgRe⟩ :=
    exists_digamma_primitive_re_logGamma (by norm_num only : (0 : ℝ) < 1 / 2) hball
  set Gbound : ℝ := max (Real.Gamma (r + 1 / 2)) (Real.Gamma (r + 3 / 2)) + 1 with hGbound_def
  have hRe_le : ∀ w ∈ Metric.ball c (1 / 2 : ℝ), (g w).re ≤ Real.log Gbound := by
    intro w hw
    have hwre_mem : w.re ∈ Set.Icc (r + 1 / 2 : ℝ) (r + 3 / 2) := by
      have := abs_lt.mp (hre_bound w hw)
      constructor <;> linarith only [this.1, this.2]
    have hwre_pos : 0 < w.re := by linarith only [hwre_mem.1, hr]
    rw [hgRe w hw]
    have h1 : ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := norm_Gamma_le_Gamma_re hwre_pos
    have h2 : Real.Gamma w.re ≤ max (Real.Gamma (r + 1 / 2)) (Real.Gamma (r + 3 / 2)) :=
      Real.convexOn_Gamma.le_max_of_mem_Icc (Set.mem_Ioi.mpr (by linarith only [hr]))
        (Set.mem_Ioi.mpr (by linarith only [hr])) hwre_mem
    apply Real.log_le_log (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hwre_pos))
    calc
      ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := h1
      _ ≤ max (Real.Gamma (r + 1 / 2)) (Real.Gamma (r + 3 / 2)) := h2
      _ ≤ Gbound := by
        rw [hGbound_def]
        exact le_add_of_nonneg_right (by norm_num only)
  have hccenter : c ∈ Metric.ball c (1 / 2 : ℝ) := Metric.mem_ball_self (by norm_num only)
  set M : ℝ := Real.log Gbound - (g c).re with hM_def
  have hMpos : 0 < M := by
    have hle := hRe_le c hccenter
    rw [hgRe c hccenter] at hle
    have hGammaCne : Complex.Gamma c ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (hball c hccenter)
    have hGammaC_le : ‖Complex.Gamma c‖ ≤ Real.Gamma c.re :=
      norm_Gamma_le_Gamma_re (hball c hccenter)
    rw [hcre] at hGammaC_le
    have hGammaC_le_max :
      Real.Gamma (1 + r) ≤ max (Real.Gamma (r + 1 / 2)) (Real.Gamma (r + 3 / 2)) := by
      refine
        Real.convexOn_Gamma.le_max_of_mem_Icc (Set.mem_Ioi.mpr (by linarith only [hr]))
          (Set.mem_Ioi.mpr (by linarith only [hr])) ?_
      constructor <;> linarith only []
    have hlt : Real.log ‖Complex.Gamma c‖ < Real.log Gbound := by
      apply Real.log_lt_log (norm_pos_iff.mpr hGammaCne)
      calc
        ‖Complex.Gamma c‖ ≤ Real.Gamma (1 + r) := hGammaC_le
        _ ≤ max (Real.Gamma (r + 1 / 2)) (Real.Gamma (r + 3 / 2)) := hGammaC_le_max
        _ < Gbound := by
          rw [hGbound_def]
          exact lt_add_of_pos_right _ (by norm_num only)
    rw [hgRe c hccenter] at hM_def
    linarith only [hlt, hM_def]
  set h : ℂ → ℂ := fun z => g (c + z) - g c with hh_def
  have hgc_shift_diffOn : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) (1 / 2 : ℝ)) := by
    intro z hz
    have hcz_mem : c + z ∈ Metric.ball c (1 / 2 : ℝ) := by
      simpa only [one_div, Metric.mem_ball, dist_self_add_left, dist_zero_right] using hz
    have : DifferentiableAt ℂ (fun z => g (c + z)) z :=
      ((hg' (c + z) hcz_mem).differentiableAt).comp z (((differentiableAt_id).const_add c))
    exact (this.sub_const (g c)).differentiableWithinAt
  have hh0 : h 0 = 0 := by simp only [hh_def, add_zero, sub_self]
  have hh_bound : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2 : ℝ), (h z).re ≤ M := by
    intro z hz
    have hcz_mem : c + z ∈ Metric.ball c (1 / 2 : ℝ) := by
      simpa only [one_div, Metric.mem_ball, dist_self_add_left, dist_zero_right] using hz
    have := hRe_le (c + z) hcz_mem
    simp only [hh_def, Complex.sub_re]
    linarith only [this, hM_def]
  have hBC : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2 : ℝ), ‖h z‖ ≤ 2 * M * ‖z‖ / ((1 / 2 : ℝ) - ‖z‖) := by
    intro z hz
    exact
      Complex.borelCaratheodory_zero hMpos hgc_shift_diffOn (fun w hw => hh_bound w hw)
        (by norm_num only) hz hh0
  set f : ℂ → ℂ := fun w => g w - g c with hf_def
  have hfh : ∀ w : ℂ, f w = h (w - c) := by
    intro w
    simp only [hf_def, hh_def, add_sub_cancel]
  have hf_diffOn : DifferentiableOn ℂ f (Metric.ball c (1 / 4 : ℝ)) := by
    intro w hw
    have hw' : w ∈ Metric.ball c (1 / 2 : ℝ) := by
      have hdist := Metric.mem_ball.mp hw
      exact Metric.mem_ball.mpr (lt_trans hdist (by norm_num only : (1 / 4 : ℝ) < 1 / 2))
    exact ((hg' w hw').differentiableAt.sub_const (g c)).differentiableWithinAt
  have hf_diffContOnCl : DiffContOnCl ℂ f (Metric.ball c (1 / 4 : ℝ)) := by
    constructor
    · exact hf_diffOn
    · have hDiffCl : DifferentiableOn ℂ f (closure (Metric.ball c (1 / 4 : ℝ))) := by
        intro w hw
        have hw' : w ∈ Metric.ball c (1 / 2 : ℝ) := by
          have hw2 := Metric.closure_ball_subset_closedBall hw
          have := Metric.mem_closedBall.mp hw2
          exact Metric.mem_ball.mpr (lt_of_le_of_lt this (by norm_num only : (1 / 4 : ℝ) < 1 / 2))
        exact ((hg' w hw').differentiableAt.sub_const (g c)).differentiableWithinAt
      exact hDiffCl.continuousOn
  have hsphere_bound : ∀ w ∈ Metric.sphere c (1 / 4 : ℝ), ‖f w‖ ≤ 2 * M := by
    intro w hw
    have hw_norm : ‖w - c‖ = 1 / 4 := by
      have := Metric.mem_sphere.mp hw
      rwa [Complex.dist_eq] at this
    have hw_mem : w - c ∈ Metric.ball (0 : ℂ) (1 / 2 : ℝ) := by
      rw [Metric.mem_ball, dist_zero_right, hw_norm]
      norm_num only
    have := hBC (w - c) hw_mem
    rw [hw_norm] at this
    rw [hfh w]
    calc
      ‖h (w - c)‖ ≤ 2 * M * (1 / 4 : ℝ) / ((1 / 2 : ℝ) - (1 / 4 : ℝ)) := this
      _ = 2 * M := by ring
  have hcauchy :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := f) (c := c) (R := (1 / 4 : ℝ))
      (C := 2 * M) 1 (by norm_num only) hf_diffContOnCl hsphere_bound
  simp only [iteratedDeriv_one] at hcauchy
  have hderivf : deriv f c = Complex.digamma c := by
    have hderivg : deriv g c = Complex.digamma c := (hg' c hccenter).deriv
    have : deriv f c = deriv g c := by
      simp only [hf_def]
      rw [deriv_sub_const]
    rw [this, hderivg]
  rw [hderivf] at hcauchy
  have hfactorial : (Nat.factorial 1 : ℝ) * (2 * M) / (1 / 4 : ℝ) ^ 1 = 8 * M := by
    simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one]
    ring
  rw [hfactorial] at hcauchy
  have hMeq : M = Real.log Gbound - Real.log ‖Complex.Gamma c‖ := by rw [hM_def, hgRe c hccenter]
  rw [hMeq] at hcauchy
  exact hcauchy

/-- The crude `O(t)` growth bound for `digamma` on the line `Re s = 1`, via a primitive of
`digamma` matching `log ‖Γ‖` in real part, the elementary bound on `Γ` on a strip, and
Borel-Carathéodory combined with the Cauchy estimate for derivatives. -/
theorem norm_digamma_one_add_mul_I_le (t : ℝ) :
    ‖Complex.digamma (1 + (t : ℂ) * Complex.I)‖ ≤
      8 * (Real.log (Real.sqrt Real.pi) - Real.log ‖Complex.Gamma (1 + (t : ℂ) * Complex.I)‖) := by
  set c : ℂ := 1 + (t : ℂ) * Complex.I with hc_def
  have hcre : c.re = 1 := by
    simp only [hc_def, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have hre_bound : ∀ w : ℂ, w ∈ Metric.ball c (1 / 2 : ℝ) → |w.re - 1| < 1 / 2 := by
    intro w hw
    have hd : ‖w - c‖ < 1 / 2 := by simpa only [Metric.mem_ball, Complex.dist_eq] using hw
    have hle := Complex.abs_re_le_norm (w - c)
    rw [Complex.sub_re, hcre] at hle
    exact lt_of_le_of_lt hle hd
  have hball : ∀ w ∈ Metric.ball c (1 / 2 : ℝ), 0 < w.re := by
    intro w hw
    have := (abs_lt.mp (hre_bound w hw)).1
    linarith only [this]
  obtain ⟨g, hg', hgRe⟩ :=
    exists_digamma_primitive_re_logGamma (by norm_num only : (0 : ℝ) < 1 / 2) hball
  have hRe_le : ∀ w ∈ Metric.ball c (1 / 2 : ℝ), (g w).re ≤ Real.log (Real.sqrt Real.pi) := by
    intro w hw
    have hwre_mem : w.re ∈ Set.Icc (1 / 2 : ℝ) (3 / 2 : ℝ) := by
      have := abs_lt.mp (hre_bound w hw)
      constructor <;> linarith only [this.1, this.2]
    have hwre_pos : 0 < w.re := lt_of_lt_of_le (by norm_num only : (0 : ℝ) < 1 / 2) hwre_mem.1
    rw [hgRe w hw]
    have h1 : ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := norm_Gamma_le_Gamma_re hwre_pos
    have h2 : Real.Gamma w.re ≤ Real.sqrt Real.pi := Gamma_le_sqrt_pi_of_mem_Icc hwre_mem
    exact
      Real.log_le_log (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hwre_pos)) (h1.trans h2)
  have hccenter : c ∈ Metric.ball c (1 / 2 : ℝ) := Metric.mem_ball_self (by norm_num only)
  set M : ℝ := Real.log (Real.sqrt Real.pi) - (g c).re with hM_def
  have hMpos : 0 < M := by
    have := hRe_le c hccenter
    rw [hgRe c hccenter] at this
    have hGammaCne : Complex.Gamma c ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (hball c hccenter)
    have hGammaC_le : ‖Complex.Gamma c‖ ≤ Real.Gamma c.re :=
      norm_Gamma_le_Gamma_re (hball c hccenter)
    rw [hcre, Real.Gamma_one] at hGammaC_le
    have hlt : Real.log ‖Complex.Gamma c‖ < Real.log (Real.sqrt Real.pi) := by
      apply Real.log_lt_log (norm_pos_iff.mpr hGammaCne)
      calc
        ‖Complex.Gamma c‖ ≤ 1 := hGammaC_le
        _ < Real.sqrt Real.pi := by
          rw [show (1 : ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]
          exact Real.sqrt_lt_sqrt (by norm_num only) (by nlinarith only [Real.pi_gt_three])
    rw [hgRe c hccenter] at hM_def
    rw [hM_def]
    exact sub_pos.mpr hlt
  set h : ℂ → ℂ := fun z => g (c + z) - g c with hh_def
  have hgc_shift_diffOn : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) (1 / 2 : ℝ)) := by
    intro z hz
    have hcz_mem : c + z ∈ Metric.ball c (1 / 2 : ℝ) := by
      simpa only [one_div, Metric.mem_ball, dist_self_add_left, dist_zero_right] using hz
    have : DifferentiableAt ℂ (fun z => g (c + z)) z :=
      ((hg' (c + z) hcz_mem).differentiableAt).comp z (((differentiableAt_id).const_add c))
    exact (this.sub_const (g c)).differentiableWithinAt
  have hh0 : h 0 = 0 := by simp only [hh_def, add_zero, sub_self]
  have hh_bound : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2 : ℝ), (h z).re ≤ M := by
    intro z hz
    have hcz_mem : c + z ∈ Metric.ball c (1 / 2 : ℝ) := by
      simpa only [one_div, Metric.mem_ball, dist_self_add_left, dist_zero_right] using hz
    have := hRe_le (c + z) hcz_mem
    simp only [hh_def, Complex.sub_re]
    exact sub_le_sub_right this (g c).re
  have hBC : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2 : ℝ), ‖h z‖ ≤ 2 * M * ‖z‖ / ((1 / 2 : ℝ) - ‖z‖) := by
    intro z hz
    exact
      Complex.borelCaratheodory_zero hMpos hgc_shift_diffOn (fun w hw => hh_bound w hw)
        (by norm_num only) hz hh0
  set f : ℂ → ℂ := fun w => g w - g c with hf_def
  have hfh : ∀ w : ℂ, f w = h (w - c) := by
    intro w
    simp only [hf_def, hh_def, add_sub_cancel]
  have hf_diffOn : DifferentiableOn ℂ f (Metric.ball c (1 / 4 : ℝ)) := by
    intro w hw
    have hw' : w ∈ Metric.ball c (1 / 2 : ℝ) := by
      have := Metric.mem_ball.mp hw
      exact Metric.mem_ball.mpr (lt_trans this (by norm_num only : (1 / 4 : ℝ) < 1 / 2))
    exact ((hg' w hw').differentiableAt.sub_const (g c)).differentiableWithinAt
  have hf_diffContOnCl : DiffContOnCl ℂ f (Metric.ball c (1 / 4 : ℝ)) := by
    constructor
    · exact hf_diffOn
    · have hDiffCl : DifferentiableOn ℂ f (closure (Metric.ball c (1 / 4 : ℝ))) := by
        intro w hw
        have hw' : w ∈ Metric.ball c (1 / 2 : ℝ) := by
          have hw2 := Metric.closure_ball_subset_closedBall hw
          have := Metric.mem_closedBall.mp hw2
          exact Metric.mem_ball.mpr (lt_of_le_of_lt this (by norm_num only : (1 / 4 : ℝ) < 1 / 2))
        exact ((hg' w hw').differentiableAt.sub_const (g c)).differentiableWithinAt
      exact hDiffCl.continuousOn
  have hsphere_bound : ∀ w ∈ Metric.sphere c (1 / 4 : ℝ), ‖f w‖ ≤ 2 * M := by
    intro w hw
    have hw_norm : ‖w - c‖ = 1 / 4 := by
      have := Metric.mem_sphere.mp hw
      rwa [Complex.dist_eq] at this
    have hw_mem : w - c ∈ Metric.ball (0 : ℂ) (1 / 2 : ℝ) := by
      rw [Metric.mem_ball, dist_zero_right, hw_norm]
      norm_num only
    have := hBC (w - c) hw_mem
    rw [hw_norm] at this
    rw [hfh w]
    calc
      ‖h (w - c)‖ ≤ 2 * M * (1 / 4 : ℝ) / ((1 / 2 : ℝ) - (1 / 4 : ℝ)) := this
      _ = 2 * M := by ring
  have hcauchy :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := f) (c := c) (R := (1 / 4 : ℝ))
      (C := 2 * M) 1 (by norm_num only) hf_diffContOnCl hsphere_bound
  simp only [iteratedDeriv_one] at hcauchy
  have hderivf : deriv f c = Complex.digamma c := by
    have hderivg : deriv g c = Complex.digamma c := (hg' c hccenter).deriv
    have : deriv f c = deriv g c := by
      simp only [hf_def]
      rw [deriv_sub_const]
    rw [this, hderivg]
  rw [hderivf] at hcauchy
  have hfactorial : (Nat.factorial 1 : ℝ) * (2 * M) / (1 / 4 : ℝ) ^ 1 = 8 * M := by
    simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one]
    ring
  rw [hfactorial] at hcauchy
  have hMeq : M = Real.log (Real.sqrt Real.pi) - Real.log ‖Complex.Gamma c‖ := by
    rw [hM_def, hgRe c hccenter]
  rw [hMeq] at hcauchy
  exact hcauchy

/-- Propagating the `Re s = 1` digamma bound to `Re s = 1 + n` via the recurrence
`digamma (s + 1) = digamma s + s⁻¹`: each of the `n` steps contributes at most `1` in norm,
since the shifted point has real part `≥ 1`. -/
theorem norm_digamma_one_sub_mul_I_add_nat_sub_le (t : ℝ) (n : ℕ) :
    ‖Complex.digamma ((1 - (t : ℂ) * Complex.I) + n) - Complex.digamma (1 - (t : ℂ) * Complex.I)‖ ≤
      n := by
  induction n with
  | zero => simp only [CharP.cast_eq_zero, add_zero, sub_self, norm_zero, Std.le_refl]
  | succ n ih =>
    set base : ℂ := 1 - (t : ℂ) * Complex.I with hbase_def
    have hbase_re : base.re = 1 := by
      simp only [hbase_def, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero]
    have hshift_re : (base + n).re = 1 + n := by rw [Complex.add_re, hbase_re, Complex.natCast_re]
    have hshift_ne : ∀ m : ℕ, base + (n : ℂ) ≠ -m := by
      intro m hm
      have hre := congrArg Complex.re hm
      rw [hshift_re, Complex.neg_re, Complex.natCast_re] at hre
      have hpos : (0 : ℝ) < 1 + (n : ℝ) :=
        add_pos_of_pos_of_nonneg (by norm_num only) (Nat.cast_nonneg n)
      have hnonpos : 1 + (n : ℝ) ≤ 0 := by
        calc
          1 + (n : ℝ) = -(m : ℝ) := hre
          _ ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg m)
      exact (not_lt_of_ge hnonpos hpos).elim
    have hrec := Complex.digamma_apply_add_one (base + n) hshift_ne
    have heq : base + ((n : ℕ) + 1 : ℕ) = (base + n) + 1 := by
      push_cast
      ring
    rw [heq, hrec]
    have hinv_le : ‖(base + (n : ℂ))⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      have hge : (1 : ℝ) ≤ ‖base + (n : ℂ)‖ := by
        calc
          (1 : ℝ) ≤ 1 + n := le_add_of_nonneg_right (Nat.cast_nonneg n)
          _ = (base + (n : ℂ)).re := hshift_re.symm
          _ ≤ ‖base + (n : ℂ)‖ := Complex.re_le_norm _
      rw [inv_le_one_iff₀]
      exact Or.inr hge
    calc
      ‖Complex.digamma (base + n) + (base + (n : ℂ))⁻¹ - Complex.digamma base‖ ≤
          ‖Complex.digamma (base + n) - Complex.digamma base‖ + ‖(base + (n : ℂ))⁻¹‖ :=
        by
        have := norm_add_le (Complex.digamma (base + n) - Complex.digamma base) ((base + (n : ℂ))⁻¹)
        calc
          ‖Complex.digamma (base + n) + (base + (n : ℂ))⁻¹ - Complex.digamma base‖ =
              ‖(Complex.digamma (base + n) - Complex.digamma base) + (base + (n : ℂ))⁻¹‖ :=
            by ring_nf
          _ ≤ _ := this
      _ ≤ (n : ℝ) + 1 := add_le_add ih hinv_le
      _ = ((n : ℕ) + 1 : ℕ) := by
        push_cast
        ring

/-- The `O(t)` digamma growth bound, propagated from `Re s = 1` to any fixed even positive
integer real part `2m+2`, as needed for the functional-equation composition (`s = 1 - z` with
`z = -(2m+1) + it`). -/
theorem norm_digamma_two_mul_add_two_sub_mul_I_le (m : ℕ) (t : ℝ) :
    ‖Complex.digamma ((2 * m + 2 : ℂ) - (t : ℂ) * Complex.I)‖ ≤
      8 * (Real.log (Real.sqrt Real.pi) - Real.log ‖Complex.Gamma (1 - (t : ℂ) * Complex.I)‖) +
        (2 * m + 1) := by
  have hbase :
    (1 - (t : ℂ) * Complex.I) + ((2 * m + 1 : ℕ) : ℂ) = (2 * m + 2 : ℂ) - (t : ℂ) * Complex.I := by
    push_cast
    ring
  have hprop := norm_digamma_one_sub_mul_I_add_nat_sub_le t (2 * m + 1)
  rw [hbase] at hprop
  have hone :
    ‖Complex.digamma (1 - (t : ℂ) * Complex.I)‖ ≤
      8 * (Real.log (Real.sqrt Real.pi) - Real.log ‖Complex.Gamma (1 - (t : ℂ) * Complex.I)‖) := by
    have hlem := norm_digamma_one_add_mul_I_le (-t)
    rw [show (1 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I = 1 - (t : ℂ) * Complex.I from by
        push_cast
        ring] at hlem
    exact hlem
  have hsplit :
    Complex.digamma ((2 * m + 2 : ℂ) - (t : ℂ) * Complex.I) =
      (Complex.digamma ((2 * m + 2 : ℂ) - (t : ℂ) * Complex.I) -
          Complex.digamma (1 - (t : ℂ) * Complex.I)) +
        Complex.digamma (1 - (t : ℂ) * Complex.I) := by
    ring
  calc
    ‖Complex.digamma ((2 * m + 2 : ℂ) - (t : ℂ) * Complex.I)‖ =
        ‖(Complex.digamma ((2 * m + 2 : ℂ) - (t : ℂ) * Complex.I) -
              Complex.digamma (1 - (t : ℂ) * Complex.I)) +
            Complex.digamma (1 - (t : ℂ) * Complex.I)‖ :=
      by rw [← hsplit]
    _ ≤
        ‖Complex.digamma ((2 * m + 2 : ℂ) - (t : ℂ) * Complex.I) -
              Complex.digamma (1 - (t : ℂ) * Complex.I)‖ +
          ‖Complex.digamma (1 - (t : ℂ) * Complex.I)‖ :=
      norm_add_le _ _
    _ ≤
        ((2 * m + 1 : ℕ) : ℝ) +
          8 * (Real.log (Real.sqrt Real.pi) - Real.log ‖Complex.Gamma (1 - (t : ℂ) * Complex.I)‖) :=
      add_le_add hprop hone
    _ =
        8 * (Real.log (Real.sqrt Real.pi) - Real.log ‖Complex.Gamma (1 - (t : ℂ) * Complex.I)‖) +
          (2 * m + 1) :=
      by
      push_cast
      ring

end PseudoPrime.AnalyticNumberTheory.Gamma
