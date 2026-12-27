/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroCount100RH
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroCountGoodPhaseRH
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.BacklundEulerLog
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Height-100 zero count from a normalized phase bound -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Under RH, nonvanishing of zeta at `1/2 + 100i` excludes all zeros of
nonnegative real part at height 100. RH puts any such zero on the critical
line, where its real and imaginary parts determine the same point. -/
theorem good_height_100_of_center_ne (hRH : RiemannHypothesis)
    (hcenter : riemannZeta (((1 / 2 : ℝ) : ℂ) + ((100 : ℝ) : ℂ) * Complex.I) ≠ 0) :
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 ≤ ρ.re → ρ.im ≠ 100 := by
  intro ρ hz hre him
  have hxi := RiemannXi.xi_zero_of_zeta_zero_of_re_nonneg hz hre
  have hreal := RiemannXi.xi_zero_re_eq_half_of_riemannHypothesis hRH hxi
  have heq : ρ = (((1 / 2 : ℝ) : ℂ) + ((100 : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero] using hreal
    · simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero] using him
  exact hcenter (heq ▸ hz)

/-- Under RH, central nonvanishing and a continuous Euler-normalized zeta
phase bounded above by `π/2` at `1/2` imply that the two-sided zero count
through height 100 is at most 58. The phase is identified with the count
argument at the good height, and the finite count is rounded down. -/
theorem count_100_le_58_of_phase (hRH : RiemannHypothesis)
    (hcenter : riemannZeta (((1 / 2 : ℝ) : ℂ) + ((100 : ℝ) : ℂ) * Complex.I) ≠ 0) (φ : ℝ → ℝ)
    (hc : ContinuousOn φ (Set.Icc (-(1 / 2)) (3 / 2)))
    (hp :
      ∀ x : ℝ,
        x ∈ Set.Icc (-(1 / 2)) (3 / 2) →
          riemannZeta ((x : ℂ) + ((100 : ℝ) : ℂ) * Complex.I) =
            (‖riemannZeta ((x : ℂ) + ((100 : ℝ) : ℂ) * Complex.I)‖ : ℂ) *
              Complex.exp ((φ x : ℂ) * Complex.I))
    (hn : φ (3 / 2) = (backlundZetaLog (((3 / 2 : ℝ) : ℂ) + ((100 : ℝ) : ℂ) * Complex.I)).im)
    (hφ : φ (1 / 2) ≤ Real.pi / 2) : zeroCount 100 ≤ 58 := by
  have hgood := good_height_100_of_center_ne hRH hcenter
  have he := count_arg_eq_euler_phase hRH (show (100 : ℝ) ≤ 100 by norm_num only) hgood φ hc hp hn
  apply count_100_le_58_of_arg hRH
  nlinarith only [he, hφ, Real.pi_pos]

/-- A continuous phase with positive cosine cannot cross `π/2`. -/
private theorem phase_lt_of_cos_pos {a b : ℝ} (hab : a ≤ b) (φ : ℝ → ℝ)
    (hc : ContinuousOn φ (Set.Icc a b)) (hcos : ∀ x ∈ Set.Icc a b, 0 < Real.cos (φ x))
    (hb : φ b < Real.pi / 2) : φ a < Real.pi / 2 := by
  by_contra ha
  have hge : Real.pi / 2 ≤ φ a := le_of_not_gt ha
  have hm : Real.pi / 2 ∈ Set.Icc (φ b) (φ a) := ⟨hb.le, hge⟩
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc' hab hc hm
  have hz := hcos x hx
  rw [he, Real.cos_pi_div_two] at hz
  exact (lt_irrefl 0) hz

/-- The Euler normalization at `3/2 + 100i` lies below `π/2`. -/
private theorem phase_endpoint_lt (φ : ℝ → ℝ)
    (hn : φ (3 / 2) = (backlundZetaLog (((3 / 2 : ℝ) : ℂ) + ((100 : ℝ) : ℂ) * Complex.I)).im) :
    φ (3 / 2) < Real.pi / 2 := by
  have hlog :=
    Analysis.rationalLogIntervalCheck_sound
      (show Analysis.rationalLogIntervalCheck (14 / 5) 2 64 1 (11 / 10) = true from by
        decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div] at hlog
  have hn' : |φ (3 / 2)| ≤ Real.log (14 / 5) := by
    rw [hn]
    apply (Complex.abs_im_le_norm _).trans
    apply norm_backlundZetaLog_le_const
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact le_rfl
  have hb := (abs_le.mp hn').2
  linarith only [hb, hlog.2, Real.pi_gt_three]

/-- A polar representation of a complex number with positive real part has positive cosine. -/
private theorem phase_cos_pos (φ : ℝ → ℝ)
    (hp :
      ∀ x : ℝ,
        x ∈ Set.Icc (1 / 2) (3 / 2) →
          riemannZeta ((x : ℂ) + ((100 : ℝ) : ℂ) * Complex.I) =
            (‖riemannZeta ((x : ℂ) + ((100 : ℝ) : ℂ) * Complex.I)‖ : ℂ) *
              Complex.exp ((φ x : ℂ) * Complex.I))
    (hpos :
      ∀ x : ℝ,
        x ∈ Set.Icc (1 / 2) (3 / 2) →
          0 < (riemannZeta ((x : ℂ) + ((100 : ℝ) : ℂ) * Complex.I)).re) :
    ∀ x : ℝ, x ∈ Set.Icc (1 / 2) (3 / 2) → 0 < Real.cos (φ x) := by
  intro x hx
  have hr := congrArg Complex.re (hp x hx)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_mul, sub_zero, Real.exp_zero,
    one_mul] at hr
  have h := hpos x hx
  rw [hr] at h
  have hz : riemannZeta ((x : ℂ) + ((100 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    intro hz
    have hh := hpos x hx
    rw [hz, Complex.zero_re] at hh
    exact (lt_irrefl 0) hh
  exact (mul_pos_iff_of_pos_left (norm_pos_iff.mpr hz)).mp h

/-- Under RH, positivity of the real part of zeta on the horizontal segment from
`1/2 + 100i` to `3/2 + 100i` gives the two-sided zero count `N(100) ≤ 58`.
The Euler-normalized phase cannot cross `π/2`, so the count formula rounds down. -/
theorem count_100_le_58_of_positive_line (hRH : RiemannHypothesis)
    (hpos :
      ∀ x : ℝ,
        x ∈ Set.Icc (1 / 2) (3 / 2) →
          0 < (riemannZeta ((x : ℂ) + ((100 : ℝ) : ℂ) * Complex.I)).re) :
    zeroCount 100 ≤ 58 := by
  have hcenter : riemannZeta (((1 / 2 : ℝ) : ℂ) + ((100 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    intro hz
    have hh := hpos (1 / 2) ⟨le_rfl, by norm_num only⟩
    rw [hz, Complex.zero_re] at hh
    exact (lt_irrefl 0) hh
  have hgood := good_height_100_of_center_ne hRH hcenter
  obtain ⟨φ, hc, hp, hn, _⟩ :=
    exists_euler_phase_of_count hRH (show (100 : ℝ) ≤ 100 by norm_num only) hgood
  have hsubset : Set.Icc (1 / 2 : ℝ) (3 / 2) ⊆ Set.Icc (-(1 / 2)) (3 / 2) :=
    Set.Icc_subset_Icc (by norm_num only) le_rfl
  have hcos := phase_cos_pos φ (fun x hx => hp x (hsubset hx)) hpos
  have hφ :=
    phase_lt_of_cos_pos (show (1 / 2 : ℝ) ≤ 3 / 2 by norm_num only) φ (hc.mono hsubset) hcos
      (phase_endpoint_lt φ hn)
  exact count_100_le_58_of_phase hRH hcenter φ hc hp hn hφ.le

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
