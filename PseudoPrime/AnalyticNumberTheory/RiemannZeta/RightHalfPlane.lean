/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/
module

public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Analysis.PSeries

/-! # Absolute convergence and real majorants to the right of one -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/--
Inputs: a sufficiently small positive real number `x`.
Claim: The norm of `ζ(1+x) - 1/x` is bounded by a constant independent of `x`.
Proof: Use local boundedness near `s = 1` of `ζ(s) - 1/(s-1)` and place `s = 1+x` in that
neighborhood.
Role: estimates the pole term when bounding Dirichlet series with real part near `1`.
-/
theorem exists_zetaPole_bound :
    ∃ C ε : ℝ,
      0 ≤ C ∧
        0 < ε ∧
        ε ≤ 1 ∧
        ∀ x : ℝ, 0 < x → x < ε → ‖riemannZeta (1 + (x : ℂ)) - 1 / ((1 + (x : ℂ)) - 1)‖ ≤ C := by
  have hO := isBigO_riemannZeta_sub_one_div (F := ℂ)
  obtain ⟨c, hc⟩ := hO.bound
  have hc' := hc.mono (fun s hs => by simpa only [norm_one, mul_one] using hs)
  obtain ⟨ε₀, hε₀pos, hbound⟩ := Metric.eventually_nhds_iff.mp hc'
  let C : ℝ := max c 0
  let ε : ℝ := min ε₀ 1
  refine ⟨C, ε, ?_, ?_, min_le_right _ _, ?_⟩
  · exact le_max_right c 0
  · exact lt_min hε₀pos zero_lt_one
  intro x hxpos hxlt
  have hdist : dist (1 + (x : ℂ)) (1 : ℂ) < ε₀ := by
    rw [dist_eq_norm]
    have hsub : (1 + (x : ℂ)) - 1 = (x : ℂ) := by ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxpos]
    exact lt_of_lt_of_le hxlt (min_le_left _ _)
  have hb := hbound hdist
  change ‖riemannZeta (1 + (x : ℂ)) - 1 / ((1 + (x : ℂ)) - 1)‖ ≤ c at hb
  dsimp only [C]
  exact le_trans hb (le_max_left c 0)

/-- For σ > 1 the norm of zeta on the real axis is the sum of the real Dirichlet
series. Cast the nonnegative terms to the complex numbers before taking the norm.
This identity transfers real series estimates to all characters. -/
private theorem zeta_real_series {σ : ℝ} (hσ : 1 < σ) :
    ‖riemannZeta (σ : ℂ)‖ = ∑' n : ℕ, 1 / (n : ℝ) ^ σ := by
  have h : riemannZeta (σ : ℂ) = ((∑' n : ℕ, 1 / (n : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by exact hσ), Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg n),
      Complex.ofReal_natCast]
  rw [h, Complex.norm_real, Real.norm_eq_abs]
  exact
    abs_of_nonneg (tsum_nonneg fun n ↦ one_div_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _))

/-- For Re(s) > 1, a Dirichlet series whose positive-index coefficients have norm
at most one is bounded by the real zeta value. Compare term norms, using the
zero-index convention separately. This covers zeta and all Dirichlet characters. -/
theorem norm_LSeries_le_zeta {f : ℕ → ℂ} {s : ℂ} (hf : ∀ n, n ≠ 0 → ‖f n‖ ≤ 1) (hs : 1 < s.re) :
    ‖LSeries f s‖ ≤ ‖riemannZeta (s.re : ℂ)‖ := by
  have hn := summable_norm_iff.mpr (LSeriesSummable_of_bounded_of_one_lt_re hf hs)
  rw [zeta_real_series hs]
  refine
    (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum ?_ (Real.summable_one_div_nat_rpow.mpr hs))
  intro n
  by_cases h : n = 0
  · rw [LSeries.term_def, ite_eq_left h, norm_zero]
    exact one_div_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [LSeries.term_of_ne_zero h, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  exact div_le_div_of_nonneg_right (hf n h) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/--
Inputs: a real part `σ > 1` and any real height `t`.
Claim: `‖ζ(σ+it)‖ ≤ ‖ζ(σ)‖`.
Proof: specialize the series comparison to constant coefficients equal to one.
Role: transfers the real-axis pole estimate to a height-uniform bound in the half-plane
`Re(s) > 1`.
-/
theorem zeta_vertical_norm_le {σ t : ℝ} (hσ : 1 < σ) :
    ‖riemannZeta ((σ : ℂ) + t * Complex.I)‖ ≤ ‖riemannZeta (σ : ℂ)‖ := by
  let s : ℂ := (σ : ℂ) + t * Complex.I
  have he : s.re = σ := by
    simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero]
  have hs := hσ.trans_eq he.symm
  rw [← LSeries_one_eq_riemannZeta hs]
  exact (norm_LSeries_le_zeta (fun _ _ ↦ (norm_one : ‖(1 : ℂ)‖ = 1).le) hs).trans_eq (by rw [he])

/-- For real σ > 1 the real zeta norm is at most σ/(σ-1). The nonnegative
remainder in the sum-integral comparison gives the bound with no neighborhood
cutoff. It controls both auxiliary factors in the three-factor inequality. -/
theorem zeta_real_norm_le {σ : ℝ} (hσ : 1 < σ) : ‖riemannZeta (σ : ℂ)‖ ≤ σ / (σ - 1) := by
  have hs := zero_lt_one.trans hσ
  have hrem : 0 ≤ ZetaAsymptotics.termTSum σ :=
    tsum_nonneg (fun n ↦ ZetaAsymptotics.term_nonneg (n + 1) σ)
  rw [zeta_real_series hσ, (Real.summable_one_div_nat_rpow.mpr hσ).tsum_eq_zero_add]
  simp only [Nat.cast_zero, Real.zero_rpow hs.ne', div_zero, zero_add, Nat.cast_add, Nat.cast_one]
  rw [show σ / (σ - 1) = 1 + 1 / (σ - 1) by
      exact
        (div_eq_iff (sub_pos.mpr hσ).ne').mpr
          (by rw [add_mul, div_mul_cancel₀ _ (sub_pos.mpr hσ).ne', one_mul, sub_add_cancel])]
  linarith only [ZetaAsymptotics.zeta_limit_aux1 hσ, mul_nonneg hs.le hrem]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
