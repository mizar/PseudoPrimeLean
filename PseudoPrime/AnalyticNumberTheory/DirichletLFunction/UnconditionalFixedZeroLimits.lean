/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.UnconditionalLogOriginRegularization
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Unconditional normalized zero-sum limits for a fixed character -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

/-- For a nonprincipal character and a positive real scale, the norm of each
logarithmic completed-zero term divided by the scale is its inverse-square
multiplicity mass times `x^(Re ρ-1)`. Analyticity makes multiplicities nonnegative.
This exposes pointwise decay without RH. -/
theorem norm_logZeroTerm_div_scale_eq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1)
    {x : ℝ} (hx : 0 < x) (ρ : ℂ) :
    ‖completedLogZeroTerm χ x ρ / (x : ℂ)‖ =
      x ^ (ρ.re - 1) *
        ((MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ) := by
  have hAn : AnalyticOnNhd ℂ χ.completedLFunction Set.univ := fun z _ ↦
    (χ.differentiable_completedLFunction hne).analyticAt z
  have hD : 0 ≤ (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) := by
    exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hAn ρ
  have hxnorm : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.le]
  rw [Real.rpow_sub hx, Real.rpow_one]
  simp only [completedLogZeroTerm, norm_div, norm_mul, norm_pow, Complex.norm_intCast,
    abs_of_nonneg hD, Complex.norm_cpow_eq_rpow_re_of_pos hx, hxnorm, Complex.normSq_eq_norm_sq]
  ring

/-- For every fixed nonprincipal character and zero parameter, the normalized
logarithmic zero term tends to zero. Terms of zero divisor vanish identically;
otherwise the unconditional zero-free right half-plane gives `Re ρ < 1`.
This is the pointwise input to dominated convergence. -/
theorem tendsto_logZeroTerm_div_scale {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1)
    (ρ : ℂ) :
    Filter.Tendsto (fun x : ℝ ↦ completedLogZeroTerm χ x ρ / (x : ℂ)) Filter.atTop (nhds 0) := by
  by_cases hD : MeromorphicOn.divisor χ.completedLFunction Set.univ ρ = 0
  · simpa only [completedLogZeroTerm, hD, Int.cast_zero, zero_mul, zero_div] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ ↦ (0 : ℂ)) Filter.atTop (nhds 0))
  · have hz := completed_zero_of_divisor_ne_zero hne hD
    have hre := completedLFunction_zero_re_lt_one hne hz
    have hr : Filter.Tendsto (fun x : ℝ ↦ x ^ (ρ.re - 1)) Filter.atTop (nhds 0) := by
      have h := tendsto_rpow_neg_atTop (sub_pos.mpr hre)
      simpa only [neg_sub] using h
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hm :=
      hr.mul_const ((MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ)
    have heq :
      (fun x : ℝ ↦ ‖completedLogZeroTerm χ x ρ / (x : ℂ)‖) =ᶠ[Filter.atTop]
        (fun x ↦
          x ^ (ρ.re - 1) *
            ((MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ)) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      exact norm_logZeroTerm_div_scale_eq hne hx ρ
    simpa only [zero_mul] using hm.congr' heq.symm

/-- For a nonprincipal character and scale at least one, every normalized
logarithmic zero term is bounded by its inverse-square divisor mass. Divide the
unconditional full-scale majorant by the positive scale. The majorant is independent
of the scale and is summable for primitive characters. -/
theorem norm_logZeroTerm_div_scale_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1)
    {x : ℝ} (hx : 1 ≤ x) (ρ : ℂ) :
    ‖completedLogZeroTerm χ x ρ / (x : ℂ)‖ ≤
      (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hxpos.le]
  apply (div_le_iff₀ hxpos).mpr
  exact (norm_logZeroTerm_le_unconditionally hne hx ρ).trans_eq (mul_comm _ _)

/-- At scale `x ≥ 1`, a strip gap of `η` up to height `T` makes the normalized
full zero sum at most `M * x^(-η) + R`. Here `M` bounds the total inverse-square
divisor mass and `R` bounds the mass strictly above height `T`. -/
theorem logZeroSum_div_scale_le_height {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {T η M R x : ℝ} (hx : 1 ≤ x)
    (hgap :
      ∀ ρ : ℂ,
        MeromorphicOn.divisor χ.completedLFunction Set.univ ρ ≠ 0 → |ρ.im| ≤ T → ρ.re ≤ 1 - η)
    (hM :
      (∑' ρ : ℂ, (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ) ≤
        M)
    (hR :
      (∑' ρ : ℂ,
          if T < |ρ.im| then
            (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ
          else 0) ≤
        R) :
    ‖(∑' ρ : ℂ, completedLogZeroTerm χ x ρ) / (x : ℂ)‖ ≤ M * x ^ (-η) + R := by
  let w (ρ : ℂ) := (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ
  let tail (ρ : ℂ) := if T < |ρ.im| then w ρ else 0
  let f (ρ : ℂ) := completedLogZeroTerm χ x ρ / (x : ℂ)
  have hfw (ρ : ℂ) : ‖f ρ‖ ≤ w ρ := norm_logZeroTerm_div_scale_le hne hx ρ
  have hw (ρ : ℂ) : 0 ≤ w ρ := (norm_nonneg _).trans (hfw ρ)
  have ht₀ (ρ : ℂ) : 0 ≤ tail ρ := by
    dsimp only [tail]
    split
    · exact hw ρ
    · exact le_rfl
  have hws : Summable w := summable_invNormSq_unconditional hq hp hne hinv
  have hts : Summable tail :=
    Summable.of_nonneg_of_le ht₀
      (fun ρ => by
        dsimp only [tail]
        split
        · exact le_rfl
        · exact hw ρ)
      hws
  have hfs : Summable (fun ρ => ‖f ρ‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hfw hws
  have hx₀ := zero_lt_one.trans_le hx
  have hbound (ρ : ℂ) : ‖f ρ‖ ≤ x ^ (-η) * w ρ + tail ρ := by
    by_cases hT : T < |ρ.im|
    · rw [show tail ρ = w ρ by exact ite_eq_left hT]
      exact (hfw ρ).trans (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hx₀.le _) (hw ρ)))
    · rw [show tail ρ = 0 by exact ite_eq_right hT, add_zero]
      by_cases hd : MeromorphicOn.divisor χ.completedLFunction Set.univ ρ = 0
      · simp only [f, w, completedLogZeroTerm, hd, Int.cast_zero, zero_mul, zero_div, norm_zero,
          mul_zero]
        exact le_rfl
      · change ‖completedLogZeroTerm χ x ρ / (x : ℂ)‖ ≤ _
        rw [norm_logZeroTerm_div_scale_eq hne hx₀]
        exact
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hgap ρ hd (le_of_not_gt hT)]))
            (hw ρ)
  rw [← tsum_div_const]
  calc
    ‖∑' ρ : ℂ, f ρ‖ ≤ ∑' ρ : ℂ, ‖f ρ‖ := norm_tsum_le_tsum_norm hfs
    _ ≤ ∑' ρ : ℂ, (x ^ (-η) * w ρ + tail ρ) := hfs.tsum_le_tsum hbound ((hws.mul_left _).add hts)
    _ = x ^ (-η) * (∑' ρ : ℂ, w ρ) + ∑' ρ : ℂ, tail ρ := by
      rw [Summable.tsum_add (hws.mul_left _) hts, tsum_mul_left]
    _ ≤ M * x ^ (-η) + R := by
      rw [mul_comm M]
      exact add_le_add (mul_le_mul_of_nonneg_left hM (Real.rpow_nonneg hx₀.le _)) hR

/-- For a fixed primitive nonprincipal character with nonprincipal inverse and
modulus at least two, the full logarithmic zero sum divided by the scale tends
to zero. Apply dominated convergence to the unconditional inverse-square mass.
This requires no quantitative zero-free region and no RH. -/
theorem tendsto_logZeroSum_div_scale {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) :
    Filter.Tendsto (fun x : ℝ ↦ (∑' ρ : ℂ, completedLogZeroTerm χ x ρ) / (x : ℂ)) Filter.atTop
      (nhds 0) := by
  have ht :=
    tendsto_tsum_of_dominated_convergence (summable_invNormSq_unconditional hq hp hne hinv)
      (fun ρ ↦ tendsto_logZeroTerm_div_scale hne ρ)
      (by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
        exact fun ρ ↦ norm_logZeroTerm_div_scale_le hne hx ρ)
  simpa only [tsum_zero, tsum_div_const] using ht

/-- For a fixed primitive nonprincipal character and its nonprincipal inverse,
the half-scale zero sum divided by the scale tends to zero. Subtract the normalized
full sums at `x` and `x/2`, retaining the factor one half. This transfers the
fixed-character decay to the half-scale formula. -/
theorem tendsto_logHalfZeroSum_div_scale {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) :
    Filter.Tendsto (fun x : ℝ ↦ (∑' ρ : ℂ, completedLogHalfZeroTerm χ x ρ) / (x : ℂ)) Filter.atTop
      (nhds 0) := by
  have hfull := tendsto_logZeroSum_div_scale hq hp hne hinv
  have htop : Filter.Tendsto (fun x : ℝ ↦ x / 2) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const (by norm_num only : (0 : ℝ) < 2) Filter.tendsto_id
  have hhalf := (hfull.comp htop).const_mul (1 / 2 : ℂ)
  have hlim := hfull.sub hhalf
  have heq :
    (fun x : ℝ ↦ (∑' ρ : ℂ, completedLogHalfZeroTerm χ x ρ) / (x : ℂ)) =ᶠ[Filter.atTop]
      (fun x ↦
        (∑' ρ : ℂ, completedLogZeroTerm χ x ρ) / (x : ℂ) -
          (1 / 2 : ℂ) * ((∑' ρ : ℂ, completedLogZeroTerm χ (x / 2) ρ) / ((x / 2 : ℝ) : ℂ))) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    rw [completedLogHalfTerm_tsum_sub hq hp hne hinv hx, sub_div, Complex.ofReal_div,
      Complex.ofReal_ofNat, div_div_eq_mul_div]
    ring
  simpa only [mul_zero, sub_zero] using hlim.congr' heq.symm

/-- Every fixed complex constant divided by a real scale tends to zero as the
scale tends to positive infinity. Transport the real inverse limit to the complex
numbers and multiply by the constant. This removes fixed genus corrections. -/
theorem tendsto_complex_const_div_scale (a : ℂ) :
    Filter.Tendsto (fun x : ℝ ↦ a / (x : ℂ)) Filter.atTop (nhds 0) := by
  have hi : Filter.Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹) Filter.atTop (nhds 0) := by
    have h := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp tendsto_inv_atTop_zero
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using h
  simpa only [mul_zero, div_eq_mul_inv] using hi.const_mul a

/-- For a fixed primitive nonprincipal character with nonprincipal inverse, the
regularized logarithmic zero sum divided by the scale tends to zero. Subtract the
fixed genus correction from the half-scale zero sum. This connects dominated
convergence to the origin-free arithmetic formula. -/
theorem tendsto_regularizedHalfZeroSum_scale {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) :
    Filter.Tendsto (fun x : ℝ ↦ (∑' ρ : ℂ, regularizedLogHalfZeroTerm χ x ρ) / (x : ℂ)) Filter.atTop
      (nhds 0) := by
  have hhalf := tendsto_logHalfZeroSum_div_scale hq hp hne hinv
  have hconst :=
    tendsto_complex_const_div_scale
      ((Real.log 2 : ℂ) * (logDeriv χ.completedLFunction 2 - logDeriv χ.completedLFunction 0))
  have hlim := hhalf.sub hconst
  have heq :
    (fun x : ℝ ↦ (∑' ρ : ℂ, regularizedLogHalfZeroTerm χ x ρ) / (x : ℂ)) =ᶠ[Filter.atTop]
      (fun x ↦
        (∑' ρ : ℂ, completedLogHalfZeroTerm χ x ρ) / (x : ℂ) -
          ((Real.log 2 : ℂ) * (logDeriv χ.completedLFunction 2 - logDeriv χ.completedLFunction 0)) /
            (x : ℂ)) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    rw [regularizedHalfTerm_tsum_eq hq hp hne hinv hx, sub_div]
  simpa only [sub_zero] using hlim.congr' heq.symm

/-- For `x ≥ 2` and `0 ≤ η ≤ 1`, bounds on the total and high-zero masses and
a gap up to height `T` give the stated half-scale bound. The contribution at
`x/2` has coefficient one half after normalization by `x`. -/
theorem logHalfZeroSum_div_scale_le_height {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {T η M R x : ℝ}
    (hx : 2 ≤ x) (hη : η ≤ 1) (hM₀ : 0 ≤ M)
    (hgap :
      ∀ ρ : ℂ,
        MeromorphicOn.divisor χ.completedLFunction Set.univ ρ ≠ 0 → |ρ.im| ≤ T → ρ.re ≤ 1 - η)
    (hM :
      (∑' ρ : ℂ, (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ) ≤
        M)
    (hR :
      (∑' ρ : ℂ,
          if T < |ρ.im| then
            (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ
          else 0) ≤
        R) :
    ‖(∑' ρ : ℂ, completedLogHalfZeroTerm χ x ρ) / (x : ℂ)‖ ≤
      2 * M * x ^ (-η) + (3 / 2 : ℝ) * R := by
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hx₂ : 1 ≤ x / 2 := by linarith only [hx]
  have hx₀ : 0 ≤ x := by linarith only [hx]
  have hfull := logZeroSum_div_scale_le_height hq hp hne hinv hx₁ hgap hM hR
  have hhalf := logZeroSum_div_scale_le_height hq hp hne hinv hx₂ hgap hM hR
  have he : (x / 2) ^ (-η) ≤ 2 * x ^ (-η) := by
    rw [show x / 2 = x * (1 / 2) by ring, Real.mul_rpow hx₀ (by norm_num only), one_div,
      Real.inv_rpow (by norm_num only : (0 : ℝ) ≤ 2)]
    rw [← Real.rpow_neg (by norm_num only : (0 : ℝ) ≤ 2), neg_neg]
    have h₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num only : (1 : ℝ) ≤ 2) hη
    rw [Real.rpow_one] at h₂
    rw [mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg hx₀ _)
  have hh := mul_le_mul_of_nonneg_left he hM₀
  rw [completedLogHalfTerm_tsum_sub hq hp hne hinv hx, sub_div]
  have hf (a : ℂ) : a / (x : ℂ) = (1 / 2 : ℂ) * (a / ((x / 2 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, div_div_eq_mul_div]
    ring
  rw [hf (∑' ρ : ℂ, completedLogZeroTerm χ (x / 2) ρ)]
  refine (norm_sub_le _ _).trans ?_
  have h₂ : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by rw [norm_div, norm_one, Complex.norm_ofNat]
  rw [norm_mul, h₂]
  linarith only [hfull, hhalf, hh]

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
