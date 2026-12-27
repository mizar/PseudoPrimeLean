/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleGammaDerivative
public import Mathlib.Analysis.Calculus.SmoothSeries
public import PseudoPrime.AnalyticNumberTheory.DirichletL.GammaPrincipalEulerBudget

/-! # Second derivative and certified even Gamma correction -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- On the half-line above `1/2`, a shifted reciprocal square is bounded by
four times the reciprocal square of `n+1`. Compare the positive denominators
and square their reciprocals. This gives a summable uniform series majorant. -/
theorem inv_shift_sq_bound {u : ℝ} (hu : 1 / 2 < u) (n : ℕ) :
    (u + n)⁻¹ ^ 2 ≤ 4 * ((n : ℝ) + 1)⁻¹ ^ 2 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpos : (0 : ℝ) < u + n := by linarith only [hu, hn]
  have hsmall : (0 : ℝ) < ((n : ℝ) + 1) / 2 := half_pos (add_pos_of_nonneg_of_pos hn zero_lt_one)
  have hden : ((n : ℝ) + 1) / 2 ≤ u + n := by linarith only [hu, hn]
  have hi : (u + n)⁻¹ ≤ (((n : ℝ) + 1) / 2)⁻¹ := (inv_le_inv₀ hpos hsmall).mpr hden
  have hnon : 0 ≤ (u + n)⁻¹ := inv_nonneg.mpr hpos.le
  have hs := pow_le_pow_left₀ hnon hi 2
  rw [inv_div, div_eq_mul_inv] at hs
  nlinarith only [hs]

/-- On the real half-line above `1/2`, the normalized digamma reciprocal
series differentiates termwise to the reciprocal-square series. Uniform
summable control and convergence at one justify exchanging derivative and sum. -/
theorem hasDerivAt_digamma_series {u : ℝ} (hu : 1 / 2 < u) :
    HasDerivAt (fun x : ℝ ↦ ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (x + n))) (∑' n : ℕ, (u + n)⁻¹ ^ 2)
      u := by
  let U : Set ℝ := Set.Ioi (1 / 2)
  have hp : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have h :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by norm_num only : (1 : ℝ) < 2))
    simpa only [Nat.cast_add, Nat.cast_one, Real.rpow_two] using h
  have hg :
    ∀ n : ℕ,
      ∀ x ∈ U, HasDerivAt (fun t : ℝ ↦ 1 / ((n : ℝ) + 1) - 1 / (t + n)) ((x + n)⁻¹ ^ 2) x := by
    intro n x hx
    change (1 / 2 : ℝ) < x at hx
    have hx0 : 0 < x + (n : ℝ) := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith only [hx, hn]
    have h := ((hasDerivAt_id x).add_const (n : ℝ)).inv hx0.ne'
    have h' := (hasDerivAt_const x (1 / ((n : ℝ) + 1))).sub h
    convert h' using 1
    · funext t; simp only [Pi.sub_apply, Pi.inv_apply, id_eq, one_div]
    · simp only [inv_pow, one_div, neg_div, zero_sub, neg_neg, id_eq]
  have hb : ∀ n : ℕ, ∀ x ∈ U, ‖(x + n)⁻¹ ^ 2‖ ≤ 4 * (((n : ℝ) + 1) ^ 2)⁻¹ := by
    intro n x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← inv_pow]
    exact inv_shift_sq_bound hx n
  have hbase : Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) - 1 / ((1 : ℝ) + n))) := by
    simpa only [add_comm (1 : ℝ), sub_self] using (summable_zero : Summable (fun _ : ℕ ↦ (0 : ℝ)))
  have h1 : (1 : ℝ) ∈ U := by norm_num only [U, Set.mem_Ioi]
  exact
    hasDerivAt_tsum_of_isPreconnected (hp.mul_left 4) isOpen_Ioi (convex_Ioi (1 / 2)).isPreconnected
      hg hb h1 hbase hu

/-- On the half-line above `1/2`, twice the shifted reciprocal cube is at
most sixteen times the reciprocal square of `n+1`. Combine the square
majorant with the bound on one reciprocal. This controls the derivative of
the reciprocal-square series uniformly. -/
theorem inv_shift_cub_bound {u : ℝ} (hu : 1 / 2 < u) (n : ℕ) :
    2 * (u + n)⁻¹ ^ 3 ≤ 16 * ((n : ℝ) + 1)⁻¹ ^ 2 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpos : (0 : ℝ) < u + n := by linarith only [hu, hn]
  have hi : (u + n)⁻¹ ≤ 2 := by
    have h :=
      (inv_le_inv₀ hpos (by norm_num only : (0 : ℝ) < 1 / 2)).mpr
        (by linarith only [hu, hn] : (1 / 2 : ℝ) ≤ u + n)
    norm_num only [inv_div, one_div, inv_one, mul_one] at h
    exact h
  have hsq := inv_shift_sq_bound hu n
  have hs : 0 ≤ (u + n)⁻¹ ^ 2 := sq_nonneg _
  have hm := mul_le_mul_of_nonneg_left hi hs
  nlinarith only [hm, hsq]

/-- The real reciprocal-square series is differentiable above `1/2`, with
termwise derivative minus twice the reciprocal-cube series. A summable
uniform majorant permits differentiation and supplies the second digamma
series needed for the Gamma estimate. -/
theorem hasDerivAt_digamma_deriv_series {u : ℝ} (hu : 1 / 2 < u) :
    HasDerivAt (fun x : ℝ ↦ ∑' n : ℕ, (x + n)⁻¹ ^ 2) (∑' n : ℕ, -2 * (u + n)⁻¹ ^ 3) u := by
  let U : Set ℝ := Set.Ioi (1 / 2)
  have hp : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have h :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by norm_num only : (1 : ℝ) < 2))
    simpa only [Nat.cast_add, Nat.cast_one, Real.rpow_two] using h
  have hg : ∀ n : ℕ, ∀ x ∈ U, HasDerivAt (fun t : ℝ ↦ (t + n)⁻¹ ^ 2) (-2 * (x + n)⁻¹ ^ 3) x := by
    intro n x hx
    change (1 / 2 : ℝ) < x at hx
    have hx0 : 0 < x + (n : ℝ) := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith only [hx, hn]
    have h := (((hasDerivAt_id x).add_const (n : ℝ)).inv hx0.ne').pow 2
    convert h using 1
    · funext t; rfl
    · simp only [id_eq, one_div, neg_div, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.inv_apply,
        ← inv_pow]
      ring
  have hb : ∀ n : ℕ, ∀ x ∈ U, ‖-2 * (x + n)⁻¹ ^ 3‖ ≤ 16 * (((n : ℝ) + 1) ^ 2)⁻¹ := by
    intro n x hx
    change (1 / 2 : ℝ) < x at hx
    have hx0 : 0 ≤ (x + (n : ℝ))⁻¹ :=
      inv_nonneg.mpr
        (by
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith only [hx, hn])
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (by norm_num only : (-2 : ℝ) ≤ 0),
      abs_of_nonneg (pow_nonneg hx0 _), ← inv_pow]
    norm_num only [neg_neg]
    exact inv_shift_cub_bound hx n
  have hbase : Summable (fun n : ℕ ↦ ((1 : ℝ) + n)⁻¹ ^ 2) := by
    simpa only [← inv_pow, add_comm (1 : ℝ)] using hp
  have h1 : (1 : ℝ) ∈ U := by norm_num only [U, Set.mem_Ioi]
  exact
    hasDerivAt_tsum_of_isPreconnected (hp.mul_left 16) isOpen_Ioi
      (convex_Ioi (1 / 2)).isPreconnected hg hb h1 hbase hu

/-- Above `1/2`, real digamma is minus Euler''s constant plus the normalized
real reciprocal series. The complex series is absolutely convergent, so its
real part can be taken termwise. This connects the derivative series to the
actual Gamma logarithmic derivative. -/
theorem digammaReal_eq_series {u : ℝ} (hu : 1 / 2 < u) :
    digammaReal u =
      -Real.eulerMascheroniConstant + ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (u + n)) := by
  have hu0 : 0 < u := by linarith only [hu]
  have hs :=
    AnalyticNumberTheory.Gamma.summable_digammaResolvent (s := (u : ℂ))
      (by simpa only [Complex.ofReal_re] using hu0.le)
  have hd :=
    AnalyticNumberTheory.Gamma.digamma_eq_resolventSeries (s := (u : ℂ))
      (by simpa only [Complex.ofReal_re] using hu0)
  have h := congrArg Complex.re hd
  rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.re_tsum hs] at h
  unfold digammaReal
  rw [h]
  congr 1
  apply tsum_congr
  intro n
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.ofReal_re]

/-- Above `1/2`, real digamma has the reciprocal-square series as its
derivative. The exact reciprocal representation holds in a neighborhood,
where its termwise derivative has already been justified. -/
theorem digammaReal_hasDeriv {u : ℝ} (hu : 1 / 2 < u) :
    HasDerivAt digammaReal (∑' n : ℕ, (u + n)⁻¹ ^ 2) u := by
  have h := (hasDerivAt_digamma_series hu).const_add (-Real.eulerMascheroniConstant)
  have he :
    digammaReal =ᶠ[nhds u]
      (fun x : ℝ ↦
        -Real.eulerMascheroniConstant + ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (x + n))) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    exact digammaReal_eq_series hx
  exact h.congr_of_eventuallyEq he

/-- Above `1/2`, the derivative of real digamma has derivative minus twice
the reciprocal-cube series. The first derivative agrees locally with the
reciprocal-square series, whose termwise derivative is established above. -/
theorem digammaReal_second_series {u : ℝ} (hu : 1 / 2 < u) :
    HasDerivAt (deriv digammaReal) (∑' n : ℕ, -2 * (u + n)⁻¹ ^ 3) u := by
  have he : deriv digammaReal =ᶠ[nhds u] (fun x : ℝ ↦ ∑' n : ℕ, (x + n)⁻¹ ^ 2) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    exact (digammaReal_hasDeriv hx).deriv
  exact (hasDerivAt_digamma_deriv_series hu).congr_of_eventuallyEq he

/-- At 79/100, every finite prefix of the positive reciprocal cubes bounds
the negative second derivative from above after negation. Compare the prefix
with the summable series to obtain both numerical digamma estimates. -/
theorem refined_digamma_second_prefix (N : ℕ) :
    deriv (deriv digammaReal) (79 / 100) ≤
      -(∑ n ∈ Finset.range N, 2 * ((79 / 100 : ℝ) + n)⁻¹ ^ 3) := by
  have hu : (1 / 2 : ℝ) < 79 / 100 := by norm_num only
  have hp : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have h :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by norm_num only : (1 : ℝ) < 2))
    simpa only [Nat.cast_add, Nat.cast_one, Real.rpow_two] using h
  have hpos (n : ℕ) : 0 ≤ 2 * ((79 / 100 : ℝ) + n)⁻¹ ^ 3 :=
    mul_nonneg (by norm_num only)
      (pow_nonneg (inv_nonneg.mpr (add_nonneg (by norm_num only) (Nat.cast_nonneg n))) _)
  have hs : Summable (fun n : ℕ ↦ 2 * ((79 / 100 : ℝ) + n)⁻¹ ^ 3) := by
    apply (hp.mul_left 16).of_norm_bounded
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos n), ← inv_pow]
    exact inv_shift_cub_bound hu n
  have hsum := hs.sum_le_tsum (Finset.range N) (fun n _ ↦ hpos n)
  have hd := (digammaReal_second_series hu).deriv
  rw [show
      (fun n : ℕ ↦ -2 * ((79 / 100 : ℝ) + n)⁻¹ ^ 3) =
        (fun n : ℕ ↦ -(2 * ((79 / 100 : ℝ) + n)⁻¹ ^ 3))
      from funext (fun n ↦ by ring),
    tsum_neg] at hd
  rw [hd]
  exact neg_le_neg hsum

/-- For an even character and distance above `1/2`, the first derivative of
the shifted Gamma logarithmic derivative is one quarter of the derivative of
real digamma at the half-argument. The even Gamma formula holds locally and
the chain rule gives the scaling. -/
theorem gamma_even_deriv_identity {q : ℕ} {χ : DirichletCharacter ℂ q} (he : χ.Even) {u : ℝ}
    (hu : 1 / 2 < u) :
    deriv (fun v : ℝ ↦ (logDeriv χ.gammaFactor (((1 / 2 : ℝ) + v : ℝ) : ℂ)).re) u =
      deriv digammaReal (((1 / 2 : ℝ) + u) / 2) / 4 := by
  have hz : (1 / 2 : ℝ) < ((1 / 2 : ℝ) + u) / 2 := by linarith only [hu]
  have hd := (digammaReal_hasDeriv hz).deriv
  have hs :=
    (digammaReal_hasDeriv hz).comp u (((hasDerivAt_id u).const_add (1 / 2 : ℝ)).div_const 2)
  have ht := (hs.sub_const (Real.log Real.pi)).div_const 2
  simp only [Function.comp_def, id_eq] at ht
  have heq :
    (fun v : ℝ ↦ (logDeriv χ.gammaFactor (((1 / 2 : ℝ) + v : ℝ) : ℂ)).re) =ᶠ[nhds u]
      (fun v : ℝ ↦ (digammaReal (((1 / 2 : ℝ) + v) / 2) - Real.log Real.pi) / 2) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    change (1 / 2 : ℝ) < v at hv
    have hv0 : (0 : ℝ) < 1 / 2 + v := by linarith only [hv]
    exact AnalyticNumberTheory.DirichletL.re_gammaFactor_even he hv0
  rw [heq.deriv_eq, ht.deriv, hd]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
