/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.FixedLevelZeroDetection
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-! # Dirichlet L-function growth on the lines of real part zero and one -/

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

/-- Taking absolute values under the beta integral replaces both arguments by their real parts.
Positive real parts ensure convergence at both endpoints. -/
private theorem norm_betaIntegral_le_real {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    ‖Complex.betaIntegral u v‖ ≤ (Complex.betaIntegral u.re v.re).re := by
  have he :
    (∫ x in (0 : ℝ)..1, ‖(x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)‖) =
      ∫ x in (0 : ℝ)..1, ((x : ℂ) ^ ((u.re : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v.re : ℂ) - 1)).re := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro x hx
    have hx₀ : 0 < x := hx.1
    have hx₁ : 0 < 1 - x := sub_pos.mpr hx.2
    change ‖(x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)‖ = _
    have hbase : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one]
    have hexp (a : ℝ) : (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one]
    simp only [norm_mul, hbase, Complex.norm_cpow_eq_rpow_re_of_pos hx₀,
      Complex.norm_cpow_eq_rpow_re_of_pos hx₁, Complex.sub_re, Complex.one_re, hexp,
      ← Complex.ofReal_cpow hx₀.le, ← Complex.ofReal_cpow hx₁.le, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hi :=
    Complex.betaIntegral_convergent (u := (u.re : ℂ)) (v := (v.re : ℂ))
      (by simpa only [Complex.ofReal_re] using hu) (by simpa only [Complex.ofReal_re] using hv)
  unfold Complex.betaIntegral
  exact
    (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq
      (he.trans (Complex.reCLM.intervalIntegral_comp_comm hi))

/-- For a positive real increment, bound the gamma quotient by the quotient at the real part.
The beta identity cancels the gamma factor of the increment. -/
private theorem norm_Gamma_div_Gamma_add_le {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re)
    (hvreal : v.im = 0) :
    ‖Complex.Gamma u / Complex.Gamma (u + v)‖ ≤ Real.Gamma u.re / Real.Gamma (u.re + v.re) := by
  have he := Complex.Gamma_mul_Gamma_eq_betaIntegral hu hv
  have hreal :=
    Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (u.re : ℂ)) (t := (v.re : ℂ))
      (by simpa only [Complex.ofReal_re] using hu) (by simpa only [Complex.ofReal_re] using hv)
  have hsum : 0 < (u + v).re := by
    rw [Complex.add_re]; exact add_pos hu hv
  have hg := Complex.Gamma_ne_zero_of_re_pos hsum
  have hvr : (v.re : ℂ) = v := Complex.ext rfl (by simpa only [Complex.ofReal_im] using hvreal.symm)
  have hvg : 0 < Real.Gamma v.re := Real.Gamma_pos_of_pos hv
  have hrg : 0 < Real.Gamma (u.re + v.re) := Real.Gamma_pos_of_pos (add_pos hu hv)
  have hb :
    Complex.betaIntegral u v = (Complex.Gamma u / Complex.Gamma (u + v)) * Complex.Gamma v := by
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hg).mpr ((mul_comm _ _).trans he.symm)
  rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, ←
    Complex.ofReal_mul] at hreal
  have hbr := congrArg Complex.re hreal
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hbr
  have hbnd := norm_betaIntegral_le_real hu hv
  have hvg' : ‖Complex.Gamma v‖ = Real.Gamma v.re := by
    rw [← hvr, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re,
      abs_of_pos hvg]
  rw [hb, norm_mul, hvg'] at hbnd
  apply (le_div_iff₀ hrg).mpr
  apply (le_of_mul_le_mul_right ?_ hvg)
  calc
    (_ : ℝ) =
        Real.Gamma (u.re + v.re) * (‖Complex.Gamma u / Complex.Gamma (u + v)‖ * Real.Gamma v.re) :=
      by ring
    _ ≤ Real.Gamma (u.re + v.re) * (Complex.betaIntegral u.re v.re).re :=
      mul_le_mul_of_nonneg_left hbnd hrg.le
    _ = _ := hbr.symm

/-- A half-step gamma quotient on the closed right half-plane is bounded using one gamma
recurrence and the beta-integral bound at a positive real part. -/
private theorem norm_Gamma_add_half_div_Gamma_le {z : ℂ} (hz : 0 ≤ z.re) (hne : z ≠ 0) :
    ‖Complex.Gamma (z + 1 / 2) / Complex.Gamma z‖ ≤
      ‖z‖ * (Real.Gamma (z.re + 1 / 2) / Real.Gamma (z.re + 1)) := by
  have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hhalf : ((1 / 2 : ℂ)).re = 1 / 2 := by rw [← hcast, Complex.ofReal_re]
  have hhalf' : ((1 / 2 : ℂ)).im = 0 := by rw [← hcast, Complex.ofReal_im]
  have h :
    ‖Complex.Gamma (z + 1 / 2) / Complex.Gamma ((z + 1 / 2) + 1 / 2)‖ ≤
      Real.Gamma (z + 1 / 2).re / Real.Gamma ((z + 1 / 2).re + (1 / 2 : ℂ).re) :=
    norm_Gamma_div_Gamma_add_le
      (by
        rw [Complex.add_re, hhalf]; linarith only [hz])
      (by
        rw [hhalf]; norm_num only)
      hhalf'
  rw [show z + 1 / 2 + 1 / 2 = z + 1 by ring, Complex.add_re, hhalf,
    show z.re + 1 / 2 + 1 / 2 = z.re + 1 by ring] at h
  have he :
    Complex.Gamma (z + 1 / 2) / Complex.Gamma z =
      z * (Complex.Gamma (z + 1 / 2) / Complex.Gamma (z + 1)) := by
    rw [Complex.Gamma_add_one z hne, div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ hne]
  rw [he, norm_mul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

/-- The Deligne gamma quotient for a unit shift is bounded by the half-step gamma quotient.
At zero the totalized quotient vanishes. -/
private theorem norm_Gammaℝ_add_one_div_le {w : ℂ} (hw : 0 ≤ w.re) :
    ‖Complex.Gammaℝ (w + 1) / Complex.Gammaℝ w‖ ≤
      Real.pi ^ (-(1 / 2 : ℝ)) *
        (‖w‖ / 2 * (Real.Gamma (w.re / 2 + 1 / 2) / Real.Gamma (w.re / 2 + 1))) := by
  by_cases hw₀ : w = 0
  · subst w
    rw [show Complex.Gammaℝ 0 = 0 from
        Complex.Gammaℝ_eq_zero_iff.mpr ⟨0, by simp only [Nat.cast_zero, mul_zero, neg_zero]⟩,
      div_zero, norm_zero, zero_div, zero_mul, mul_zero]
  have hh : (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) := by
    rw [Complex.neg_re]
    exact Complex.div_ofNat_re 1 2 ▸ rfl
  have h :=
    norm_Gamma_add_half_div_Gamma_le (z := w / 2)
      (by
        rw [Complex.div_ofNat_re]; exact div_nonneg hw (by norm_num only))
      (div_ne_zero hw₀ (by norm_num only))
  rw [Complex.div_ofNat_re, show ‖w / 2‖ = ‖w‖ / 2 by rw [norm_div, Complex.norm_ofNat]] at h
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, mul_div_mul_comm, ←
    Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'),
    show -(w + 1) / 2 - -w / 2 = -(1 / 2) by ring, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, hh, add_div]
  exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg Real.pi_pos.le _)

/-- At real part one, split the L-value at any positive cutoff. The harmonic sum bounds the
finite part, and the explicit Abel estimate bounds the tail. -/
private theorem norm_lFunction_one_le_cutoff {q M : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) {s : ℂ} (hs : s.re = 1) (hM : 0 < M) :
    ‖χ.LFunction s‖ ≤ 1 + Real.log M + q * (M : ℝ)⁻¹ * (1 + ‖s‖) := by
  have hMᵣ : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have herr :=
    LogFreeDensity.norm_partial_sub_LFunction_le hq hne (M := M) (s := s)
      (by
        rw [hs]; exact zero_lt_one)
      hM
  rw [hs, div_one, Real.rpow_neg hMᵣ.le, Real.rpow_one] at herr
  let S := ∑ k ∈ Finset.Icc 1 M, χ k * (k : ℂ) ^ (-s)
  have hS : ‖S‖ ≤ 1 + Real.log M := by
    refine
      (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun k : ℕ ↦ (k : ℝ)⁻¹) fun k hk ↦ ?_).trans ?_)
    · have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hk₀,
        Complex.neg_re, hs, Real.rpow_neg hk₀.le, Real.rpow_one]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hk₀.le) (χ.norm_le_one _)
    · have hh := harmonic_le_one_add_log M
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using hh
  have he : S - (S - χ.LFunction s) = χ.LFunction s := sub_sub_cancel _ _
  rw [← he]
  exact (norm_sub_le _ _).trans (add_le_add hS herr)

/-- On the line of real part one, cut off at the ceiling of the modulus times one plus the
argument norm. The Abel tail is at most one and the remaining height dependence is logarithmic. -/
public theorem norm_lFunction_one_log_le {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) {s : ℂ} (hs : s.re = 1) :
    ‖χ.LFunction s‖ ≤ 2 + Real.log ((q : ℝ) * (2 + ‖s‖)) := by
  let X : ℝ := q * (1 + ‖s‖)
  let M := ⌈X⌉₊
  have hq₁ : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Nat.le_of_lt hq)
  have hX : 0 < X := mul_pos (zero_lt_one.trans_le hq₁) (by positivity)
  have hM : 0 < M := Nat.ceil_pos.mpr hX
  have hMᵣ : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMX : X ≤ (M : ℝ) := Nat.le_ceil _
  have hX' : (M : ℝ) ≤ q * (2 + ‖s‖) :=
    (Nat.ceil_lt_add_one hX.le).le.trans
      (by
        dsimp only [X]
        nlinarith only [hq₁])
  have ht : (q : ℝ) * (M : ℝ)⁻¹ * (1 + ‖s‖) ≤ 1 := by
    calc
      _ = X / M := by
        dsimp only [X]; rw [div_eq_mul_inv]; ring
      _ ≤ 1 := (div_le_iff₀ hMᵣ).mpr (by simpa only [one_mul] using hMX)
  exact
    (norm_lFunction_one_le_cutoff hq hne hs hM).trans
      (by linarith only [Real.log_le_log hMᵣ hX', ht])

/-- At real part one, truncate the L-series of a nonprincipal character at its modulus.
The finite sum is bounded by the harmonic sum and the Abel tail by one plus the argument norm. -/
public theorem norm_lFunction_one_le {q : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) {s : ℂ} (hs : s.re = 1) : ‖χ.LFunction s‖ ≤ 2 + Real.log q + ‖s‖ := by
  have hq₀ : 0 < q := Nat.zero_lt_one.trans hq
  have h := norm_lFunction_one_le_cutoff hq hne hs hq₀
  rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq₀.ne'), one_mul] at h
  exact h.trans_eq (by ring)

/-- On the imaginary axis, the primitive functional equation gives the L-value norm as the
square root of the modulus times the gamma ratio and the dual L-value norm. -/
private theorem norm_primitive_lFunction_zero_eq {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) {s : ℂ} (hs : s.re = 0) :
    ‖χ.LFunction s‖ =
      (q : ℝ) ^ (1 / 2 : ℝ) *
        (‖χ⁻¹.gammaFactor (1 - s) / χ.gammaFactor s‖ * ‖χ⁻¹.LFunction (1 - s)‖) := by
  have h₁ : (1 - s).re = 1 := by rw [Complex.sub_re, Complex.one_re, hs, sub_zero]
  have hg : χ⁻¹.gammaFactor (1 - s) ≠ 0 := by
    rcases (χ⁻¹).even_or_odd with he | ho
    · rw [he.gammaFactor_def]
      exact
        Complex.Gammaℝ_ne_zero_of_re_pos
          (by
            rw [h₁]; exact zero_lt_one)
    · rw [ho.gammaFactor_def]
      exact
        Complex.Gammaℝ_ne_zero_of_re_pos
          (by
            rw [Complex.add_re, h₁, Complex.one_re]
            exact add_pos zero_lt_one zero_lt_one)
  have hdual := (χ⁻¹).LFunction_eq_completed_div_gammaFactor (1 - s) (Or.inr hq.ne')
  have hdual' :
    χ⁻¹.completedLFunction (1 - s) = χ⁻¹.LFunction (1 - s) * χ⁻¹.gammaFactor (1 - s) := by
    rw [hdual, div_mul_cancel₀ _ hg]
  have he := hp.completedLFunction_one_sub (1 - s)
  rw [show (1 : ℂ) - (1 - s) = s by ring, show (1 : ℂ) - s - 1 / 2 = 1 / 2 - s by ring,
    hdual'] at he
  have hpow : ‖(q : ℂ) ^ ((1 : ℂ) / 2 - s)‖ = (q : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos (Nat.zero_lt_one.trans hq), Complex.sub_re, hs, sub_zero,
      Complex.div_ofNat_re, Complex.one_re]
  rw [χ.LFunction_eq_completed_div_gammaFactor s (Or.inr hq.ne'), he, norm_div, norm_mul, norm_mul,
    norm_mul, DirichletCharacter.norm_rootNumber hp, mul_one, hpow, norm_div]
  ring

/-- The sum of the real gamma quotients for the two character parities, multiplied by the
Deligne gamma normalization. It bounds the coefficient of linear growth of the gamma ratio. -/
@[expose]
public noncomputable def boundaryGammaConstant : ℝ :=
  Real.pi ^ (-(1 / 2 : ℝ)) *
    (Real.Gamma (1 / 2) / Real.Gamma 1 + Real.Gamma 1 / Real.Gamma (1 / 2 + 1))

/-- In both parities on the imaginary axis, the gamma ratio grows at most linearly in the
argument norm. Conjugation brings the numerator to the same ordinate as the denominator. -/
private theorem norm_gammaFactor_ratio_zero_le {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : s.re = 0) :
    ‖χ⁻¹.gammaFactor (1 - s) / χ.gammaFactor s‖ ≤ boundaryGammaConstant * (1 + ‖s‖) := by
  unfold boundaryGammaConstant
  have he : 1 - s = (starRingEnd ℂ) (s + 1) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re, Complex.add_re, hs, zero_add,
        sub_zero]
    · simp only [Complex.sub_im, Complex.one_im, Complex.conj_im, Complex.add_im, add_zero,
        zero_sub]
  have hA : 0 ≤ Real.Gamma (1 / 2) / Real.Gamma 1 :=
    div_nonneg (Real.Gamma_pos_of_pos (by norm_num only)).le (Real.Gamma_pos_of_pos zero_lt_one).le
  have hB : 0 ≤ Real.Gamma 1 / Real.Gamma (1 / 2 + 1) :=
    div_nonneg (Real.Gamma_pos_of_pos zero_lt_one).le (Real.Gamma_pos_of_pos (by norm_num only)).le
  have hc := Real.rpow_nonneg Real.pi_pos.le (-(1 / 2 : ℝ))
  have hb (w : ℂ) (hw : ‖w‖ ≤ 1 + ‖s‖) : ‖w‖ / 2 ≤ 1 + ‖s‖ := by linarith only [hw, norm_nonneg w]
  rcases χ.even_or_odd with h | h
  · have hi : χ⁻¹.Even := by
      change χ⁻¹ (-1) = 1
      rw [MulChar.inv_apply_eq_inv', show χ (-1) = 1 from h, inv_one]
    rw [h.gammaFactor_def, hi.gammaFactor_def, he, Complex.Gammaℝ_conj, norm_div, Complex.norm_conj,
      ← norm_div]
    have hg := norm_Gammaℝ_add_one_div_le (w := s) (by rw [hs])
    rw [hs, zero_div, zero_add, zero_add] at hg
    refine hg.trans ?_
    refine
      (mul_le_mul_of_nonneg_left
            (mul_le_mul (hb s (le_add_of_nonneg_left zero_le_one)) (le_add_of_nonneg_right hB) hA
              (by positivity))
            hc).trans_eq
        ?_
    ring
  · have hi : χ⁻¹.Odd := by
      change χ⁻¹ (-1) = -1
      rw [MulChar.inv_apply_eq_inv', show χ (-1) = -1 from h, inv_neg_one]
    rw [h.gammaFactor_def, hi.gammaFactor_def, he, ← map_one (starRingEnd ℂ), ← map_add,
      Complex.Gammaℝ_conj, norm_div, Complex.norm_conj, ← norm_div, map_one]
    have hs' : (s + 1).re = 1 := by rw [Complex.add_re, hs, Complex.one_re, zero_add]
    have hg :=
      norm_Gammaℝ_add_one_div_le (w := s + 1)
        (by
          rw [hs']; exact zero_le_one)
    rw [hs', add_halves] at hg
    refine hg.trans ?_
    refine
      (mul_le_mul_of_nonneg_left
            (mul_le_mul (hb (s + 1) (by simpa only [norm_one, add_comm] using norm_add_le s 1))
              (le_add_of_nonneg_left hA) hB (by positivity))
            hc).trans_eq
        ?_
    ring

/-- For a primitive nonprincipal character, bound the imaginary-axis L-value by the square
root of the modulus times its gamma-ratio bound and the logarithmic bound on the dual line. -/
public theorem norm_primitive_lFunction_zero_le {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hne : χ ≠ 1) {s : ℂ} (hs : s.re = 0) :
    ‖χ.LFunction s‖ ≤
      (q : ℝ) ^ (1 / 2 : ℝ) * (boundaryGammaConstant * (1 + ‖s‖) * (3 + Real.log q + ‖s‖)) := by
  rw [norm_primitive_lFunction_zero_eq hq hp hs]
  have hs' : (1 - s).re = 1 := by rw [Complex.sub_re, Complex.one_re, hs, sub_zero]
  have h := norm_lFunction_one_le hq (fun he ↦ hne (inv_eq_one.mp he)) hs'
  have hn : ‖1 - s‖ ≤ 1 + ‖s‖ := by simpa only [norm_one] using norm_sub_le (1 : ℂ) s
  have hh : ‖χ⁻¹.LFunction (1 - s)‖ ≤ 3 + Real.log q + ‖s‖ :=
    h.trans ((add_le_add le_rfl hn).trans_eq (by ring))
  have hg := norm_gammaFactor_ratio_zero_le χ hs
  exact
    mul_le_mul_of_nonneg_left (mul_le_mul hg hh (norm_nonneg _) ((norm_nonneg _).trans hg))
      (Real.rpow_nonneg (Nat.cast_nonneg q) _)

/-- Bound an imaginary-axis L-value using the primitive functional equation and logarithmic
growth on the dual line. The gamma quotient accounts for the linear height factor. -/
public theorem norm_primitive_lFunction_zero_log_le {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hne : χ ≠ 1) {s : ℂ} (hs : s.re = 0) :
    ‖χ.LFunction s‖ ≤
      (q : ℝ) ^ (1 / 2 : ℝ) *
        (boundaryGammaConstant * (1 + ‖s‖) * (2 + Real.log ((q : ℝ) * (3 + ‖s‖)))) := by
  rw [norm_primitive_lFunction_zero_eq hq hp hs]
  have hs' : (1 - s).re = 1 := by rw [Complex.sub_re, Complex.one_re, hs, sub_zero]
  have h := norm_lFunction_one_log_le hq (fun he ↦ hne (inv_eq_one.mp he)) hs'
  have hn : ‖1 - s‖ ≤ 1 + ‖s‖ := by simpa only [norm_one] using norm_sub_le (1 : ℂ) s
  have hq₀ : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_one.trans hq)
  have hpos : 0 < (q : ℝ) * (2 + ‖1 - s‖) := mul_pos hq₀ (by positivity)
  have hle : (q : ℝ) * (2 + ‖1 - s‖) ≤ (q : ℝ) * (3 + ‖s‖) :=
    mul_le_mul_of_nonneg_left (by linarith only [hn]) hq₀.le
  have hh := h.trans (add_le_add le_rfl (Real.log_le_log hpos hle))
  have hg := norm_gammaFactor_ratio_zero_le χ hs
  exact
    mul_le_mul_of_nonneg_left (mul_le_mul hg hh (norm_nonneg _) ((norm_nonneg _).trans hg))
      (Real.rpow_nonneg hq₀.le _)

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
