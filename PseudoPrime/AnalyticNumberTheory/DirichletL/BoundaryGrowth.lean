/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.FixedLevelZeroDetection
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.PhragmenLindelof
import PseudoPrime.AnalyticNumberTheory.DirichletL.Growth
import PseudoPrime.Analysis.GammaCriticalLine

/-! # Dirichlet L-function growth on the lines of real part zero and one -/

namespace PseudoPrime.AnalyticNumberTheory.DirichletL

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
  have hX : 0 < X :=
    mul_pos (zero_lt_one.trans_le hq₁) (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg s))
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
  have hscale := add_nonneg zero_le_one (norm_nonneg s)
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
              hscale)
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
              (le_add_of_nonneg_left hA) hB hscale)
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
  have hpos : 0 < (q : ℝ) * (2 + ‖1 - s‖) :=
    mul_pos hq₀ (add_pos_of_pos_of_nonneg zero_lt_two (norm_nonneg _))
  have hle : (q : ℝ) * (2 + ‖1 - s‖) ≤ (q : ℝ) * (3 + ‖s‖) :=
    mul_le_mul_of_nonneg_left (by linarith only [hn]) hq₀.le
  have hh := h.trans (add_le_add le_rfl (Real.log_le_log hpos hle))
  have hg := norm_gammaFactor_ratio_zero_le χ hs
  exact
    mul_le_mul_of_nonneg_left (mul_le_mul hg hh (norm_nonneg _) ((norm_nonneg _).trans hg))
      (Real.rpow_nonneg hq₀.le _)

/-- Euler reflection on the imaginary axis gives the product of the squared
Gamma norm, the absolute height, and the absolute hyperbolic sine. -/
private theorem norm_Gamma_imaginary_product {t : ℝ} (ht : t ≠ 0) :
    ‖Complex.Gamma (Complex.I * t)‖ ^ 2 * (|t| * |Real.sinh (Real.pi * t)|) = Real.pi := by
  let u : ℂ := Complex.I * t
  have hu : u ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht)
  have hc : (starRingEnd ℂ) u = -u := by
    simp only [u, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have hs : Complex.sin ((Real.pi : ℂ) * u) = (Real.sinh (Real.pi * t) : ℂ) * Complex.I := by
    rw [show (Real.pi : ℂ) * u = ((Real.pi * t : ℝ) : ℂ) * Complex.I by
        simp only [u, Complex.ofReal_mul]; ring,
      Complex.sin_mul_I, ← Complex.ofReal_sinh]
  have hs₀ : |Real.sinh (Real.pi * t)| ≠ 0 :=
    abs_ne_zero.mpr (Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_pos.ne' ht))
  have hr := congrArg norm (Complex.Gamma_mul_Gamma_one_sub u)
  rw [sub_eq_add_neg, add_comm 1, Complex.Gamma_add_one _ (neg_ne_zero.mpr hu), ← hc,
    Complex.Gamma_conj, hs] at hr
  simp only [norm_mul, norm_div, Complex.norm_conj, Complex.norm_I, mul_one, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, u] at hr
  change ‖Complex.Gamma u‖ ^ 2 * (|t| * |Real.sinh (Real.pi * t)|) = _
  rw [show
      ‖Complex.Gamma u‖ ^ 2 * (|t| * |Real.sinh (Real.pi * t)|) =
        ‖Complex.Gamma u‖ * (|t| * ‖Complex.Gamma u‖) * |Real.sinh (Real.pi * t)|
      by ring,
    hr, div_mul_cancel₀ _ hs₀]

/-- The squared even-parity half-step Gamma quotient is at most the absolute
height. Reflection compares the hyperbolic sine with the hyperbolic cosine. -/
private theorem norm_Gamma_even_halfstep_sq_le (t : ℝ) :
    ‖Complex.Gamma (1 / 2 + Complex.I * t) / Complex.Gamma (Complex.I * t)‖ ^ 2 ≤ |t| := by
  by_cases ht : t = 0
  · norm_num only [ht, Complex.ofReal_zero, mul_zero, Complex.Gamma_zero, div_zero, norm_zero,
      abs_zero]
  have h := norm_Gamma_imaginary_product ht
  have hcosh := Real.cosh_pos (Real.pi * t)
  have hcomp : |Real.sinh (Real.pi * t)| ≤ Real.cosh (Real.pi * t) := by
    nlinarith only [Real.cosh_sq_sub_sinh_sq (Real.pi * t), sq_abs (Real.sinh (Real.pi * t)),
      sq_nonneg (Real.cosh (Real.pi * t) - |Real.sinh (Real.pi * t)|), hcosh.le,
      abs_nonneg (Real.sinh (Real.pi * t))]
  have hg : Complex.Gamma (Complex.I * t) ≠ 0 := by
    intro he
    rw [he, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at h
    exact Real.pi_pos.ne' h.symm
  rw [norm_div, div_pow, Analysis.norm_Gamma_half_add_I_sq]
  apply (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hg) _)).mpr
  apply (div_le_iff₀ hcosh).mpr
  calc
    Real.pi = ‖Complex.Gamma (Complex.I * t)‖ ^ 2 * (|t| * |Real.sinh (Real.pi * t)|) := h.symm
    _ ≤ ‖Complex.Gamma (Complex.I * t)‖ ^ 2 * (|t| * Real.cosh (Real.pi * t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomp (abs_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

/-- The squared odd-parity half-step Gamma quotient is at most one plus the
absolute height. The linear estimate follows from the reflection identities
and the inequality `x ≤ sinh x` for nonnegative `x`. -/
private theorem norm_Gamma_odd_halfstep_sq_le (t : ℝ) :
    ‖Complex.Gamma (1 + Complex.I * t) / Complex.Gamma (1 / 2 + Complex.I * t)‖ ^ 2 ≤ 1 + |t| := by
  have hcosh := Real.cosh_pos (Real.pi * t)
  rw [norm_div, div_pow, Analysis.norm_Gamma_half_add_I_sq]
  apply (div_le_iff₀ (div_pos Real.pi_pos hcosh)).mpr
  by_cases ht : t = 0
  · simp only [ht, Complex.ofReal_zero, mul_zero, add_zero, Complex.Gamma_one, norm_one, one_pow,
      abs_zero, Real.cosh_zero, div_one, one_mul]
    exact (by norm_num only : (1 : ℝ) ≤ 3).trans Real.pi_gt_three.le
  let v := Complex.I * (t : ℂ)
  let X := Real.pi * |t|
  have hX : 0 ≤ X := mul_nonneg Real.pi_pos.le (abs_nonneg t)
  have hXs : 0 < Real.sinh X := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos (abs_pos.mpr ht))
  have hrec : ‖Complex.Gamma (1 + v)‖ ^ 2 = |t| ^ 2 * ‖Complex.Gamma v‖ ^ 2 := by
    rw [add_comm 1,
      Complex.Gamma_add_one _ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht)),
      norm_mul, mul_pow]
    simp only [v, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
  have hr := norm_Gamma_imaginary_product ht
  rw [Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos] at hr
  change ‖Complex.Gamma v‖ ^ 2 * (|t| * Real.sinh X) = Real.pi at hr
  have hprod : ‖Complex.Gamma (1 + v)‖ ^ 2 * Real.sinh X = Real.pi * |t| := by
    rw [hrec,
      show
        |t| ^ 2 * ‖Complex.Gamma v‖ ^ 2 * Real.sinh X =
          (‖Complex.Gamma v‖ ^ 2 * (|t| * Real.sinh X)) * |t|
        by ring,
      hr]
  have hcoshX : Real.cosh (Real.pi * t) = Real.cosh X := by
    rw [← Real.cosh_abs (Real.pi * t), abs_mul, abs_of_pos Real.pi_pos]
  have hsmall : Real.cosh X ≤ Real.sinh X + 1 := by
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hX)
    rw [Real.cosh_eq, Real.sinh_eq]
    linarith only [he]
  have hsin : |t| ≤ Real.sinh X :=
    (le_mul_of_one_le_left (abs_nonneg _)
          ((by norm_num only : (1 : ℝ) ≤ 3).trans Real.pi_gt_three.le)).trans
      (Real.self_le_sinh_iff.mpr hX)
  have hheight : |t| * Real.cosh X ≤ (1 + |t|) * Real.sinh X := by
    have h := mul_le_mul_of_nonneg_left hsmall (abs_nonneg t)
    nlinarith only [h, hsin]
  change ‖Complex.Gamma (1 + v)‖ ^ 2 ≤ _
  rw [hcoshX, (eq_div_iff hXs.ne').mpr hprod, ← mul_div_assoc]
  apply (div_le_div_iff₀ hXs (Real.cosh_pos X)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hheight Real.pi_pos.le]

/-- On both boundary lines needed for character parity, the unit-step
Deligne Gamma quotient grows at most as the square root of the height. -/
private theorem norm_Gammaℝ_unit_shift_sqrt {w : ℂ} (hw : w.re = 0 ∨ w.re = 1) :
    ‖Complex.Gammaℝ (w + 1) / Complex.Gammaℝ w‖ ≤
      Real.pi ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 + |w.im| / 2) := by
  have hh : (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) := by
    rw [Complex.neg_re]
    exact Complex.div_ofNat_re 1 2 ▸ rfl
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, mul_div_mul_comm, ←
    Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'),
    show -(w + 1) / 2 - -w / 2 = -(1 / 2) by ring, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, hh]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg Real.pi_pos.le _)
  have ht : 0 ≤ 1 + |w.im| / 2 := add_nonneg zero_le_one (div_nonneg (abs_nonneg _) zero_le_two)
  apply (Real.le_sqrt (norm_nonneg _) ht).mpr
  let t := w.im / 2
  have he : w / 2 = (w.re / 2 : ℝ) + Complex.I * t := by
    apply Complex.ext
    · simp only [Complex.div_ofNat_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    · simp only [t, Complex.div_ofNat_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  rw [add_div, he]
  have habs : |t| = |w.im| / 2 := by rw [abs_div, abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 2)]
  rcases hw with hw | hw
  · simp only [hw, zero_div, Complex.ofReal_zero, zero_add]
    rw [add_comm (Complex.I * ↑t)]
    exact
      (norm_Gamma_even_halfstep_sq_le t).trans
        (by
          rw [habs]; linarith only)
  · have hc : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by
      rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [hw, hc, show (1 / 2 : ℂ) + Complex.I * t + 1 / 2 = 1 + Complex.I * t by ring]
    simpa only [habs] using norm_Gamma_odd_halfstep_sq_le t

/-- For a primitive nonprincipal character on the imaginary axis, the
functional equation gives square-root growth in both the modulus and height,
with a logarithmic factor from the dual line at real part one. -/
public theorem norm_primitive_lFunction_zero_sqrt_le {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hne : χ ≠ 1) {s : ℂ} (hs : s.re = 0) :
    ‖χ.LFunction s‖ ≤
      (q : ℝ) ^ (1 / 2 : ℝ) *
        (Real.pi ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 + |s.im| / 2) *
          (2 + Real.log ((q : ℝ) * (3 + ‖s‖)))) := by
  have he : 1 - s = (starRingEnd ℂ) (s + 1) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re, Complex.add_re, hs, zero_add,
        sub_zero]
    · simp only [Complex.sub_im, Complex.one_im, Complex.conj_im, Complex.add_im, add_zero,
        zero_sub]
  have hg :
    ‖χ⁻¹.gammaFactor (1 - s) / χ.gammaFactor s‖ ≤
      Real.pi ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 + |s.im| / 2) := by
    rcases χ.even_or_odd with h | h
    · have hi : χ⁻¹.Even := by
        change χ⁻¹ (-1) = 1
        rw [MulChar.inv_apply_eq_inv', show χ (-1) = 1 from h, inv_one]
      rw [h.gammaFactor_def, hi.gammaFactor_def, he, Complex.Gammaℝ_conj, norm_div,
        Complex.norm_conj, ← norm_div]
      exact norm_Gammaℝ_unit_shift_sqrt (Or.inl hs)
    · have hi : χ⁻¹.Odd := by
        change χ⁻¹ (-1) = -1
        rw [MulChar.inv_apply_eq_inv', show χ (-1) = -1 from h, inv_neg_one]
      rw [h.gammaFactor_def, hi.gammaFactor_def, he, ← map_one (starRingEnd ℂ), ← map_add,
        Complex.Gammaℝ_conj, norm_div, Complex.norm_conj, ← norm_div, map_one]
      have hw : (s + 1).re = 1 := by rw [Complex.add_re, hs, Complex.one_re, zero_add]
      simpa only [Complex.add_im, Complex.one_im, add_zero] using
        norm_Gammaℝ_unit_shift_sqrt (Or.inr hw)
  have hs' : (1 - s).re = 1 := by rw [Complex.sub_re, Complex.one_re, hs, sub_zero]
  have h := norm_lFunction_one_log_le hq (fun he ↦ hne (inv_eq_one.mp he)) hs'
  have hn : ‖1 - s‖ ≤ 1 + ‖s‖ := by simpa only [norm_one] using norm_sub_le (1 : ℂ) s
  have hq₀ : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_one.trans hq)
  have hpos : 0 < (q : ℝ) * (2 + ‖1 - s‖) :=
    mul_pos hq₀ (add_pos_of_pos_of_nonneg zero_lt_two (norm_nonneg _))
  have hle : (q : ℝ) * (2 + ‖1 - s‖) ≤ (q : ℝ) * (3 + ‖s‖) :=
    mul_le_mul_of_nonneg_left (by linarith only [hn]) hq₀.le
  have hL := h.trans (add_le_add le_rfl (Real.log_le_log hpos hle))
  rw [norm_primitive_lFunction_zero_eq hq hp hs]
  exact
    mul_le_mul_of_nonneg_left
      (mul_le_mul hg hL (norm_nonneg _)
        (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.sqrt_nonneg _)))
      (Real.rpow_nonneg hq₀.le _)

/-- On either boundary of the unit strip, absorb the logarithm into an
arbitrarily small power while retaining the square-root height estimate. -/
private theorem norm_primitive_lFunction_edge_power {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hne : χ ≠ 1) {s : ℂ}
    (hs : s.re = 0 ∨ s.re = 1) {ε : ℝ} (hε : 0 < ε) :
    ‖χ.LFunction s‖ ≤ (2 * (2 + ε⁻¹) * (5 * (q : ℝ)) ^ (1 / 2 + ε)) * ‖s + 1‖ ^ (1 / 2 + ε) := by
  let D := ‖s + 1‖
  let W := 5 * (q : ℝ) * D
  have hs₀ : 0 ≤ s.re := hs.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ h ▸ zero_le_one)
  have hD : 1 ≤ D := by
    have h := Complex.abs_re_le_norm (s + 1)
    rw [Complex.add_re, Complex.one_re, abs_of_nonneg (add_nonneg hs₀ zero_le_one)] at h
    exact (le_add_of_nonneg_left hs₀).trans h
  have hD₀ := zero_lt_one.trans_le hD
  have hq₁ : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Nat.zero_lt_one.trans hq)
  have hW : 1 ≤ W := by
    dsimp only [W]
    nlinarith only [hD, hq₁, mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hq₁)]
  have hn : ‖s‖ ≤ D + 1 := by
    simpa only [add_sub_cancel_right, norm_one, D] using norm_sub_le (s + 1) (1 : ℂ)
  have hlog {m : ℝ} (hm : 2 ≤ m) (hm' : m ≤ 3) :
    2 + Real.log ((q : ℝ) * (m + ‖s‖)) ≤ (2 + ε⁻¹) * W ^ ε := by
    have hz : 0 < (q : ℝ) * (m + ‖s‖) := by
      exact mul_pos (zero_lt_one.trans_le hq₁) (by linarith only [hm, norm_nonneg s])
    have hle : (q : ℝ) * (m + ‖s‖) ≤ W := by
      dsimp only [W]
      rw [mul_comm 5, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith only [hm', hn, hD]) (Nat.cast_nonneg q)
    refine (add_le_add le_rfl (Real.log_le_log hz hle)).trans ?_
    have hpow := Real.one_le_rpow hW hε.le
    calc
      _ ≤ 2 * W ^ ε + W ^ ε / ε :=
        add_le_add (le_mul_of_one_le_right (by norm_num only) hpow)
          (Real.log_le_rpow_div (zero_le_one.trans hW) hε)
      _ = _ := by ring
  have hpow : (q : ℝ) ^ (1 / 2 : ℝ) * D ^ (1 / 2 : ℝ) ≤ W ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow (Nat.cast_nonneg q) hD₀.le]
    apply Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg q) hD₀.le) _ (by norm_num only)
    dsimp only [W]
    exact
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg q) (by norm_num only))
        hD₀.le
  have hmain {A : ℝ} (hA' : A ≤ 2 * W ^ (1 / 2 : ℝ)) {m : ℝ} (hm : 2 ≤ m) (hm' : m ≤ 3) :
    A * (2 + Real.log ((q : ℝ) * (m + ‖s‖))) ≤
      (2 * (2 + ε⁻¹) * (5 * (q : ℝ)) ^ (1 / 2 + ε)) * D ^ (1 / 2 + ε) := by
    have hm₀ : 1 ≤ (q : ℝ) * (m + ‖s‖) := by
      exact one_le_mul_of_one_le_of_one_le hq₁ (by linarith only [hm, norm_nonneg s])
    have hlog₀ := Real.log_nonneg hm₀
    calc
      _ ≤ (2 * W ^ (1 / 2 : ℝ)) * ((2 + ε⁻¹) * W ^ ε) :=
        mul_le_mul hA' (hlog hm hm') (add_nonneg zero_le_two hlog₀)
          (mul_nonneg zero_le_two (Real.rpow_nonneg (zero_le_one.trans hW) _))
      _ = _ := by
        rw [show
            (2 * W ^ (1 / 2 : ℝ)) * ((2 + ε⁻¹) * W ^ ε) =
              (2 * (2 + ε⁻¹)) * (W ^ (1 / 2 : ℝ) * W ^ ε)
            by ring,
          ← Real.rpow_add (zero_lt_one.trans_le hW)]
        dsimp only [W]
        rw [Real.mul_rpow (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 5) (Nat.cast_nonneg q)) hD₀.le]
        ring
  rcases hs with hs | hs
  · refine (norm_primitive_lFunction_zero_sqrt_le hq hp hne hs).trans ?_
    have him : |s.im| ≤ D := by
      simpa only [D, Complex.add_im, Complex.one_im, add_zero] using Complex.abs_im_le_norm (s + 1)
    have hsqrt : Real.sqrt (1 + |s.im| / 2) ≤ 2 * D ^ (1 / 2 : ℝ) := by
      have h := Real.sqrt_le_sqrt (show 1 + |s.im| / 2 ≤ 4 * D by linarith only [him, hD])
      rw [Real.sqrt_mul (by norm_num only : (0 : ℝ) ≤ 4), Real.sqrt_eq_rpow D] at h
      have hs4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num only, Real.sqrt_sq (by norm_num only)]
      simpa only [hs4] using h
    have hpi : Real.pi ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [Real.pi_gt_three]) (by norm_num only)
    let A := (q : ℝ) ^ (1 / 2 : ℝ) * (Real.pi ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 + |s.im| / 2))
    have hA' : A ≤ 2 * W ^ (1 / 2 : ℝ) := by
      have hf := mul_le_mul hpi hsqrt (Real.sqrt_nonneg _) zero_le_one
      have hg := mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg (Nat.cast_nonneg q) (1 / 2))
      dsimp only [A]
      calc
        _ ≤ _ := hg
        _ = 2 * ((q : ℝ) ^ (1 / 2 : ℝ) * D ^ (1 / 2 : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by norm_num only)
    have h := hmain hA' (by norm_num only : (2 : ℝ) ≤ 3) le_rfl
    simpa only [A, mul_assoc] using h
  · refine (norm_lFunction_one_log_le hq hne hs).trans ?_
    have h : (1 : ℝ) ≤ 2 * W ^ (1 / 2 : ℝ) :=
      (by norm_num only : (1 : ℝ) ≤ 2).trans
        (le_mul_of_one_le_right (by norm_num only) (Real.one_le_rpow hW (by norm_num only)))
    simpa only [one_mul] using hmain h le_rfl (by norm_num only : (2 : ℝ) ≤ 3)

/-- On `0 ≤ Re s ≤ 1`, the primitive L-function is bounded by a power
`1/2 + ε` of both the modulus and shifted height. Divide by the corresponding
analytic power of `s + 1` and apply Phragmén–Lindelöf to the two boundary bounds. -/
public theorem norm_primitive_lFunction_unit_strip_le {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hne : χ ≠ 1) {s : ℂ} (hs₀ : 0 ≤ s.re)
    (hs₁ : s.re ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ‖χ.LFunction s‖ ≤ (2 * (2 + ε⁻¹) * (5 * (q : ℝ)) ^ (1 / 2 + ε)) * ‖s + 1‖ ^ (1 / 2 + ε) := by
  let k : ℝ := 1 / 2 + ε
  let F (z : ℂ) := χ.LFunction z / (z + 1) ^ (k : ℂ)
  have hk : 0 ≤ k := add_nonneg (by norm_num only) hε.le
  have hnorm {z : ℂ} (hz : 0 ≤ z.re) : 1 ≤ ‖z + 1‖ := by
    have hz' := Complex.abs_re_le_norm (z + 1)
    rw [Complex.add_re, Complex.one_re, abs_of_nonneg (add_nonneg hz zero_le_one)] at hz'
    exact (le_add_of_nonneg_left hz).trans hz'
  have hden {z : ℂ} (hz : 0 ≤ z.re) : 0 < ‖z + 1‖ ^ k :=
    Real.rpow_pos_of_pos (zero_lt_one.trans_le (hnorm hz)) _
  have hdiff : DiffContOnCl ℂ F (Complex.re ⁻¹' Set.Ioo (0 : ℝ) 1) := by
    apply DifferentiableOn.diffContOnCl
    have hsub : closure (Complex.re ⁻¹' Set.Ioo (0 : ℝ) 1) ⊆ Complex.re ⁻¹' Set.Ici (0 : ℝ) :=
      closure_minimal (fun _ hz ↦ hz.1.le) (isClosed_Ici.preimage Complex.continuous_re)
    intro z hz
    have hz₀ : 0 ≤ z.re := hsub hz
    have hslit : z + 1 ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      rw [Complex.add_re, Complex.one_re]
      exact Or.inl (add_pos_of_nonneg_of_pos hz₀ zero_lt_one)
    have hne' : (z + 1) ^ (k : ℂ) ≠ 0 :=
      norm_ne_zero_iff.mp
        (by
          rw [Complex.norm_cpow_real]
          exact (hden hz₀).ne')
    exact
      ((DirichletCharacter.differentiable_LFunction hne z).div
          ((differentiableAt_id.add_const 1).cpow_const hslit) hne').differentiableWithinAt
  have hedge (z : ℂ) (hz : z.re = 0 ∨ z.re = 1) : ‖F z‖ ≤ 2 * (2 + ε⁻¹) * (5 * (q : ℝ)) ^ k := by
    have hz₀ : 0 ≤ z.re := hz.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ h ▸ zero_le_one)
    dsimp only [F]
    rw [norm_div, Complex.norm_cpow_real]
    exact (div_le_iff₀ (hden hz₀)).mpr (norm_primitive_lFunction_edge_power hq hp hne hz hε)
  have hgrowth :
    ∃ c < Real.pi / ((1 : ℝ) - 0),
      ∃ B,
        Asymptotics.IsBigO
          (Filter.comap (abs ∘ Complex.im) Filter.atTop ⊓
            Filter.principal (Complex.re ⁻¹' Set.Ioo (0 : ℝ) 1))
          F (fun z : ℂ ↦ Real.exp (B * Real.exp (c * |z.im|))) := by
    refine
      ⟨1, by
        rw [sub_zero, div_one]; linarith only [Real.pi_gt_three], 2, ?_⟩
    apply Asymptotics.IsBigO.of_bound ((q : ℝ) + 8 * (q : ℝ) ^ 2)
    have hmem :
      ∀ᶠ z : ℂ in Filter.principal (Complex.re ⁻¹' Set.Ioo (0 : ℝ) 1), 0 < z.re ∧ z.re < 1 :=
      Filter.eventually_principal.mpr fun _ hz ↦ hz
    filter_upwards [hmem.filter_mono inf_le_right] with z hz
    let Y := Real.exp |z.im|
    have hY : 1 + |z.im| ≤ Y := by
      simpa only [Y, add_comm |z.im| 1] using Real.add_one_le_exp |z.im|
    have hY₁ : 1 ≤ Y := (le_add_of_nonneg_right (abs_nonneg _)).trans hY
    have hzle : ‖z‖ ≤ Y :=
      (Complex.norm_le_abs_re_add_abs_im z).trans
        (by
          rw [abs_of_pos hz.1]; exact (add_le_add hz.2.le le_rfl).trans hY)
    have hzone : ‖z + 1‖ ≤ 2 * Y := by
      exact
        (norm_add_le _ _).trans
          (by
            rw [norm_one]; linarith only [hzle, hY₁])
    have hpow : 1 ≤ ‖z + 1‖ ^ k := Real.one_le_rpow (hnorm hz.1.le) hk
    have hE : Y ^ 2 ≤ Real.exp (2 * Real.exp (1 * |z.im|)) := by
      dsimp only [Y]
      rw [← Real.exp_natCast_mul, Nat.cast_ofNat, one_mul]
      exact
        Real.exp_le_exp.mpr
          (by
            dsimp only [Y] at hY; linarith only [hY])
    dsimp only [F]
    rw [norm_div, Complex.norm_cpow_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ ‖χ.LFunction z‖ := div_le_self (norm_nonneg _) hpow
      _ ≤ _ := norm_lFunction_le_second_abel hq hne hz.1.le
      _ ≤ (q : ℝ) * Y ^ 2 + (Y * (2 * Y)) * (2 * (q : ℝ) ^ 2) :=
        add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hY₁))
          (mul_le_mul_of_nonneg_right
            (mul_le_mul hzle hzone (norm_nonneg _) (zero_le_one.trans hY₁))
            (mul_nonneg zero_le_two (sq_nonneg _)))
      _ ≤ _ := by
        have he :
          (q : ℝ) * Y ^ 2 + (Y * (2 * Y)) * (2 * (q : ℝ) ^ 2) ≤
            ((q : ℝ) + 8 * (q : ℝ) ^ 2) * Y ^ 2 := by
          nlinarith only [mul_nonneg (sq_nonneg (q : ℝ)) (sq_nonneg Y)]
        exact
          he.trans
            (mul_le_mul_of_nonneg_left hE
              (add_nonneg (Nat.cast_nonneg q) (mul_nonneg (by norm_num only) (sq_nonneg _))))
  have h :=
    PhragmenLindelof.vertical_strip hdiff hgrowth (fun z hz ↦ hedge z (Or.inl hz))
      (fun z hz ↦ hedge z (Or.inr hz)) hs₀ hs₁
  dsimp only [F] at h
  rw [norm_div, Complex.norm_cpow_real] at h
  exact (div_le_iff₀ (hden hs₀)).mp h

/-- On the closed right half-plane a nonprincipal character's L-function is
bounded by its primitive L-function times the level Euler factor bound. -/
public theorem norm_lFunction_le_primitive_mul {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 ≤ s.re) :
    letI : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos q)).ne'⟩
    ‖χ.LFunction s‖ ≤ (2 : ℝ) ^ q.primeFactors.card * ‖χ.primitiveCharacter.LFunction s‖ := by
  have hc₀ : 0 < χ.conductor := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos q)
  let : NeZero χ.conductor := ⟨hc₀.ne'⟩
  have hne : χ.primitiveCharacter ≠ 1 := by
    intro he
    apply hχ
    apply DirichletCharacter.eq_one_iff_conductor_eq_one.mpr
    have hp := (DirichletCharacter.isPrimitive_def _).mp χ.primitiveCharacter_isPrimitive
    rw [he, DirichletCharacter.conductor_one] at hp
    exact hp.symm
  have he :=
    DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter (s := s)
      (Or.inl hne)
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at he
  rw [he, norm_mul, Complex.norm_prod, mul_comm (2 ^ q.primeFactors.card)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun p hp ↦ ?_)
  have h1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).pos
  have hpow : ‖(p : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le h1),
      Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr hs)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul]
  calc
    _ ≤ (1 : ℝ) + 1 * 1 :=
      add_le_add le_rfl
        (mul_le_mul (χ.primitiveCharacter.norm_le_one _) hpow (norm_nonneg _) zero_le_one)
    _ = _ := by norm_num only

/-- For a nonprincipal character, the unit-strip bound retains the primitive
conductor and includes the Euler factors from the original modulus. -/
public theorem norm_lFunction_unit_strip_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {s : ℂ} (hs₀ : 0 ≤ s.re) (hs₁ : s.re ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ‖χ.LFunction s‖ ≤
      ((2 : ℝ) ^ q.primeFactors.card * (2 * (2 + ε⁻¹) * (5 * (χ.conductor : ℝ)) ^ (1 / 2 + ε))) *
        ‖s + 1‖ ^ (1 / 2 + ε) := by
  have hc₀ : 0 < χ.conductor := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos q)
  let : NeZero χ.conductor := ⟨hc₀.ne'⟩
  have hc₁ : 1 < χ.conductor :=
    lt_of_le_of_ne hc₀ (fun h ↦ hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h.symm))
  have hne : χ.primitiveCharacter ≠ 1 := by
    intro he
    have hp := (DirichletCharacter.isPrimitive_def _).mp χ.primitiveCharacter_isPrimitive
    rw [he, DirichletCharacter.conductor_one] at hp
    exact hc₁.ne hp
  refine (norm_lFunction_le_primitive_mul χ hχ hs₀).trans ?_
  rw [mul_assoc]
  exact
    mul_le_mul_of_nonneg_left
      (norm_primitive_lFunction_unit_strip_le hc₁ χ.primitiveCharacter_isPrimitive hne hs₀ hs₁ hε)
      (pow_nonneg zero_le_two _)

end PseudoPrime.AnalyticNumberTheory.DirichletL
