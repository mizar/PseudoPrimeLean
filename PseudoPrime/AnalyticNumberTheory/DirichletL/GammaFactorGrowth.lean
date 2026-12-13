/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletL.GammaFactorLogDeriv
public import PseudoPrime.AnalyticNumberTheory.Gamma.DigammaShift

/-! # Gamma-factor bounds on fixed vertical strips -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletL

/--
Input/assumptions: `A : ℕ`.
Conclusion: there is a fixed `C ≥ 0` (depending on `A`) such that for every character `χ` (any
modulus, either parity) and every `σ T : ℝ` with `-A - 1/2 ≤ σ ≤ A + 3/2` and `1 ≤ |T|`,
`‖logDeriv (gammaFactor χ) (σ + T i)‖ ≤ C * (|T| + 1)`.
Apply `Gamma.exists_norm_digamma_strip_le` on the
strip `[-A - 1, A + 2]` (shift `m := A + 2`, chosen
so `a + m = 1`), which contains both parities' digamma argument range `σ/2` / `(σ + 1)/2` for
`σ ∈ [-A - 1/2, A + 3/2]`.
Role: the fixed-strip gamma ingredient, applied at both `s` and `1 - s` in the far-left
`L'/L` reflection bound.
-/
theorem gammaLogDeriv_fixed_strip_bound (A : ℕ) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {N : ℕ} (χ : DirichletCharacter ℂ N) (σ T : ℝ),
          -(A : ℝ) - 1 / 2 ≤ σ →
            σ ≤ (A : ℝ) + 3 / 2 →
            1 ≤ |T| →
            ‖logDeriv (DirichletCharacter.gammaFactor χ) ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤
              C * (|T| + 1) := by
  obtain ⟨C₀, hC₀nonneg, hC₀⟩ :=
    Gamma.exists_norm_digamma_strip_le (-(A : ℝ) - 1) ((A : ℝ) + 2)
      (by
        have hA : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
        linarith only [hA])
      (A + 2)
      (by
        push_cast
        ring_nf
        exact le_rfl)
  set C : ℝ := |Real.log Real.pi| / 2 + C₀ / 2 with hC_def
  have hCnonneg : 0 ≤ C := by
    have h1 : (0 : ℝ) ≤ |Real.log Real.pi| := abs_nonneg _
    rw [hC_def]
    linarith only [h1, hC₀nonneg]
  refine ⟨C, hCnonneg, fun χ σ T hσ1 hσ2 hT => ?_⟩
  set s : ℂ := (σ : ℂ) + (T : ℂ) * Complex.I with hs_def
  have hsim : s.im = T := by
    simp only [hs_def, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
  have hsim_ne : s.im ≠ 0 := by
    rw [hsim]
    intro h
    rw [h] at hT
    norm_num only at hT
  have hlogpi_norm : ‖(-(Complex.log (Real.pi : ℂ)) / 2 : ℂ)‖ = |Real.log Real.pi| / 2 := by
    have h1 : (-(Complex.log (Real.pi : ℂ)) / 2 : ℂ) = ((-(Real.log Real.pi) / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_log Real.pi_pos.le]
      push_cast
      ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_div]
    rw [abs_neg]
    norm_num only
  have hmain :
    ∀ a b : ℝ,
      -(A : ℝ) - 1 ≤ a →
        a ≤ (A : ℝ) + 2 →
        b = T / 2 →
        ‖(-(Complex.log (Real.pi : ℂ)) / 2 + Complex.digamma ((a : ℂ) + (b : ℂ) * Complex.I) / 2 :
              ℂ)‖ ≤
          C * (|T| + 1) := by
    intro a b ha1 ha2 hb
    set z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I with hz_def
    have hzre : z.re = a := by
      simp only [hz_def, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    have hzim : z.im = b := by
      simp only [hz_def, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    have hzim_abs : (1 : ℝ) / 2 ≤ |z.im| := by
      rw [hzim, hb, abs_div]
      have h2 : |(2 : ℝ)| = 2 := by norm_num only
      rw [h2]
      linarith only [hT]
    have hdb :=
      hC₀ z
        (by
          rw [hzre]
          exact ha1)
        (by
          rw [hzre]
          exact ha2)
        hzim_abs
    rw [hzim, hb] at hdb
    have habs2 : |T / 2| = |T| / 2 := by
      rw [abs_div]
      norm_num only
    rw [habs2] at hdb
    calc
      ‖(-(Complex.log (Real.pi : ℂ)) / 2 + Complex.digamma z / 2 : ℂ)‖ ≤
          ‖(-(Complex.log (Real.pi : ℂ)) / 2 : ℂ)‖ + ‖(Complex.digamma z / 2 : ℂ)‖ :=
        norm_add_le _ _
      _ = |Real.log Real.pi| / 2 + ‖Complex.digamma z‖ / 2 := by
        rw [hlogpi_norm, norm_div, Complex.norm_two]
      _ ≤ |Real.log Real.pi| / 2 + C₀ * (|T| / 2 + 1) / 2 := by gcongr
      _ ≤ C * (|T| + 1) := by
        rw [hC_def]
        nlinarith only [hC₀nonneg, abs_nonneg T,
          mul_nonneg (abs_nonneg (Real.log Real.pi)) (abs_nonneg T),
          mul_nonneg hC₀nonneg (abs_nonneg T)]
  rcases χ.even_or_odd with heven | hodd
  · have hform : s / 2 = ((σ / 2 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * Complex.I := by
      rw [hs_def]
      push_cast
      ring
    rw [logDeriv_gammaFactor_eq_of_even heven hsim_ne, hform]
    exact
      hmain (σ / 2) (T / 2) (by linarith only [hσ1, Nat.cast_nonneg (α := ℝ) A])
        (by linarith only [hσ2, Nat.cast_nonneg (α := ℝ) A]) rfl
  · have hform : (s + 1) / 2 = (((σ + 1) / 2 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * Complex.I := by
      rw [hs_def]
      push_cast
      ring
    rw [logDeriv_gammaFactor_eq_of_odd hodd hsim_ne, hform]
    exact
      hmain ((σ + 1) / 2) (T / 2) (by linarith only [hσ1, Nat.cast_nonneg (α := ℝ) A])
        (by linarith only [hσ2, Nat.cast_nonneg (α := ℝ) A]) rfl

/-- For either character parity, in the strip with absolute real part at most two and
absolute imaginary part at least one, the gamma-factor logarithmic derivative has
a logarithmic upper bound with a universal additive constant. Apply the digamma
strip estimate to the even or odd half-argument. This supplies a sublinear majorant
when multiplied by a quadratically decaying Mellin kernel. -/
theorem norm_logDeriv_gammaFactor_le_log {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : |s.re| ≤ 2) (ht : 1 ≤ |s.im|) :
    ‖logDeriv χ.gammaFactor s‖ ≤
      (Real.log (4 + |s.im|) + ‖Complex.log (Real.pi : ℂ)‖ + Real.pi + Gamma.digammaLogErrorBound +
          4) /
        2 := by
  have him : s.im ≠ 0 := abs_pos.mp (zero_lt_one.trans_le ht)
  have hmain (z : ℂ) (hz : -1 ≤ z.re ∧ z.re ≤ 3 / 2) (hi : z.im = s.im / 2) :
    ‖-(Complex.log (Real.pi : ℂ)) / 2 + Complex.digamma z / 2‖ ≤
      (Real.log (4 + |s.im|) + ‖Complex.log (Real.pi : ℂ)‖ + Real.pi + Gamma.digammaLogErrorBound +
          4) /
        2 := by
    have hzi : 1 / 2 ≤ |z.im| := by
      rw [hi, abs_div, abs_of_pos (by norm_num only : (0 : ℝ) < 2)]
      linarith only [ht]
    have hl : Real.log (7 / 2 + |z.im|) ≤ Real.log (4 + |s.im|) := by
      apply Real.log_le_log
      · linarith only [abs_nonneg z.im]
      · rw [hi, abs_div, abs_of_pos (by norm_num only : (0 : ℝ) < 2)]
        linarith only [abs_nonneg s.im]
    have hd :=
      Gamma.norm_digamma_strip_le_log 2
        (by
          rw [Nat.cast_ofNat]; linarith only [hz.1])
        hz.2 hzi
    rw [Nat.cast_ofNat, show (3 / 2 : ℝ) + 2 = 7 / 2 by norm_num only] at hd
    have hn := norm_add_le (-(Complex.log (Real.pi : ℂ)) / 2) (Complex.digamma z / 2)
    simp only [norm_div, norm_neg] at hn
    norm_num only [Complex.norm_ofNat] at hn
    linarith only [hn, hd, hl]
  rcases χ.even_or_odd with he | ho
  · rw [logDeriv_gammaFactor_eq_of_even he him]
    apply hmain (s / 2)
    · simp only [Complex.div_ofNat_re]
      constructor <;> linarith only [(abs_le.mp hs).1, (abs_le.mp hs).2]
    · exact Complex.div_ofNat_im _ _
  · rw [logDeriv_gammaFactor_eq_of_odd ho him]
    apply hmain ((s + 1) / 2)
    · simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
      constructor <;> linarith only [(abs_le.mp hs).1, (abs_le.mp hs).2]
    · simp only [Complex.div_ofNat_im, Complex.add_im, Complex.one_im, add_zero]

end PseudoPrime.AnalyticNumberTheory.DirichletL
