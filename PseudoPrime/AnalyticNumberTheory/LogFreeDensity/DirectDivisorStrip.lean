/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.MobiusDetection
public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.FourthMomentConductor
public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.FourthMomentHybrid
public import PseudoPrime.AnalyticNumberTheory.AGP.LargeDivisorTheta
import all PseudoPrime.AnalyticNumberTheory.LogFreeDensity.LocalZeroCounting

/-! # Direct divisor selection in the upper part of the CGL lower strip -/

public section

namespace PseudoPrime.AnalyticNumberTheory.LogFreeDensity

/-- Select a divisor with normalized logarithm at most 0.9367 and normalized
logarithm after height multiplication at least 0.9366. A prime-factor gap of
at most 0.0001 suffices, independently of the normalized height itself. -/
theorem cgl_direct_divisor_cover {q T P : ℕ} (hq : 1 < q) (hT : 0 < T)
    (hs : ∀ p ∈ q.primeFactors, p ≤ P) (hgap : Real.log (P : ℝ) ≤ Real.log ((q : ℝ) * T) / 10000) :
    ∃ d : ℕ,
      d ∣ q ∧
        Real.log (d : ℝ) / Real.log ((q : ℝ) * T) ≤ 9367 / 10000 ∧
        4683 / 5000 ≤
          Real.log (d : ℝ) / Real.log ((q : ℝ) * T) +
            Real.log (T : ℝ) / Real.log ((q : ℝ) * T) := by
  let Q := (q : ℝ) * T
  have hQ : 1 < Q :=
    (Nat.one_lt_cast.mpr hq).trans_le
      (le_mul_of_one_le_right (Nat.cast_nonneg q) (Nat.one_le_cast.mpr hT))
  have hlog := Real.log_pos hQ
  have hTlog := Real.log_nonneg (Nat.one_le_cast.mpr hT)
  let x := Q ^ (9367 / 10000 : ℝ)
  have hx : 1 ≤ x := Real.one_le_rpow hQ.le (by norm_num only)
  have hxl : Real.log x = (9367 / 10000 : ℝ) * Real.log Q := Real.log_rpow (zero_lt_one.trans hQ) _
  by_cases hqx : (q : ℝ) ≤ x
  · refine ⟨q, dvd_refl q, (div_le_iff₀ hlog).mpr ?_, ?_⟩
    · exact (Real.log_le_log (Nat.cast_pos.mpr (zero_lt_one.trans hq)) hqx).trans_eq hxl
    · rw [← add_div, ←
        Real.log_mul (Nat.cast_ne_zero.mpr (zero_lt_one.trans hq).ne')
          (Nat.cast_ne_zero.mpr hT.ne'),
        div_self hlog.ne']
      norm_num only
  have hq₀ := zero_lt_one.trans hq
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd (ne_of_gt hq)
  have hP := hp.pos.trans_le (hs p (Nat.mem_primeFactors.mpr ⟨hp, hpq, hq₀.ne'⟩))
  obtain ⟨d, hd, hdx, hxd⟩ :=
    smooth_divisor_cover hq₀ hs hx
      ((lt_of_not_ge hqx).le.trans
        (le_mul_of_one_le_right (Nat.cast_nonneg q) (Nat.one_le_cast.mpr hP)))
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hd hq₀)
  have hlo := Real.log_le_log (zero_lt_one.trans_le hx) hxd
  rw [Real.log_mul hd₀.ne' (Nat.cast_ne_zero.mpr hP.ne'), hxl] at hlo
  refine ⟨d, hd, (div_le_iff₀ hlog).mpr ((Real.log_le_log hd₀ hdx).trans_eq hxl), ?_⟩
  rw [← add_div, le_div_iff₀ hlog]
  linarith only [hlo, hgap, hTlog]

/-- At a fixed real-part threshold, the first and third pre-interpolation
constraints fit a single normalized divisor exactly when the displayed height
margin is available. At normalized height zero the threshold is 12/17. -/
theorem cgl_direct_height_iff {σ u : ℝ} :
    (∃ a : ℝ, a ≤ (30 / 13) * (1 + σ) - 3 ∧ 2 * ((21 - 20 * σ) / 6 - (30 / 13) * (1 - σ)) ≤ a + u) ↔
      12 / 17 ≤ σ + (39 / 170) * u := by
  constructor
  · rintro ⟨a, h₁, h₃⟩
    linarith only [h₁, h₃]
  · intro h
    exact ⟨(30 / 13) * (1 + σ) - 3, le_rfl, by linarith only [h]⟩

/-- Compare the four exponents in the CGL bound before interpolation with
Ingham. In the band from 0.706 through 0.8 a single divisor in the stated
logarithmic window suffices for all four terms. -/
theorem cgl_direct_strip_exponents {a b σ : ℝ} (ha : a ≤ 9367 / 10000) (hb : 4683 / 5000 ≤ b)
    (hl : 353 / 500 ≤ σ) (hu : σ ≤ 4 / 5) :
    3 * (1 + a / 3) * (1 - σ) / (1 + σ) ≤ (30 / 13) * (1 - σ) ∧
      3 * (1 - b / 2) * (1 - σ) / σ ≤ (30 / 13) * (1 - σ) ∧
      (21 - 20 * σ) / 6 - b / 2 ≤ (30 / 13) * (1 - σ) ∧
      15 * (1 - σ) / (3 + 5 * σ) ≤ (30 / 13) * (1 - σ) := by
  have hs : 0 ≤ 1 - σ := by linarith only [hu]
  have h₁ : 0 < 1 + σ := by linarith only [hl]
  have h₂ : 0 < σ := by linarith only [hl]
  have h₃ : 0 < 3 + 5 * σ := by linarith only [hl]
  refine ⟨(div_le_iff₀ h₁).mpr ?_, (div_le_iff₀ h₂).mpr ?_, ?_, (div_le_iff₀ h₃).mpr ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right
        (show 3 * (1 + a / 3) ≤ (30 / 13) * (1 + σ) by linarith only [ha, hl]) hs]
  · nlinarith only [mul_le_mul_of_nonneg_right
        (show 3 * (1 - b / 2) ≤ (30 / 13) * σ by linarith only [hb, hl]) hs]
  · linarith only [hb, hl]
  · nlinarith only [mul_le_mul_of_nonneg_right
        (show (15 : ℝ) ≤ (30 / 13) * (3 + 5 * σ) by linarith only [hl]) hs]

/-- The target exponents on the band from 0.7 to 0.8 follow from the
exact affine upper bound on the divisor logarithm and the two affine
lower bounds on the divisor-height logarithm. -/
theorem cgl_direct_adaptive_exponents {a b σ : ℝ} (hl : 7 / 10 ≤ σ) (hu : σ ≤ 4 / 5)
    (ha : a ≤ (30 * σ - 9) / 13) (hb₂ : 2 - 20 * σ / 13 ≤ b) (hb₃ : (93 - 80 * σ) / 39 ≤ b) :
    3 * (1 + a / 3) * (1 - σ) / (1 + σ) ≤ (30 / 13) * (1 - σ) ∧
      3 * (1 - b / 2) * (1 - σ) / σ ≤ (30 / 13) * (1 - σ) ∧
      (21 - 20 * σ) / 6 - b / 2 ≤ (30 / 13) * (1 - σ) ∧
      15 * (1 - σ) / (3 + 5 * σ) ≤ (30 / 13) * (1 - σ) := by
  have hs : 0 ≤ 1 - σ := by linarith only [hu]
  have h₁ : 0 < 1 + σ := by linarith only [hl]
  have h₂ : 0 < σ := by linarith only [hl]
  have h₃ : 0 < 3 + 5 * σ := by linarith only [hl]
  refine ⟨(div_le_iff₀ h₁).mpr ?_, (div_le_iff₀ h₂).mpr ?_, ?_, (div_le_iff₀ h₃).mpr ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right
        (show 3 * (1 + a / 3) ≤ (30 / 13) * (1 + σ) by linarith only [ha]) hs]
  · nlinarith only [mul_le_mul_of_nonneg_right
        (show 3 * (1 - b / 2) ≤ (30 / 13) * σ by linarith only [hb₂]) hs]
  · linarith only [hb₃]
  · nlinarith only [mul_le_mul_of_nonneg_right
        (show (15 : ℝ) ≤ (30 / 13) * (3 + 5 * σ) by linarith only [hl]) hs]

/-- Choose the divisor at the exact upper endpoint allowed by the first
term. The height absorbs the prime-factor gap and the difference between
that endpoint and the binding third-term constraint. Above three quarters
the second-term constraint is already covered by the small prime gap. -/
theorem cgl_adaptive_divisor_cover {q T P : ℕ} (hq : 1 < q) (hT : 0 < T)
    (hs : ∀ p ∈ q.primeFactors, p ≤ P) {σ : ℝ} (hl : 7 / 10 ≤ σ)
    (hgap : Real.log (P : ℝ) ≤ Real.log ((q : ℝ) * T) / 10000)
    (hheight :
      Real.log (P : ℝ) + ((120 - 170 * σ) / 39) * Real.log ((q : ℝ) * T) ≤ Real.log (T : ℝ)) :
    ∃ d : ℕ,
      d ∣ q ∧
        Real.log (q : ℝ) / 2 ≤ Real.log (d : ℝ) ∧
          let a := Real.log (d : ℝ) / Real.log ((q : ℝ) * T)
          let b := a + Real.log (T : ℝ) / Real.log ((q : ℝ) * T)
          a ≤ (30 * σ - 9) / 13 ∧ 2 - 20 * σ / 13 ≤ b ∧ (93 - 80 * σ) / 39 ≤ b := by
  let Q := (q : ℝ) * T
  let α := (30 * σ - 9) / 13
  let x := Q ^ α
  have hq₀ := zero_lt_one.trans hq
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq₀
  have hT₁ : 1 ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hqQ : (q : ℝ) ≤ Q := le_mul_of_one_le_right hqR.le hT₁
  have hQ : 1 < Q := (Nat.one_lt_cast.mpr hq).trans_le hqQ
  have hlog := Real.log_pos hQ
  have hα : 0 ≤ α := by
    dsimp only [α]; linarith only [hl]
  have hx : 1 ≤ x := Real.one_le_rpow hQ.le hα
  have hxl : Real.log x = α * Real.log Q := Real.log_rpow (zero_lt_one.trans hQ) _
  have hqlog : 0 ≤ Real.log (q : ℝ) := (Real.log_pos (Nat.one_lt_cast.mpr hq)).le
  have hTlog := Real.log_nonneg hT₁
  by_cases hqx : (q : ℝ) ≤ x
  · refine ⟨q, dvd_refl q, by linarith only [hqlog], ?_, ?_⟩
    · exact (div_le_iff₀ hlog).mpr ((Real.log_le_log hqR hqx).trans_eq hxl)
    · rw [← add_div, ← Real.log_mul hqR.ne' (Nat.cast_ne_zero.mpr hT.ne'), div_self hlog.ne']
      exact ⟨by linarith only [hl], by linarith only [hl]⟩
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hq.ne'
  have hP := hp.pos.trans_le (hs p (Nat.mem_primeFactors.mpr ⟨hp, hpq, hq₀.ne'⟩))
  obtain ⟨d, hd, hdx, hxd⟩ :=
    smooth_divisor_cover hq₀ hs hx
      ((lt_of_not_ge hqx).le.trans (le_mul_of_one_le_right hqR.le (Nat.one_le_cast.mpr hP)))
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hd hq₀)
  have hlo := Real.log_le_log (zero_lt_one.trans_le hx) hxd
  rw [Real.log_mul hd₀.ne' (Nat.cast_ne_zero.mpr hP.ne'), hxl] at hlo
  have hα₁ : 1 / 2 + 1 / 10000 ≤ α := by
    dsimp only [α]; linarith only [hl]
  have hlarge : Real.log (q : ℝ) / 2 ≤ Real.log (d : ℝ) := by
    have hqlog' := Real.log_le_log hqR hqQ
    have h := mul_le_mul_of_nonneg_right hα₁ hlog.le
    linarith only [h, hqlog', hlo, hgap]
  have hb₃ : (93 - 80 * σ) / 39 * Real.log Q ≤ Real.log (d : ℝ) + Real.log (T : ℝ) := by
    have h : (93 - 80 * σ) / 39 = α + (120 - 170 * σ) / 39 := by
      dsimp only [α]
      ring
    rw [h, add_mul]
    linarith only [hlo, hheight]
  have hb₂ : (2 - 20 * σ / 13) * Real.log Q ≤ Real.log (d : ℝ) + Real.log (T : ℝ) := by
    by_cases hu : σ ≤ 3 / 4
    · exact
        (mul_le_mul_of_nonneg_right
              (show 2 - 20 * σ / 13 ≤ (93 - 80 * σ) / 39 by linarith only [hu]) hlog.le).trans
          hb₃
    · have h : 2 - 20 * σ / 13 + 1 / 10000 ≤ α := by
        dsimp only [α]
        linarith only [lt_of_not_ge hu]
      have hp' := mul_le_mul_of_nonneg_right h hlog.le
      linarith only [hp', hlo, hgap, hTlog]
  refine ⟨d, hd, hlarge, (div_le_iff₀ hlog).mpr ((Real.log_le_log hd₀ hdx).trans_eq hxl), ?_⟩
  rw [← add_div]
  exact ⟨(le_div_iff₀ hlog).mpr hb₂, (le_div_iff₀ hlog).mpr hb₃⟩

/-- Sum the four pre-interpolation density powers at a common scale Q. Here a is
the normalized divisor logarithm and b is the normalized divisor-height logarithm. -/
noncomputable def cglDirectDensitySum (Q a b σ ε : ℝ) : ℝ :=
  Q ^ (3 * (1 + a / 3) * (1 - σ) / (1 + σ) + ε) + Q ^ (3 * (1 - b / 2) * (1 - σ) / σ + ε) +
    Q ^ ((21 - 20 * σ) / 6 - b / 2 + ε) +
    Q ^ (15 * (1 - σ) / (3 + 5 * σ) + ε)

/-- In the height-dependent part of the direct strip, a four-term
analytic bound for divisors of size at least the square root of the
modulus suffices for the target density exponent. -/
theorem cgl_adaptive_strip_bound {q T P : ℕ} (hq : 1 < q) (hT : 0 < T)
    (hs : ∀ p ∈ q.primeFactors, p ≤ P) (hgap : Real.log (P : ℝ) ≤ Real.log ((q : ℝ) * T) / 10000)
    {σ C N ε : ℝ} (hl : 7 / 10 ≤ σ) (hu : σ ≤ 4 / 5) (hC : 0 ≤ C)
    (hheight :
      Real.log (P : ℝ) + ((120 - 170 * σ) / 39) * Real.log ((q : ℝ) * T) ≤ Real.log (T : ℝ))
    (hN :
      ∀ d : ℕ,
        d ∣ q →
          Real.log (q : ℝ) / 2 ≤ Real.log (d : ℝ) →
            let Q := (q : ℝ) * T
            let a := Real.log (d : ℝ) / Real.log Q
            let b := a + Real.log (T : ℝ) / Real.log Q
            N ≤ C * cglDirectDensitySum Q a b σ ε) :
    N ≤ (4 * C) * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε) := by
  obtain ⟨d, hd, hlarge, ha, hb₂, hb₃⟩ := cgl_adaptive_divisor_cover hq hT hs hl hgap hheight
  obtain ⟨h₁, h₂, h₃, h₄⟩ := cgl_direct_adaptive_exponents hl hu ha hb₂ hb₃
  have hQ : 1 ≤ (q : ℝ) * T :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (zero_lt_one.trans hq))
      (Nat.one_le_cast.mpr hT)
  have hp {e : ℝ} (he : e ≤ (30 / 13) * (1 - σ)) :
    ((q : ℝ) * T) ^ (e + ε) ≤ ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hQ (add_le_add he le_rfl)
  exact
    (hN d hd hlarge).trans
      ((mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add (add_le_add (hp h₁) (hp h₂)) (hp h₃)) (hp h₄)) hC).trans_eq
        (by ring))

/-- A prime-log gap of at most one ten-thousandth gives the adaptive
height condition for every positive natural height from 1200039/1700000 onwards. -/
theorem cgl_adaptive_height_of_threshold {q T P : ℕ} (hq : 1 < q) (hT : 0 < T)
    (hgap : Real.log (P : ℝ) ≤ Real.log ((q : ℝ) * T) / 10000) {σ : ℝ}
    (hσ : 1200039 / 1700000 ≤ σ) :
    Real.log (P : ℝ) + ((120 - 170 * σ) / 39) * Real.log ((q : ℝ) * T) ≤ Real.log (T : ℝ) := by
  have hT₁ : 1 ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hQ : 1 ≤ (q : ℝ) * T := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hq.le) hT₁
  have h :=
    mul_le_mul_of_nonneg_right (show (120 - 170 * σ) / 39 ≤ -(1 / 10000 : ℝ) by linarith only [hσ])
      (Real.log_nonneg hQ)
  linarith only [hgap, h, Real.log_nonneg hT₁]

/-- At every threshold at least 0.7, a normalized height of at least the
prime-log gap plus 1/39 suffices for the adaptive cover. -/
theorem cgl_adaptive_height_of_log_gap {q T P : ℕ} (hq : 1 < q) (hT : 0 < T)
    (hgap : Real.log (P : ℝ) + Real.log ((q : ℝ) * T) / 39 ≤ Real.log (T : ℝ)) {σ : ℝ}
    (hσ : 7 / 10 ≤ σ) :
    Real.log (P : ℝ) + ((120 - 170 * σ) / 39) * Real.log ((q : ℝ) * T) ≤ Real.log (T : ℝ) := by
  have hQ : 1 ≤ (q : ℝ) * T :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hq.le) (Nat.one_le_cast.mpr hT)
  have h :=
    mul_le_mul_of_nonneg_right (show (120 - 170 * σ) / 39 ≤ 1 / 39 by linarith only [hσ])
      (Real.log_nonneg hQ)
  linarith only [h, hgap]

/-- The Ingham exponent fits the lower-strip budget throughout the band up to
0.7. No smoothness or normalized height condition is required for this comparison. -/
theorem cgl_ingham_power_le {Q σ ε : ℝ} (hQ : 1 ≤ Q) (hσ : σ ≤ 7 / 10) :
    Q ^ (3 * (1 - σ) / (2 - σ) + ε) ≤ Q ^ ((30 / 13) * (1 - σ) + ε) := by
  have h₁ : 0 < 2 - σ := by linarith only [hσ]
  have h₂ : 0 ≤ 1 - σ := by linarith only [hσ]
  apply Real.rpow_le_rpow_of_exponent_le hQ
  apply add_le_add _ le_rfl
  apply (div_le_iff₀ h₁).mpr
  nlinarith only [mul_le_mul_of_nonneg_right
      (show (3 : ℝ) ≤ (30 / 13) * (2 - σ) by linarith only [hσ]) h₂]

/-- The Ingham amplification window makes both terms of the hybrid second
moment fit the power (3(1-\sigma)/(2-\sigma)). -/
theorem ingham_moment_terms_le {Q L σ : ℝ} (hQ : 1 ≤ Q) (hL : 0 < L) (hσ : 1 / 2 ≤ σ)
    (hσ' : σ ≤ 7 / 10) (hl : Q ^ (1 / (2 - σ)) ≤ L) (hu : L ≤ Q ^ (3 / (2 * (2 - σ)))) :
    L ^ (2 - 2 * σ) + Q * L ^ (1 - 2 * σ) ≤ 2 * Q ^ (3 * (1 - σ) / (2 - σ)) := by
  have hQ₀ := zero_lt_one.trans_le hQ
  have hd : 0 < 2 - σ := by linarith only [hσ']
  have h₁ := Real.rpow_le_rpow hL.le hu (show 0 ≤ 2 - 2 * σ by linarith only [hσ'])
  have h₂ :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hQ₀ _) hl
        (show 1 - 2 * σ ≤ 0 by linarith only [hσ]))
      hQ₀.le
  rw [← Real.rpow_mul hQ₀.le,
    show 3 / (2 * (2 - σ)) * (2 - 2 * σ) = 3 * (1 - σ) / (2 - σ)
      by
      rw [← div_div, div_mul_eq_mul_div]
      ring] at h₁
  have he : Q * (Q ^ (1 / (2 - σ))) ^ (1 - 2 * σ) = Q ^ (3 * (1 - σ) / (2 - σ)) := by
    rw [← Real.rpow_mul hQ₀.le]
    calc
      _ = Q ^ (1 : ℝ) * Q ^ (1 / (2 - σ) * (1 - 2 * σ)) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add hQ₀]
        congr 1
        apply mul_right_cancel₀ hd.ne'
        rw [add_mul, mul_right_comm (1 / _), div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne']
        ring
  rw [he] at h₂
  linarith only [h₁, h₂]

/-- The half-spacing coefficient is nonnegative for
nonnegative mass and derivative weights. This allows comparison of
the two moment terms after the separated sampling estimate. -/
private theorem ingham_mass_nonneg {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ 96 * Real.pi * (A + 2 * (1 / 2 : ℝ) ^ 2 * B) / (1 / 2) := by
  exact
    div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num only) Real.pi_pos.le)
        (add_nonneg hA (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hB)))
      (by norm_num only)

/-- On the Ingham amplification window, the fixed-level hybrid second moment
bounds the total number of unit-separated samples by the Ingham power. -/
private theorem ingham_unit_count {q X : ℕ} [NeZero q] (S : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 X)
    {T A σ : ℝ} (hT : 1 ≤ T) (hX : 0 < X) (hσ : 1 / 2 ≤ σ) (hσ' : σ ≤ 7 / 10)
    (hl : ((q : ℝ) * T) ^ (1 / (2 - σ)) ≤ X) (hu : (X : ℝ) ≤ ((q : ℝ) * T) ^ (3 / (2 * (2 - σ))))
    (H : DirichletCharacter ℂ q → Finset ℝ) (hH : ∀ χ, ∀ t ∈ H χ, |t| + 1 / 2 ≤ T)
    (hsep : ∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 1 ≤ |s - t|) (a : ℕ → ℂ) (hA : 0 ≤ A)
    (ha : ∑ n ∈ S, ‖a n‖ ^ 2 ≤ A * X)
    (hlarge :
      ∀ χ, ∀ t ∈ H χ, (X : ℝ) ^ σ ≤ ‖hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) t‖) :
    (∑ χ, (H χ).card : ℕ) ≤
      (384 * Real.pi * A * (1 + Real.log X) ^ 2) * ((q : ℝ) * T) ^ (3 * (1 - σ) / (2 - σ)) := by
  classical
  let Q := (q : ℝ) * T
  let C := 96 * Real.pi * (A + 2 * (1 / 2 : ℝ) ^ 2 * (Real.log X ^ 2 * A)) / (1 / 2)
  let W := Finset.univ.sigma H
  let D (w : Σ _ : DirichletCharacter ℂ q, ℝ) :=
    hybridDirichletPoly S (fun n ↦ a n * w.1 (n : ZMod q)) w.2
  have hQ : 1 ≤ Q :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne q))) hT
  have hC : 0 ≤ C := by exact ingham_mass_nonneg hA (mul_nonneg (sq_nonneg _) hA)
  have hm :=
    separated_moment_of_coeff_energy S hS hT (show (0 : ℝ) < 1 / 2 by norm_num only) H hH
      (by simpa only [show (2 : ℝ) * (1 / 2) = 1 by norm_num only] using hsep) a hA ha
  have hc : (W.card : ℝ) ≤ C * ((X : ℝ) ^ (2 - 2 * σ) + Q * (X : ℝ) ^ (1 - 2 * σ)) :=
    large_samples_of_second_moment W D (Nat.cast_pos.mpr hX)
      (fun w hw ↦ hlarge w.1 w.2 (Finset.mem_sigma.mp hw).2)
      (by simpa only [W, D, C, Q, Finset.sum_sigma] using hm)
  have hs := ingham_moment_terms_le hQ (Nat.cast_pos.mpr hX) hσ hσ' hl hu
  have hlog := Real.log_nonneg (Nat.one_le_cast.mpr hX)
  have hc' : 2 * C ≤ 384 * Real.pi * A * (1 + Real.log X) ^ 2 := by
    dsimp only [C]
    have hp : 0 ≤ 192 * Real.pi * A := mul_nonneg (mul_nonneg (by norm_num only) Real.pi_pos.le) hA
    nlinarith only [mul_nonneg hp hlog, mul_nonneg hp (sq_nonneg (Real.log X))]
  rw [← Finset.card_sigma]
  exact
    (hc.trans (mul_le_mul_of_nonneg_left hs hC)).trans
      ((by rw [← mul_assoc, mul_comm C (2 : ℝ)] : _ ≤ _).trans
        (mul_le_mul_of_nonneg_right hc' (Real.rpow_nonneg (zero_le_one.trans hQ) _)))

/-- The uniform polynomial weight is nonnegative for every real amplitude
and natural depth. Only its square enters the bound, with a positive
multiple of pi, so extra logarithmic factors can be estimated separately. -/
private theorem ingham_poly_weight_nonneg (M : ℝ) (K : ℕ) : 0 ≤ 384 * Real.pi * (M ^ K) ^ 2 := by
  exact mul_nonneg (mul_nonneg (by norm_num only) Real.pi_pos.le) (sq_nonneg _)

/-- The powered coefficient bound is nonnegative whenever the scale is
nonnegative. A square and two real powers give the same weight in the
polynomial and prefix estimates. -/
private theorem ingham_loss_nonneg (M : ℝ) (K : ℕ) {Q : ℝ} (hQ : 0 ≤ Q) (δ : ℝ) :
    0 ≤ (M ^ K) ^ 2 * (Q ^ (2 : ℝ)) ^ δ := by
  exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Real.rpow_nonneg hQ _) _)

/-- For a separated family of large samples below the square-root length, the
classical amplification and hybrid second moment give the Ingham power with
any positive loss. The constant is uniform in the conductor, height, and
base length, with fixed coefficient cap and lower length exponent. -/
theorem ingham_poly_count {A η ε : ℝ} (hA : 0 ≤ A) (hη : 0 < η) (hε : 0 < ε) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {q X : ℕ} [NeZero q] (S : Finset ℕ) (_hS : S ⊆ Finset.Ioc 0 X) {T σ : ℝ} (_hT : 1 ≤ T)
          (_hQ : 1 < (q : ℝ) * T) (_hσ : 1 / 2 ≤ σ) (_hσ' : σ ≤ 7 / 10)
          (_hl : ((q : ℝ) * T) ^ η ≤ X) (_hu : (X : ℝ) ≤ ((q : ℝ) * T) ^ (1 / 2 : ℝ))
          (H : DirichletCharacter ℂ q → Finset ℝ) (_hH : ∀ χ, ∀ t ∈ H χ, |t| + 1 / 2 ≤ T)
          (_hsep : ∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 1 ≤ |s - t|) (a : ℕ → ℂ)
          (_ha : ∀ n ∈ S, ‖a n‖ ≤ A)
          (_hlarge :
            ∀ χ, ∀ t ∈ H χ, (X : ℝ) ^ σ ≤ ‖hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) t‖),
          (∑ χ, (H χ).card : ℕ) ≤ C * ((q : ℝ) * T) ^ (3 * (1 - σ) / (2 - σ) + ε) := by
  let K := max 2 ⌈1 / η⌉₊
  let δ := ε / 6
  have hδ : 0 < δ := div_pos hε (by norm_num only)
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * K : ℝ) / δ)
  have hm₀ : 0 < m :=
    Nat.cast_pos.mp ((div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg K)) hδ.le).trans_lt hm)
  let B : ℝ := NumberTheory.Heilbronn.divisorPowerBoundConstant m
  let b := B ^ (1 / (m : ℝ)) * A
  let M := max 1 b
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hb : 0 ≤ b := mul_nonneg (Real.rpow_nonneg hB _) hA
  refine
    ⟨384 * Real.pi * (M ^ K) ^ 2 * (1 + 1 / δ) ^ 2,
      mul_nonneg (ingham_poly_weight_nonneg M K) (sq_nonneg _), ?_⟩
  intro q X _ S hS T σ hT hQ hσ hσ' hl hu H hH hsep a ha hlarge
  let Q := (q : ℝ) * T
  let α := (1 : ℝ) / (2 - σ)
  have hd : 0 < 2 - σ := by linarith only [hσ']
  have hα : 2 / 3 ≤ α := (le_div_iff₀ hd).mpr (by linarith only [hσ])
  have hα₁ : α ≤ 1 := (div_le_iff₀ hd).mpr (by linarith only [hσ'])
  obtain ⟨k, hk, hkK, hkl, hku⟩ := exists_bounded_amplified_length hQ hη hα hα₁ hl hu
  have hX := Nat.cast_pos.mp ((Real.rpow_pos_of_pos (zero_lt_one.trans hQ) η).trans_le hl)
  let L : ℝ := (X ^ k : ℕ)
  have hL : 1 ≤ L := Nat.one_le_cast.mpr (pow_pos hX k)
  have hll : Q ^ α ≤ L := by simpa only [L, Nat.cast_pow] using hkl
  have hlu : L ≤ Q ^ (3 / (2 * (2 - σ))) := by
    have he : 3 * α / 2 = 3 / (2 * (2 - σ)) := by
      dsimp only [α]
      rw [mul_div_assoc, div_div, mul_comm (2 - σ) 2]
      ring
    rw [he] at hku
    simpa only [L, Nat.cast_pow] using hku
  have hLQ : L ≤ Q ^ (2 : ℝ) :=
    hlu.trans
      (Real.rpow_le_rpow_of_exponent_le hQ.le
        ((div_le_iff₀ (mul_pos zero_lt_two hd)).mpr (by linarith only [hσ'])))
  let D := (B * L) ^ (1 / (m : ℝ))
  have hD : 0 ≤ D := Real.rpow_nonneg (mul_nonneg hB (zero_le_one.trans hL)) _
  obtain ⟨U, hU, f, hf, hf'⟩ :=
    exists_poly_power_coeff_le (q := q) S hS hX a hA hD ha k
      (fun n hn ↦ divisors_card_le_at_cutoff (Finset.mem_Ioc.mp hn).1 (Finset.mem_Ioc.mp hn).2 hm₀)
  have hcount :=
    ingham_unit_count U hU hT (pow_pos hX k) hσ hσ' hll hlu H hH hsep f (sq_nonneg _)
      (coeff_energy_of_norm_le hU hf)
      (by
        intro χ t ht
        rw [hf', norm_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
          mul_comm (k : ℝ), Real.rpow_mul_natCast (Nat.cast_nonneg _)]
        exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hlarge χ t ht) k)
  have hmk : (2 * k : ℝ) / m ≤ δ := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hm₀)).mpr
    have h := (div_le_iff₀ hδ).mp hm.le
    exact
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkK) zero_le_two).trans h).trans_eq
        (mul_comm _ _)
  have hcoef := powered_divisor_loss_le (A := A) hL hLQ hB hmk
  have hlog := log_sampling_loss_le hL hLQ hδ
  have hpow : b ^ k ≤ M ^ K :=
    (pow_le_pow_left₀ hb (le_max_right _ _) k).trans (pow_le_pow_right₀ (le_max_left _ _) hkK)
  have hcoef' : ((D * A) ^ k) ^ 2 ≤ (M ^ K) ^ 2 * (Q ^ (2 : ℝ)) ^ δ :=
    hcoef.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hb _) hpow 2)
        (Real.rpow_nonneg (Real.rpow_nonneg (zero_le_one.trans hQ.le) _) _))
  have hlog' := pow_le_pow_left₀ (by linarith only [Real.log_nonneg hL] : 0 ≤ 1 + Real.log L) hlog 2
  refine hcount.trans ?_
  have hprod :=
    mul_le_mul hcoef' hlog' (sq_nonneg _) (ingham_loss_nonneg M K (zero_le_one.trans hQ.le) δ)
  have hfinal :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod
        (show 0 ≤ 384 * Real.pi from mul_nonneg (by norm_num only) Real.pi_pos.le))
      (Real.rpow_nonneg (zero_le_one.trans hQ.le) (3 * (1 - σ) / (2 - σ)))
  have hε' : 2 * δ + 2 * (2 * δ) = ε := by
    dsimp only [δ]; ring
  convert hfinal using 1
  · ring
  · rw [← Real.rpow_mul (zero_le_one.trans hQ.le), mul_pow, ← Real.rpow_natCast (Q ^ _), ←
      Real.rpow_mul (zero_le_one.trans hQ.le)]
    have hzero := zero_lt_one.trans hQ
    rw [show 3 * (1 - σ) / (2 - σ) + ε = 2 * δ + 2 * (2 * δ) + 3 * (1 - σ) / (2 - σ) by
        linarith only [hε'],
      Real.rpow_add hzero, Real.rpow_add hzero]
    norm_num only [Nat.cast_ofNat]
    rw [mul_comm (2 * δ) 2]
    ring

private theorem ingham_log_depth_le {X : ℕ} (hX : 0 < X) {L : ℝ} (hXL : (X : ℝ) ≤ L) :
    (Nat.log 2 X : ℝ) + 2 ≤ (2 + 1 / Real.log 2) * (1 + Real.log L) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num only)
  have hL : 1 ≤ L := (Nat.one_le_cast.mpr hX).trans hXL
  have hpow : ((2 : ℝ) ^ Nat.log 2 X) ≤ L := by
    exact (by exact_mod_cast Nat.pow_log_le_self 2 hX.ne' : (2 : ℝ) ^ Nat.log 2 X ≤ X).trans hXL
  have hlog := Real.log_le_log (pow_pos (by norm_num only : (0 : ℝ) < 2) _) hpow
  rw [Real.log_pow] at hlog
  have hb : (Nat.log 2 X : ℝ) ≤ Real.log L / Real.log 2 := (le_div_iff₀ h2).mpr hlog
  have hn := Real.log_nonneg hL
  have hc := one_div_pos.mpr h2
  rw [div_eq_mul_inv] at hb hc ⊢
  simp only [one_mul] at hc ⊢
  nlinarith only [hb, hn, hc]

private theorem ingham_unit_prefix_count {q X k : ℕ} [NeZero q] (W : Finset ℕ)
    (hW : W ⊆ Finset.Ioc 0 X) (hX : 0 < X) (hk : 0 < k) {T σ A D : ℝ} (hT : 1 ≤ T) (hA : 0 ≤ A)
    (hD : 0 ≤ D) (hσ : 1 / 2 ≤ σ) (hσ' : σ ≤ 7 / 10)
    (hl : ((q : ℝ) * T) ^ (1 / (2 - σ)) ≤ (X ^ k : ℕ))
    (hu : ((X ^ k : ℕ) : ℝ) ≤ ((q : ℝ) * T) ^ (3 / (2 * (2 - σ))))
    (H : DirichletCharacter ℂ q → Finset ℝ) (hH : ∀ χ, ∀ t ∈ H χ, |t| + 1 / 2 ≤ T)
    (hsep : ∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 1 ≤ |s - t|) (a : ℕ → ℂ) (ha : ∀ n ∈ W, ‖a n‖ ≤ A)
    (hd : ∀ n ∈ Finset.Ioc 0 (X ^ k), (n.divisors.card : ℝ) ≤ D)
    (f : DirichletCharacter ℂ q → ℝ → ℕ)
    (hlarge :
      ∀ χ,
        ∀ t ∈ H χ,
          (X : ℝ) ^ σ ≤
            ‖hybridDirichletPoly (W.filter (fun n ↦ n < f χ t)) (fun n ↦ a n * χ (n : ZMod q)) t‖) :
    let L : ℝ := (X ^ k : ℕ)
    ((∑ χ, (H χ).card : ℕ) : ℝ) ≤
      (384 * Real.pi * ((D * A) ^ k) ^ 2 * (2 + 1 / Real.log 2) ^ (2 * k) *
          (1 + Real.log L) ^ (2 * k + 2)) *
        ((q : ℝ) * T) ^ (3 * (1 - σ) / (2 - σ)) := by
  intro L
  let Q := (q : ℝ) * T
  let d := Nat.log 2 X + 1
  have hpad : X < 2 ^ d := Nat.lt_pow_succ_log_self (by decide) X
  have hQ : 1 ≤ Q :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne q))) hT
  have hL : 1 ≤ L := Nat.one_le_cast.mpr (pow_pos hX k)
  have hXL : (X : ℝ) ≤ L :=
    Nat.cast_le.mpr (by simpa only [pow_one] using pow_le_pow_right₀ hX (Nat.succ_le_of_lt hk))
  have he : k - 1 + 1 = k := Nat.sub_add_cancel hk
  let g (χ : DirichletCharacter ℂ q) (t : ℝ) := min (2 ^ d) (f χ t)
  have hg (χ : DirichletCharacter ℂ q) (t : ℝ) :
    W.filter (fun n ↦ n < f χ t) = W.filter (fun n ↦ n < g χ t) := by
    ext n
    refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
    · obtain ⟨hn, hf⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hn, lt_min (((Finset.mem_Ioc.mp (hW hn)).2).trans_lt hpad) hf⟩
    · obtain ⟨hn, hf⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hn, hf.trans_le (min_le_right _ _)⟩
  have hm :=
    cgl_hybrid_power_prefix_count W hW hX d
      (fun n hn ↦ Finset.mem_range.mpr ((Finset.mem_Ioc.mp (hW hn)).2.trans_lt hpad)) a (k - 1) hA
      hD ha (by rwa [he]) hT (show (0 : ℝ) < 1 / 2 by norm_num only) H hH
      (by simpa only [show (2 : ℝ) * (1 / 2) = 1 by norm_num only] using hsep) g
      (fun _ _ _ ↦ min_le_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) σ)
      (fun χ t ht ↦ by
        rw [← hg]; exact hlarge χ t ht)
  simp only [he] at hm
  have hv : ((X : ℝ) ^ σ) ^ (2 * k) = L ^ (2 * σ) := by
    dsimp only [L]
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ←
      Real.rpow_natCast (X : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_mul]
    congr 1
    norm_num only [Nat.cast_ofNat]
    ring
  rw [hv] at hm
  let P :=
    ((d : ℝ) + 1) ^ (2 * k) *
      (96 * Real.pi * (1 + 2 * (1 / 2 : ℝ) ^ 2 * Real.log L ^ 2) / (1 / 2)) *
      ((D * A) ^ k * A ^ k)
  have hDA := mul_nonneg (pow_nonneg (mul_nonneg hD hA) k) (pow_nonneg hA k)
  have hmass := ingham_mass_nonneg zero_le_one (sq_nonneg (Real.log L))
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_add_one_pos d).le _) hmass) hDA
  have hcount : ((∑ χ, (H χ).card : ℕ) : ℝ) ≤ P * (L ^ (2 - 2 * σ) + Q * L ^ (1 - 2 * σ)) := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _)).mpr at hm
    refine hm.trans_eq ?_
    dsimp only [P, Q]
    have hL₀ := zero_lt_one.trans_le hL
    rw [Real.rpow_sub hL₀, Real.rpow_sub hL₀, Real.rpow_one, Real.rpow_two]
    ring
  have hC : 1 ≤ 2 + 1 / Real.log (2 : ℝ) := by
    have h := one_div_pos.mpr (Real.log_pos (by norm_num only : (1 : ℝ) < 2))
    linarith only [h]
  have hdepth : (d : ℝ) + 1 ≤ (2 + 1 / Real.log 2) * (1 + Real.log L) := by
    dsimp only [d]
    rw [Nat.cast_add, Nat.cast_one, add_assoc, show (1 + 1 : ℝ) = 2 by norm_num only]
    exact ingham_log_depth_le hX hXL
  have hP' :
    P ≤
      192 * Real.pi * ((D * A) ^ k) ^ 2 * (2 + 1 / Real.log 2) ^ (2 * k) *
        (1 + Real.log L) ^ (2 * k + 2) := by
    have hlog := Real.log_nonneg hL
    have hdepth' := pow_le_pow_left₀ (Nat.cast_add_one_pos d).le hdepth (2 * k)
    have hs : 1 + 2 * (1 / 2 : ℝ) ^ 2 * Real.log L ^ 2 ≤ (1 + Real.log L) ^ 2 := by
      nlinarith only [hlog, sq_nonneg (Real.log L)]
    have hcoef : (D * A) ^ k * A ^ k ≤ ((D * A) ^ k) ^ 2 := by
      have hD₁ : 1 ≤ D := by
        have h := hd 1 (Finset.mem_Ioc.mpr ⟨Nat.zero_lt_one, pow_pos hX k⟩)
        simpa only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one] using h
      rw [sq]
      exact
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA (le_mul_of_one_le_left hA hD₁) _)
          (pow_nonneg (mul_nonneg hD hA) _)
    have hpi := mul_nonneg (by norm_num only : (0 : ℝ) ≤ 192) Real.pi_pos.le
    have hdlog :=
      pow_nonneg (mul_nonneg (zero_le_one.trans hC) (add_nonneg zero_le_one hlog)) (2 * k)
    have hm :=
      mul_le_mul hdepth'
        (show
          (96 * Real.pi * (1 + 2 * (1 / 2 : ℝ) ^ 2 * Real.log L ^ 2) / (1 / 2)) ≤
            192 * Real.pi * (1 + Real.log L) ^ 2
          from by
          convert mul_le_mul_of_nonneg_left hs hpi using 1
          ring)
        hmass hdlog
    refine (mul_le_mul hm hcoef hDA (mul_nonneg hdlog (mul_nonneg hpi (sq_nonneg _)))).trans_eq ?_
    rw [mul_pow, pow_add]
    ring
  have hterms := ingham_moment_terms_le hQ (zero_lt_one.trans_le hL) hσ hσ' hl hu
  refine hcount.trans ((mul_le_mul_of_nonneg_left hterms hP).trans ?_)
  convert
    mul_le_mul_of_nonneg_right hP'
      (mul_nonneg zero_le_two
        (Real.rpow_nonneg (zero_le_one.trans hQ) (3 * (1 - σ) / (2 - σ)))) using
    1
  ring

/-- The separated large-value count permits a different prefix endpoint at
each sample. The dyadic partition loss is absorbed into the arbitrary power
loss in the Ingham exponent. -/
theorem ingham_prefix_count {A η ε : ℝ} (hA : 0 ≤ A) (hη : 0 < η) (hε : 0 < ε) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {q X : ℕ} [NeZero q] (S : Finset ℕ) (_hS : S ⊆ Finset.Ioc 0 X) {T σ : ℝ} (_hT : 1 ≤ T)
          (_hQ : 1 < (q : ℝ) * T) (_hσ : 1 / 2 ≤ σ) (_hσ' : σ ≤ 7 / 10)
          (_hl : ((q : ℝ) * T) ^ η ≤ X) (_hu : (X : ℝ) ≤ ((q : ℝ) * T) ^ (1 / 2 : ℝ))
          (H : DirichletCharacter ℂ q → Finset ℝ) (_hH : ∀ χ, ∀ t ∈ H χ, |t| + 1 / 2 ≤ T)
          (_hsep : ∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 1 ≤ |s - t|) (a : ℕ → ℂ)
          (_ha : ∀ n ∈ S, ‖a n‖ ≤ A) (f : DirichletCharacter ℂ q → ℝ → ℕ)
          (_hlarge :
            ∀ χ,
              ∀ t ∈ H χ,
                (X : ℝ) ^ σ ≤
                  ‖hybridDirichletPoly (S.filter (fun n ↦ n < f χ t)) (fun n ↦ a n * χ (n : ZMod q))
                      t‖),
          (∑ χ, (H χ).card : ℕ) ≤ C * ((q : ℝ) * T) ^ (3 * (1 - σ) / (2 - σ) + ε) := by
  let K := max 2 ⌈1 / η⌉₊
  let δ := ε / (4 * (K : ℝ) + 6)
  have hden : 0 < 4 * (K : ℝ) + 6 :=
    add_pos_of_nonneg_of_pos (mul_nonneg zero_le_four (Nat.cast_nonneg _)) (by norm_num only)
  have hδ : 0 < δ := div_pos hε hden
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * K : ℝ) / δ)
  have hm₀ : 0 < m :=
    Nat.cast_pos.mp ((div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg K)) hδ.le).trans_lt hm)
  let B : ℝ := NumberTheory.Heilbronn.divisorPowerBoundConstant m
  let b := B ^ (1 / (m : ℝ)) * A
  let M := max 1 b
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hb : 0 ≤ b := mul_nonneg (Real.rpow_nonneg hB _) hA
  let C : ℝ := 2 + 1 / Real.log 2
  have hC₀ : 0 ≤ C := by
    exact add_nonneg zero_le_two (div_nonneg zero_le_one (Real.log_nonneg (by norm_num only)))
  refine
    ⟨384 * Real.pi * (M ^ K) ^ 2 * C ^ (2 * K) * (1 + 1 / δ) ^ (2 * K + 2),
      mul_nonneg (mul_nonneg (ingham_poly_weight_nonneg M K) (pow_nonneg hC₀ _))
        (pow_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_one hδ.le)) _),
      ?_⟩
  intro q X _ W hW T σ hT hQ hσ hσ' hl hu H hH hsep a ha f hlarge
  let Q := (q : ℝ) * T
  let α := (1 : ℝ) / (2 - σ)
  have hd : 0 < 2 - σ := by linarith only [hσ']
  have hα : 2 / 3 ≤ α := (le_div_iff₀ hd).mpr (by linarith only [hσ])
  have hα₁ : α ≤ 1 := (div_le_iff₀ hd).mpr (by linarith only [hσ'])
  obtain ⟨k, hk, hkK, hkl, hku⟩ := exists_bounded_amplified_length hQ hη hα hα₁ hl hu
  have hX := Nat.cast_pos.mp ((Real.rpow_pos_of_pos (zero_lt_one.trans hQ) η).trans_le hl)
  let L : ℝ := (X ^ k : ℕ)
  have hL : 1 ≤ L := Nat.one_le_cast.mpr (pow_pos hX k)
  have hll : Q ^ α ≤ L := by simpa only [L, Nat.cast_pow] using hkl
  have hlu : L ≤ Q ^ (3 / (2 * (2 - σ))) := by
    have he : 3 * α / 2 = 3 / (2 * (2 - σ)) := by
      dsimp only [α]
      rw [mul_div_assoc, div_div, mul_comm (2 - σ) 2]
      ring
    rw [he] at hku
    simpa only [L, Nat.cast_pow] using hku
  have hLQ : L ≤ Q ^ (2 : ℝ) :=
    hlu.trans
      (Real.rpow_le_rpow_of_exponent_le hQ.le
        ((div_le_iff₀ (mul_pos zero_lt_two hd)).mpr (by linarith only [hσ'])))
  let D := (B * L) ^ (1 / (m : ℝ))
  have hD : 0 ≤ D := Real.rpow_nonneg (mul_nonneg hB (zero_le_one.trans hL)) _
  have hcount :=
    ingham_unit_prefix_count W hW hX hk hT hA hD hσ hσ' hll hlu H hH hsep a ha
      (fun n hn ↦ divisors_card_le_at_cutoff (Finset.mem_Ioc.mp hn).1 (Finset.mem_Ioc.mp hn).2 hm₀)
      f hlarge
  have hmk : (2 * k : ℝ) / m ≤ δ := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hm₀)).mpr
    have h := (div_le_iff₀ hδ).mp hm.le
    exact
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkK) zero_le_two).trans h).trans_eq
        (mul_comm _ _)
  have hcoef := powered_divisor_loss_le (A := A) hL hLQ hB hmk
  have hlog := log_sampling_loss_le hL hLQ hδ
  have hpow : b ^ k ≤ M ^ K :=
    (pow_le_pow_left₀ hb (le_max_right _ _) k).trans (pow_le_pow_right₀ (le_max_left _ _) hkK)
  have hcoef' : ((D * A) ^ k) ^ 2 ≤ (M ^ K) ^ 2 * (Q ^ (2 : ℝ)) ^ δ :=
    hcoef.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hb _) hpow 2)
        (Real.rpow_nonneg (Real.rpow_nonneg (zero_le_one.trans hQ.le) _) _))
  have hC : 1 ≤ C := by
    dsimp only [C]
    have h := one_div_pos.mpr (Real.log_pos (by norm_num only : (1 : ℝ) < 2))
    linarith only [h]
  have hkn : 2 * k ≤ 2 * K := Nat.mul_le_mul_left _ hkK
  have hlog' :
    (1 + Real.log L) ^ (2 * k + 2) ≤ (1 + 1 / δ) ^ (2 * K + 2) * (Q ^ (2 * δ)) ^ (2 * K + 2) := by
    refine
      (pow_le_pow_right₀ (by linarith only [Real.log_nonneg hL] : 1 ≤ 1 + Real.log L)
            (Nat.add_le_add_right hkn 2)).trans
        ?_
    rw [← mul_pow, Real.rpow_mul (zero_le_one.trans hQ.le)]
    exact pow_le_pow_left₀ (by linarith only [Real.log_nonneg hL]) hlog _
  have hLoss := ingham_loss_nonneg M K (zero_le_one.trans hQ.le) δ
  have hh :=
    mul_le_mul (mul_le_mul hcoef' (pow_le_pow_right₀ hC hkn) (pow_nonneg hC₀ _) hLoss) hlog'
      (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hL)) _)
      (mul_nonneg hLoss (pow_nonneg hC₀ _))
  have hfinal :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh
        (show 0 ≤ 384 * Real.pi from mul_nonneg (by norm_num only) Real.pi_pos.le))
      (Real.rpow_nonneg (zero_le_one.trans hQ.le) (3 * (1 - σ) / (2 - σ)))
  refine hcount.trans ?_
  have hQ₀ := zero_lt_one.trans hQ
  have hε' : 2 * δ + 2 * δ * ((2 * K + 2 : ℕ) : ℝ) = ε := by
    push_cast
    dsimp only [δ]
    apply mul_right_cancel₀ hden.ne'
    rw [add_mul, mul_assoc 2, div_mul_cancel₀ _ hden.ne', mul_right_comm (2 * (ε / _)), mul_assoc 2,
      div_mul_cancel₀ _ hden.ne']
    ring
  convert hfinal using 1
  · change
      384 * Real.pi * ((D * A) ^ k) ^ 2 * C ^ (2 * k) * (1 + Real.log L) ^ (2 * k + 2) * Q ^ _ = _
    ring
  · rw [show
        3 * (1 - σ) / (2 - σ) + ε = 2 * δ + 2 * δ * ((2 * K + 2 : ℕ) : ℝ) + 3 * (1 - σ) / (2 - σ) by
        linarith only [hε'],
      Real.rpow_add hQ₀, Real.rpow_add hQ₀]
    rw [← Real.rpow_mul hQ₀.le, ← Real.rpow_natCast (Q ^ (2 * δ)), ← Real.rpow_mul hQ₀.le]
    ring

/-- The Ingham exponent changes by at most twice the change in the real-part
threshold below 0.7. This absorbs a small power loss in detection. -/
theorem ingham_power_perturb_le {σ τ : ℝ} (hτσ : τ ≤ σ) (hσ : σ ≤ 7 / 10) :
    3 * (1 - τ) / (2 - τ) ≤ 3 * (1 - σ) / (2 - σ) + 2 * (σ - τ) := by
  have h₁ : 0 < 2 - τ := by linarith only [hτσ, hσ]
  have h₂ : 0 < 2 - σ := by linarith only [hσ]
  have hd : (3 : ℝ) ≤ 2 * ((2 - τ) * (2 - σ)) := by
    have hm :=
      mul_le_mul (show (13 / 10 : ℝ) ≤ 2 - τ by linarith only [hτσ, hσ])
        (show (13 / 10 : ℝ) ≤ 2 - σ by linarith only [hσ]) (by norm_num only) h₁.le
    linarith only [hm]
  have he :
    3 * (1 - τ) / (2 - τ) - 3 * (1 - σ) / (2 - σ) = (3 * (σ - τ)) / ((2 - τ) * (2 - σ)) := by
    rw [div_sub_div _ _ h₁.ne' h₂.ne']
    congr 1
    ring
  have hb : (3 * (σ - τ)) / ((2 - τ) * (2 - σ)) ≤ 2 * (σ - τ) :=
    (div_le_iff₀ (mul_pos h₁ h₂)).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hτσ)])
  linarith only [he, hb]

/-- The class-I large-value count fits the AGP lower-strip exponent up to 0.7,
even when the detecting polynomial has lost a small power of its length.
This supplies the large-value part of the Ingham input after sample selection. -/
theorem ingham_detected_count {A η ε : ℝ} (hA : 0 ≤ A) (hη : 0 < η) (hε : 0 < ε) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {q X : ℕ} [NeZero q] (S : Finset ℕ) (_hS : S ⊆ Finset.Ioc 0 X) {T σ : ℝ} (_hT : 1 ≤ T)
          (_hQ : 1 < (q : ℝ) * T) (_hσ : 1 / 2 + ε / 4 ≤ σ) (_hσ' : σ ≤ 7 / 10)
          (_hl : ((q : ℝ) * T) ^ η ≤ X) (_hu : (X : ℝ) ≤ ((q : ℝ) * T) ^ (1 / 2 : ℝ))
          (H : DirichletCharacter ℂ q → Finset ℝ) (_hH : ∀ χ, ∀ t ∈ H χ, |t| + 1 / 2 ≤ T)
          (_hsep : ∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 1 ≤ |s - t|) (a : ℕ → ℂ)
          (_ha : ∀ n ∈ S, ‖a n‖ ≤ A) (f : DirichletCharacter ℂ q → ℝ → ℕ)
          (_hlarge :
            ∀ χ,
              ∀ t ∈ H χ,
                (X : ℝ) ^ (σ - ε / 4) ≤
                  ‖hybridDirichletPoly (S.filter (fun n ↦ n < f χ t)) (fun n ↦ a n * χ (n : ZMod q))
                      t‖),
          (∑ χ, (H χ).card : ℕ) ≤ C * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε) := by
  obtain ⟨C, hC, hcount⟩ := ingham_prefix_count hA hη (half_pos hε)
  refine ⟨C, hC, ?_⟩
  intro q X _ S hS T σ hT hQ hσ hσ' hl hu H hH hsep a ha f hlarge
  let τ := σ - ε / 4
  have hτ : 1 / 2 ≤ τ := by
    dsimp only [τ]; linarith only [hσ]
  have hτσ : τ ≤ σ := sub_le_self _ (div_nonneg hε.le zero_le_four)
  have hb := hcount S hS hT hQ hτ (hτσ.trans hσ') hl hu H hH hsep a ha f hlarge
  refine hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ.le ?_) hC)
  have hperturb := ingham_power_perturb_le hτσ hσ'
  have hbase : 3 * (1 - σ) / (2 - σ) ≤ (30 / 13) * (1 - σ) := by
    apply (div_le_iff₀ (show 0 < 2 - σ by linarith only [hσ'])).mpr
    nlinarith only [mul_le_mul_of_nonneg_right
        (show (3 : ℝ) ≤ (30 / 13) * (2 - σ) by linarith only [hσ'])
        (show 0 ≤ 1 - σ by linarith only [hσ'])]
  dsimp only [τ] at hperturb ⊢
  linarith only [hperturb, hbase]

/-- A small increase in the sampling height absorbs a power enlargement of the
square-root cutoff. This admits logarithmic factors in the detector length while
retaining the AGP exponent and an arbitrary small total power loss. -/
theorem ingham_count_with_length_slack {A η ε : ℝ} (hA : 0 ≤ A) (hη : 0 < η) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {q X : ℕ} [NeZero q] (S : Finset ℕ) (_hS : S ⊆ Finset.Ioc 0 X) {T σ : ℝ} (_hT : 1 ≤ T)
          (_hQ : 1 < (q : ℝ) * T) (_hσ : 1 / 2 + ε / 8 ≤ σ) (_hσ' : σ ≤ 7 / 10)
          (_hl : ((q : ℝ) * T) ^ η ≤ X) (_hu : (X : ℝ) ≤ ((q : ℝ) * T) ^ (1 / 2 + ε / 16))
          (H : DirichletCharacter ℂ q → Finset ℝ) (_hH : ∀ χ, ∀ t ∈ H χ, |t| + 1 / 2 ≤ T)
          (_hsep : ∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 1 ≤ |s - t|) (a : ℕ → ℂ)
          (_ha : ∀ n ∈ S, ‖a n‖ ≤ A) (f : DirichletCharacter ℂ q → ℝ → ℕ)
          (_hlarge :
            ∀ χ,
              ∀ t ∈ H χ,
                (X : ℝ) ^ (σ - ε / 8) ≤
                  ‖hybridDirichletPoly (S.filter (fun n ↦ n < f χ t)) (fun n ↦ a n * χ (n : ZMod q))
                      t‖),
          (∑ χ, (H χ).card : ℕ) ≤ C * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε) := by
  let κ := ε / 8
  have hκ : 0 < κ := div_pos hε (by norm_num only)
  have hκ' : 0 < 1 + κ := by linarith only [hκ]
  obtain ⟨C, hC, hcount⟩ := ingham_detected_count hA (div_pos hη hκ') (half_pos hε)
  refine ⟨C, hC, ?_⟩
  intro q X _ S hS T σ hT hQ hσ hσ' hl hu H hH hsep a ha f hlarge
  let Q := (q : ℝ) * T
  let T' := T * Q ^ κ
  have hT' : T ≤ T' := le_mul_of_one_le_right (zero_le_one.trans hT) (Real.one_le_rpow hQ.le hκ.le)
  have hscale : (q : ℝ) * T' = Q ^ (1 + κ) := by
    dsimp only [T']
    rw [← mul_assoc, Real.rpow_add (zero_lt_one.trans hQ), Real.rpow_one]
  have hQ' : 1 < (q : ℝ) * T' := by
    rw [hscale]
    exact Real.one_lt_rpow hQ hκ'
  have hl' : ((q : ℝ) * T') ^ (η / (1 + κ)) ≤ X := by
    rwa [hscale, ← Real.rpow_mul (zero_le_one.trans hQ.le), mul_div_cancel₀ η hκ'.ne']
  have hu' : (X : ℝ) ≤ ((q : ℝ) * T') ^ (1 / 2 : ℝ) := by
    rw [hscale, ← Real.rpow_mul (zero_le_one.trans hQ.le)]
    convert hu using 2
    dsimp only [κ]
    ring
  have hs : ε / 2 / 4 = ε / 8 := by ring
  have h :=
    hcount S hS (hT.trans hT') hQ' (by rwa [hs]) hσ' hl' hu' H (fun χ t ht ↦ (hH χ t ht).trans hT')
      hsep a ha f (by rwa [hs])
  rw [hscale, ← Real.rpow_mul (zero_le_one.trans hQ.le)] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ.le ?_) hC)
  have he : (30 / 13) * (1 - σ) + ε / 2 ≤ 4 := by linarith only [hσ, hε.le, hε₁]
  dsimp only [κ]
  nlinarith only [mul_le_mul_of_nonneg_left he (div_nonneg hε.le (by norm_num only : (0 : ℝ) ≤ 8))]

/-- Keep one occurrence per occupied character-height bin and keep the larger
of the two parity classes of bins. A bin multiplicity cap of B then costs at
most 2B in cardinality, including when several occurrences have the same height. -/
theorem unit_spaced_bin_selection {ι κ : Type*} [DecidableEq κ] (S : Finset ι) (label : ι → κ)
    (height : ι → ℝ) (B : ℕ)
    (hB : ∀ χ : κ, ∀ j : ℤ, (S.filter (fun o ↦ label o = χ ∧ ⌊height o⌋ = j)).card ≤ B) :
    ∃ U ⊆ S,
      S.card ≤ 2 * B * U.card ∧
        ∀ x ∈ U, ∀ y ∈ U, label x = label y → x ≠ y → 1 ≤ |height x - height y| := by
  classical
  let key (o : ι) : κ × ℤ := (label o, ⌊height o⌋)
  let V := S.image key
  have hV : S.card ≤ V.card * B := by
    rw [Finset.card_eq_sum_card_image key S]
    calc
      _ ≤ ∑ a ∈ V, B := by
        apply Finset.sum_le_sum
        rintro ⟨χ, j⟩ _
        simpa only [key, Prod.mk.injEq] using hB χ j
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  have hrep (a : V) : ∃ o ∈ S, key o = a.val := Finset.mem_image.mp a.property
  choose rep hrepS hrepKey using hrep
  let e : V ↪ ι :=
    ⟨rep, fun a b hab ↦ Subtype.ext ((hrepKey a).symm.trans ((congrArg key hab).trans (hrepKey b)))⟩
  let W₀ := V.attach.filter (fun a ↦ a.val.2 % 2 = 0)
  let W₁ := V.attach.filter (fun a ↦ ¬a.val.2 % 2 = 0)
  have hv : W₀.card + W₁.card = V.card := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_attach]
  have hW : ∃ W : Finset V, V.card ≤ 2 * W.card ∧ ∀ a ∈ W, ∀ b ∈ W, a.val.2 % 2 = b.val.2 % 2 := by
    by_cases h : W₁.card ≤ W₀.card
    · refine ⟨W₀, ?_, fun a ha b hb ↦ ?_⟩
      · rw [← hv, two_mul]
        exact Nat.add_le_add_left h _
      exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    · refine ⟨W₁, ?_, fun a ha b hb ↦ ?_⟩
      · rw [← hv, two_mul]
        exact Nat.add_le_add_right (le_of_not_ge h) _
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact
        ((Int.emod_two_eq_zero_or_one _).resolve_left ha').trans
          ((Int.emod_two_eq_zero_or_one _).resolve_left hb').symm
  obtain ⟨W, hcard, hparity⟩ := hW
  refine ⟨W.map e, ?_, ?_, ?_⟩
  · intro o ho
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp ho
    exact hrepS a
  · rw [Finset.card_map]
    exact hV.trans ((Nat.mul_le_mul_right B hcard).trans_eq (by ring))
  · intro x hx y hy hlabel hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    change label (rep a) = label (rep b) at hlabel
    change rep a ≠ rep b at hne
    have hka := hrepKey a
    have hkb := hrepKey b
    have ha' : ⌊height (rep a)⌋ = a.val.2 := congrArg Prod.snd hka
    have hb' : ⌊height (rep b)⌋ = b.val.2 := congrArg Prod.snd hkb
    have hpar := hparity a ha b hb
    have hbin : a.val.2 ≠ b.val.2 := by
      intro he
      apply hne
      congr 1
      apply Subtype.ext
      exact Prod.ext ((congrArg Prod.fst hka).symm.trans (hlabel.trans (congrArg Prod.fst hkb))) he
    change 1 ≤ |height (rep a) - height (rep b)|
    have gap {i j : ℤ} (hlt : i < j) (heq : i % 2 = j % 2) : i + 2 ≤ j :=
      le_sub_iff_add_le'.mp (Int.le_of_dvd (sub_pos.mpr hlt) (Int.modEq_iff_dvd.mp heq))
    rcases lt_or_gt_of_ne hbin with h | h
    · have hgap := gap h hpar
      have hg : (a.val.2 : ℝ) + 2 ≤ (b.val.2 : ℝ) := by exact_mod_cast hgap
      have h₁ := Int.lt_floor_add_one (height (rep a))
      have h₂ := Int.floor_le (height (rep b))
      rw [ha'] at h₁
      rw [hb'] at h₂
      exact
        (by linarith only [hg, h₁, h₂] : 1 ≤ -(height (rep a) - height (rep b))).trans
          (neg_le_abs _)
    · have hgap := gap h hpar.symm
      have hg : (b.val.2 : ℝ) + 2 ≤ (a.val.2 : ℝ) := by exact_mod_cast hgap
      have h₁ := Int.floor_le (height (rep a))
      have h₂ := Int.lt_floor_add_one (height (rep b))
      rw [ha'] at h₁
      rw [hb'] at h₂
      exact
        (by linarith only [hg, h₁, h₂] : 1 ≤ height (rep a) - height (rep b)).trans (le_abs_self _)

/-- A labelled separated set of occurrences gives finite sample heights
for each label, preserving cardinality and every selected height. -/
private theorem unit_spaced_height_family {ι κ : Type*} [Fintype κ] (U : Finset ι) (label : ι → κ)
    (height : ι → ℝ)
    (hsep : ∀ x ∈ U, ∀ y ∈ U, label x = label y → x ≠ y → 1 ≤ |height x - height y|) :
    ∃ H : κ → Finset ℝ,
      (∑ χ, (H χ).card) = U.card ∧
        (∀ χ, ∀ t ∈ H χ, ∃ o ∈ U, label o = χ ∧ height o = t) ∧
        ∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 1 ≤ |s - t| := by
  classical
  let V (χ : κ) := U.filter (fun o ↦ label o = χ)
  let H (χ : κ) := (V χ).image height
  have hm (χ : κ) (t : ℝ) : t ∈ H χ → ∃ o ∈ U, label o = χ ∧ height o = t := by
    intro ht
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨o, (Finset.mem_filter.mp ho).1, (Finset.mem_filter.mp ho).2, rfl⟩
  refine ⟨H, ?_, hm, ?_⟩
  · rw [Finset.card_eq_sum_card_fiberwise (f := label) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro χ _
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    obtain ⟨hxU, hxχ⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyU, hyχ⟩ := Finset.mem_filter.mp hy
    by_contra hne
    have h := hsep x hxU y hyU (hxχ.trans hyχ.symm) hne
    rw [hxy, sub_self, abs_zero] at h
    exact (not_le_of_gt zero_lt_one) h
  · intro χ s hs t ht hst
    obtain ⟨x, hx, hxχ, rfl⟩ := hm χ s hs
    obtain ⟨y, hy, hyχ, rfl⟩ := hm χ t ht
    exact hsep x hx y hy (hxχ.trans hyχ.symm) (fun h ↦ hst (congrArg height h))

/-- A bound on separated detecting prefixes counts all indexed
occurrences, with a factor for local multiplicity and a factor for
the number of dyadic blocks. The estimate on prefixes is arbitrary. -/
private theorem cgl_count_by_block {q : ℕ} [NeZero q] {ι j : Type} {prim : Prop}
    {support : ℕ → Finset ℕ} (S : Finset ι) (J : Finset j) (block : ι → j)
    (label : ι → DirichletCharacter ℂ q) (height : ι → ℝ)
    (hprim : prim → ∀ o ∈ S, (label o).IsPrimitive) (hJ : ∀ o ∈ S, block o ∈ J) {T τ L U A V : ℝ}
    (hheight : ∀ o ∈ S, |height o| + 1 / 2 ≤ T) (B : ℕ)
    (hB :
      ∀ χ : DirichletCharacter ℂ q,
        ∀ z : ℤ, (by classical exact (S.filter (fun o ↦ label o = χ ∧ ⌊height o⌋ = z)).card ≤ B))
    (hdet :
      ∀ z ∈ J,
        ∃ (X : ℕ) (I : Finset ℕ) (a : ℕ → ℂ) (f : ι → ℕ),
          I ⊆ support X ∧
            L ≤ X ∧
            (X : ℝ) ≤ U ∧
            (∀ n ∈ I, ‖a n‖ ≤ A) ∧
            ∀ o ∈ S,
              block o = z →
                (X : ℝ) ^ τ ≤
                  ‖hybridDirichletPoly (I.filter (fun n ↦ n < f o))
                      (fun n ↦ a n * label o (n : ZMod q)) (height o)‖)
    (hcount :
      ∀ {X : ℕ} (I : Finset ℕ),
        I ⊆ support X →
          L ≤ X →
          (X : ℝ) ≤ U →
          ∀ (H : DirichletCharacter ℂ q → Finset ℝ),
            (prim → ∀ χ, ∀ t ∈ H χ, χ.IsPrimitive) →
              (∀ χ, ∀ t ∈ H χ, |t| + 1 / 2 ≤ T) →
              (∀ χ, ∀ t ∈ H χ, ∀ u ∈ H χ, t ≠ u → 1 ≤ |t - u|) →
              ∀ (a : ℕ → ℂ),
                (∀ n ∈ I, ‖a n‖ ≤ A) →
                  ∀ (f : DirichletCharacter ℂ q → ℝ → ℕ),
                    (∀ χ,
                        ∀ t ∈ H χ,
                          (X : ℝ) ^ τ ≤
                            ‖hybridDirichletPoly (I.filter (fun n ↦ n < f χ t))
                                (fun n ↦ a n * χ (n : ZMod q)) t‖) →
                      (∑ χ, (H χ).card : ℕ) ≤ V) :
    (S.card : ℝ) ≤ (2 * B * J.card) * V := by
  classical
  have hsingle (b : j) (hb : b ∈ J) :
    ((S.filter (fun o ↦ block o = b)).card : ℝ) ≤ 2 * B * (V) := by
    let S' := S.filter (fun o ↦ block o = b)
    have hB' (χ : DirichletCharacter ℂ q) (j : ℤ) :
      (S'.filter (fun o ↦ label o = χ ∧ ⌊height o⌋ = j)).card ≤ B := by
      refine
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
          (hB χ j)
    obtain ⟨U, hU, hc, hsep⟩ := unit_spaced_bin_selection S' label height B hB'
    obtain ⟨H, hH, hmem, hsep'⟩ := unit_spaced_height_family U label height hsep
    obtain ⟨X, I, a, f, hI, hl, hu, ha, hlarge⟩ := hdet b hb
    have ht : ∀ χ, ∀ t ∈ H χ, |t| + 1 / 2 ≤ T := by
      intro χ t ht
      obtain ⟨o, ho, _, rfl⟩ := hmem χ t ht
      exact hheight o (Finset.mem_filter.mp (hU ho)).1
    let F (χ : DirichletCharacter ℂ q) (t : ℝ) := if ht : t ∈ H χ then f (hmem χ t ht).choose else 0
    have hD (χ : DirichletCharacter ℂ q) (t : ℝ) (ht : t ∈ H χ) :
      (X : ℝ) ^ τ ≤
        ‖hybridDirichletPoly (I.filter (fun n ↦ n < F χ t)) (fun n ↦ a n * χ (n : ZMod q)) t‖ := by
      let o := (hmem χ t ht).choose
      have ⟨ho, hχ, ht'⟩ := (hmem χ t ht).choose_spec
      obtain ⟨ho', hb'⟩ := Finset.mem_filter.mp (hU ho)
      have hF : F χ t = f o := dite_eq_left ht
      rw [hF]
      exact
        (hlarge o ho' hb').trans_eq
          (congrArg norm
            (congrArg₂
              (fun χ t ↦
                hybridDirichletPoly (I.filter (fun n ↦ n < f o)) (fun n ↦ a n * χ (n : ZMod q)) t)
              hχ ht'))
    have hpH : prim → ∀ χ, ∀ t ∈ H χ, χ.IsPrimitive := by
      intro hp χ t ht
      obtain ⟨o, ho, rfl, _⟩ := hmem χ t ht
      exact hprim hp o (Finset.mem_filter.mp (hU ho)).1
    have hc' := hcount I hI hl hu H hpH ht hsep' a ha F hD
    rw [hH] at hc'
    have hc'' : (S'.card : ℝ) ≤ 2 * B * U.card := by exact_mod_cast hc
    exact hc''.trans (mul_le_mul_of_nonneg_left hc' (mul_nonneg zero_le_two (Nat.cast_nonneg _)))
  rw [Finset.card_eq_sum_card_fiberwise (f := block) hJ, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ J, 2 * B * (V) := Finset.sum_le_sum hsingle
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Count the detected occurrences by their chosen blocks. The only counting
losses are the local bin multiplicity, the number of blocks, and the parity
factor two. The analytic inputs here are the actual large values on those blocks. -/
theorem ingham_occurrence_count {A η ε : ℝ} (hA : 0 ≤ A) (hη : 0 < η) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {q : ℕ} [NeZero q] {ι j : Type} (S : Finset ι) (J : Finset j) (block : ι → j)
          (label : ι → DirichletCharacter ℂ q) (height : ι → ℝ) (_hJ : ∀ o ∈ S, block o ∈ J)
          {T σ : ℝ} (_hT : 1 ≤ T) (_hQ : 1 < (q : ℝ) * T) (_hσ : 1 / 2 + ε / 8 ≤ σ)
          (_hσ' : σ ≤ 7 / 10) (_hheight : ∀ o ∈ S, |height o| + 1 / 2 ≤ T) (B : ℕ)
          (_hB :
            ∀ χ : DirichletCharacter ℂ q,
              ∀ j : ℤ,
                (by classical exact (S.filter (fun o ↦ label o = χ ∧ ⌊height o⌋ = j)).card ≤ B))
          (_hdet :
            ∀ j ∈ J,
              ∃ (X : ℕ) (I : Finset ℕ) (a : ℕ → ℂ) (f : ι → ℕ),
                I ⊆ Finset.Ioc 0 X ∧
                  ((q : ℝ) * T) ^ η ≤ X ∧
                  (X : ℝ) ≤ ((q : ℝ) * T) ^ (1 / 2 + ε / 16) ∧
                  (∀ n ∈ I, ‖a n‖ ≤ A) ∧
                  ∀ o ∈ S,
                    block o = j →
                      (X : ℝ) ^ (σ - ε / 8) ≤
                        ‖hybridDirichletPoly (I.filter (fun n ↦ n < f o))
                            (fun n ↦ a n * label o (n : ZMod q)) (height o)‖),
          (S.card : ℝ) ≤ (2 * B * J.card * C) * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε) := by
  classical
  obtain ⟨C, hC, hcount⟩ := ingham_count_with_length_slack hA hη hε hε₁
  refine ⟨C, hC, ?_⟩
  intro q _ ι j S J block label height hJ T σ hT hQ hσ hσ' hheight B hB hdet
  let E := (30 / 13 : ℝ) * (1 - σ) + ε
  have h :=
    cgl_count_by_block S J block label height (fun h : False ↦ h.elim) hJ hheight B hB hdet
      (fun I hi hl hu H _ ht hsep a ha f hf ↦ hcount I hi hT hQ hσ hσ' hl hu H ht hsep a ha f hf)
  exact h.trans_eq (by ring)

/-- A unit bin in the lower strip has logarithmic total zero order. Use three
Jensen windows of radius one fifth after rescaling the ordinate by five fourths. -/
theorem ingham_bin_order_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q)
    (hχ : χ ≠ 1) (Z : Finset ℂ) {σ T : ℝ} (hT : 1 ≤ T) (hσ : 17 / 30 ≤ σ) (hσ' : σ ≤ 1)
    (hZ : ∀ ρ ∈ Z, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + 1 / 2 ≤ T ∧ χ.completedLFunction ρ = 0) (j : ℤ) :
    (∑ ρ ∈ Z with ⌊ρ.im⌋ = j, (analyticOrderNatAt χ.completedLFunction ρ : ℝ)) ≤
      3 * Real.log (18 * q * T) / Real.log (30 / 29) := by
  let B := Real.log (2 * max 1 (2 * (q : ℝ) * (2 + T + 3 / 2))) / Real.log (30 / 29)
  let t (ρ : ℂ) := (5 / 4 : ℝ) * ρ.im
  let w (ρ : ℂ) : ℝ := analyticOrderNatAt χ.completedLFunction ρ
  have hg : (2 - σ) ^ 2 + (1 / 5 : ℝ) ^ 2 ≤ (29 / 20 : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ 2 - σ by linarith only [hσ']) (sub_le_sub_left hσ 2) 2
    norm_num only at h ⊢
    linarith only [h]
  have hb (y : ℝ) : (∑ ρ ∈ Z with |t ρ - y| ≤ 1 / 4, w ρ) ≤ B := by
    have he (ρ : ℂ) : |t ρ - y| ≤ 1 / 4 ↔ |ρ.im - (4 / 5 : ℝ) * y| ≤ 1 / 5 := by
      dsimp only [t]
      have hx : (5 / 4 : ℝ) * ρ.im - y = (5 / 4 : ℝ) * (ρ.im - (4 / 5 : ℝ) * y) := by ring
      rw [hx, abs_mul, abs_of_pos (by norm_num only : (0 : ℝ) < 5 / 4)]
      constructor <;> intro h <;> linarith only [h]
    simpa only [he, B, w] using
      window_order_le_of_jensen_disk hq hχ Z hσ' (by norm_num only) hg
        (fun ρ hρ ↦ by
          obtain ⟨h₁, h₂, h₃, h₄⟩ := hZ ρ hρ
          exact ⟨h₁, h₂, by linarith only [h₃], h₄⟩)
        ((4 / 5 : ℝ) * y)
  let y := (5 / 4 : ℝ) * ((j : ℝ) + 1 / 2)
  have hc := quarter_window_cover Z t w (fun _ _ ↦ Nat.cast_nonneg _) hb 2 y
  have hsub :
    (Z.filter (fun ρ ↦ ⌊ρ.im⌋ = j)) ⊆ Z.filter (fun ρ ↦ |t ρ - y| ≤ ((2 : ℕ) + 1 : ℝ) / 4) := by
    intro ρ hρ
    obtain ⟨hZ, hj⟩ := Finset.mem_filter.mp hρ
    refine Finset.mem_filter.mpr ⟨hZ, abs_le.mpr ?_⟩
    have hl := Int.floor_le ρ.im
    have hu := Int.lt_floor_add_one ρ.im
    rw [hj] at hl hu
    dsimp only [t, y]
    norm_num only [Nat.cast_ofNat]
    constructor <;> linarith only [hl, hu]
  have hle :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun ρ _ _ ↦ Nat.cast_nonneg (analyticOrderNatAt χ.completedLFunction ρ))).trans
      hc
  have hB := mixed_local_count_factor_le (Nat.one_le_cast.mpr (zero_lt_one.trans hq)) hT
  refine hle.trans ?_
  norm_num only [Nat.cast_ofNat]
  rw [mul_div_assoc]
  dsimp only [B]
  linarith only [hB]

/-- The unit-bin bound also counts indexed zero occurrences. The index ranges
from zero to the analytic order minus one, so repetitions retain multiplicity. -/
theorem ingham_zero_bin_card {q : ℕ} [NeZero q] (hq : 1 < q)
    (S : Finset (DirichletCharacter ℂ q × ℂ × ℕ)) {σ T : ℝ} (hT : 1 ≤ T) (hσ : 17 / 30 ≤ σ)
    (hσ' : σ ≤ 1)
    (hS :
      ∀ o ∈ S,
        o.1 ≠ 1 ∧
          σ ≤ o.2.1.re ∧
          o.2.1.re ≤ 1 ∧
          |o.2.1.im| + 1 / 2 ≤ T ∧
          o.1.completedLFunction o.2.1 = 0 ∧
          o.2.2 < analyticOrderNatAt o.1.completedLFunction o.2.1)
    (χ : DirichletCharacter ℂ q) (j : ℤ) :
    (by
      classical
        exact
        (S.filter (fun o ↦ o.1 = χ ∧ ⌊o.2.1.im⌋ = j)).card ≤
          ⌈3 * Real.log (18 * (q : ℝ) * T) / Real.log (30 / 29)⌉₊) := by
  classical
  let U := S.filter (fun o ↦ o.1 = χ ∧ ⌊o.2.1.im⌋ = j)
  by_cases hU : U.Nonempty
  · obtain ⟨o₀, ho₀⟩ := hU
    obtain ⟨hoS, hoχ, _⟩ := Finset.mem_filter.mp ho₀
    have hχ : χ ≠ 1 := hoχ ▸ (hS o₀ hoS).1
    let Z := U.image (fun o ↦ o.2.1)
    have hZ (ρ : ℂ) (hρ : ρ ∈ Z) :
      σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| + 1 / 2 ≤ T ∧ χ.completedLFunction ρ = 0 := by
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hρ
      obtain ⟨hoS, hoχ, _⟩ := Finset.mem_filter.mp ho
      obtain ⟨_, hl, hu, ht, hz, _⟩ := hS o hoS
      exact ⟨hl, hu, ht, hoχ ▸ hz⟩
    have hfilter : Z.filter (fun ρ ↦ ⌊ρ.im⌋ = j) = Z := by
      apply Finset.filter_eq_self.mpr
      intro ρ hρ
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hρ
      exact (Finset.mem_filter.mp ho).2.2
    let F (ρ : ℂ) := Finset.range (analyticOrderNatAt χ.completedLFunction ρ)
    have hcard : U.card ≤ (Z.sigma F).card := by
      apply Finset.card_le_card_of_injOn (fun o ↦ ⟨o.2.1, o.2.2⟩)
      · intro o ho
        obtain ⟨hoS, hoχ, _⟩ := Finset.mem_filter.mp ho
        have hi := (hS o hoS).2.2.2.2.2
        exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ ho, Finset.mem_range.mpr (hoχ ▸ hi)⟩
      · intro o ho p hp he
        obtain ⟨_, hoχ, _⟩ := Finset.mem_filter.mp ho
        obtain ⟨_, hpχ, _⟩ := Finset.mem_filter.mp hp
        have h₁ := congrArg Sigma.fst he
        have h₂ := congrArg (fun z : Σ _ : ℂ, ℕ ↦ z.2) he
        exact Prod.ext (hoχ.trans hpχ.symm) (Prod.ext h₁ h₂)
    rw [Finset.card_sigma] at hcard
    have h := ingham_bin_order_le hq hχ Z hT hσ hσ' hZ j
    rw [hfilter] at h
    have hc : (U.card : ℝ) ≤ (⌈3 * Real.log (18 * (q : ℝ) * T) / Real.log (30 / 29)⌉₊ : ℝ) := by
      refine (Nat.cast_le.mpr hcard).trans ?_
      simp only [F, Finset.card_range, Nat.cast_sum]
      exact h.trans (Nat.le_ceil _)
    exact_mod_cast hc
  · have he := Finset.not_nonempty_iff_eq_empty.mp hU
    change U.card ≤ _
    rw [he, Finset.card_empty]
    exact Nat.zero_le _

/-- The rounded Jensen bin cap consumes an arbitrarily small power of the
conductor-height product, with a constant independent of both parameters. -/
theorem ingham_bin_cap_power (δ : ℝ) (hδ : 0 < δ) :
    ∃ G : ℝ,
      0 ≤ G ∧
        ∀ {q T : ℝ},
          1 ≤ q →
            1 ≤ T → (⌈3 * Real.log (18 * q * T) / Real.log (30 / 29)⌉₊ : ℝ) ≤ G * (q * T) ^ δ := by
  let a := 3 / Real.log (30 / 29 : ℝ)
  let G := (a * (1 + Real.log 18) + 1) * (1 + 1 / δ)
  have ha : 0 ≤ a := div_nonneg (by norm_num only) (Real.log_nonneg (by norm_num only))
  have h₁ : 0 ≤ Real.log (18 : ℝ) := Real.log_nonneg (by norm_num only)
  have hweight := add_nonneg (mul_nonneg ha (add_nonneg zero_le_one h₁)) zero_le_one
  refine ⟨G, mul_nonneg hweight (add_nonneg zero_le_one (div_nonneg zero_le_one hδ.le)), ?_⟩
  intro q T hq hT
  let Q := q * T
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hq hT
  have hQ₀ := zero_lt_one.trans_le hQ
  have he :
    3 * Real.log (18 * q * T) / Real.log (30 / 29 : ℝ) = a * (Real.log 18 + Real.log Q) := by
    rw [mul_assoc, Real.log_mul (by norm_num only) hQ₀.ne']
    dsimp only [a]
    ring
  rw [he]
  have hlog := Real.log_nonneg hQ
  have hb : 0 ≤ a * (Real.log 18 + Real.log Q) := mul_nonneg ha (add_nonneg h₁ hlog)
  refine (Nat.ceil_lt_add_one hb).le.trans ?_
  calc
    _ ≤ (a * (1 + Real.log 18) + 1) * (1 + Real.log Q) := by
      nlinarith only [ha, hlog, mul_nonneg (mul_nonneg ha h₁) hlog]
    _ ≤ _ := by
      dsimp only [G]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (log_sampling_loss_le hQ le_rfl hδ) (hweight)

/-- A family of indexed class-I completed zeros satisfies the AGP density
power once each occurrence is assigned to a block and a detecting prefix.
The logarithmic
local multiplicity and the assumed block-count loss share the power budget. -/
theorem ingham_class_one_density {A η ε D : ℝ} (hA : 0 ≤ A) (hη : 0 < η) (hD : 0 ≤ D) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {q : ℕ} [NeZero q] (_hq : 1 < q) {j : Type} (S : Finset (DirichletCharacter ℂ q × ℂ × ℕ))
          (J : Finset j) (block : DirichletCharacter ℂ q × ℂ × ℕ → j) (_hJ : ∀ o ∈ S, block o ∈ J)
          {T σ : ℝ} (_hT : 1 ≤ T) (_hσ : 17 / 30 ≤ σ) (_hσ' : σ ≤ 7 / 10)
          (_hblocks : (J.card : ℝ) ≤ D * ((q : ℝ) * T) ^ (ε / 4))
          (_hS :
            ∀ o ∈ S,
              o.1 ≠ 1 ∧
                σ ≤ o.2.1.re ∧
                o.2.1.re ≤ 1 ∧
                |o.2.1.im| + 1 / 2 ≤ T ∧
                o.1.completedLFunction o.2.1 = 0 ∧
                o.2.2 < analyticOrderNatAt o.1.completedLFunction o.2.1)
          (_hdet :
            ∀ j ∈ J,
              ∃ (X : ℕ) (I : Finset ℕ) (a : ℕ → ℂ) (f : DirichletCharacter ℂ q × ℂ × ℕ → ℕ),
                I ⊆ Finset.Ioc 0 X ∧
                  ((q : ℝ) * T) ^ η ≤ X ∧
                  (X : ℝ) ≤ ((q : ℝ) * T) ^ (1 / 2 + ε / 32) ∧
                  (∀ n ∈ I, ‖a n‖ ≤ A) ∧
                  ∀ o ∈ S,
                    block o = j →
                      (X : ℝ) ^ (σ - ε / 16) ≤
                        ‖hybridDirichletPoly (I.filter (fun n ↦ n < f o))
                            (fun n ↦ a n * o.1 (n : ZMod q)) o.2.1.im‖),
          (S.card : ℝ) ≤ C * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε) := by
  let δ := ε / 4
  obtain ⟨G, hG, hcap⟩ := ingham_bin_cap_power δ (div_pos hε (by norm_num only))
  obtain ⟨C, hC, hcount⟩ :=
    ingham_occurrence_count hA hη (half_pos hε) (by linarith only [hε₁] : ε / 2 ≤ 1)
  refine ⟨2 * G * D * C, mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hG) hD) hC, ?_⟩
  intro q _ hq j S J block hJ T σ hT hσ hσ' hblocks hS hdet
  let Q := (q : ℝ) * T
  let B := ⌈3 * Real.log (18 * (q : ℝ) * T) / Real.log (30 / 29)⌉₊
  have hQ : 1 < Q :=
    (Nat.one_lt_cast.mpr hq).trans_le (le_mul_of_one_le_right (Nat.cast_nonneg _) hT)
  have hσ₀ : 1 / 2 + (ε / 2) / 8 ≤ σ := by linarith only [hσ, hε₁]
  have h₁ : ε / 2 / 8 = ε / 16 := by ring
  have h₂ : ε / 2 / 16 = ε / 32 := by ring
  have h :=
    hcount S J block Prod.fst (fun o ↦ o.2.1.im) hJ hT hQ hσ₀ hσ' (fun o ho ↦ (hS o ho).2.2.2.1) B
      (ingham_zero_bin_card hq S hT hσ (hσ'.trans (by norm_num only)) hS)
      (by simpa only [h₁, h₂] using hdet)
  refine h.trans ?_
  have hb := hcap (Nat.one_le_cast.mpr (zero_lt_one.trans hq)) hT
  have hf :=
    mul_le_mul hb hblocks (Nat.cast_nonneg _)
      (mul_nonneg hG (Real.rpow_nonneg (zero_le_one.trans hQ.le) _))
  have hg :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf zero_le_two) hC)
      (Real.rpow_nonneg (zero_le_one.trans hQ.le) ((30 / 13) * (1 - σ) + ε / 2))
  refine (le_of_eq ?_).trans (hg.trans_eq ?_)
  · ring
  · have he : (30 / 13) * (1 - σ) + ε = δ + δ + ((30 / 13) * (1 - σ) + ε / 2) := by
      dsimp only [δ]
      ring
    rw [he, Real.rpow_add (zero_lt_one.trans hQ) (δ + δ) ((30 / 13) * (1 - σ) + ε / 2),
      Real.rpow_add (zero_lt_one.trans hQ) δ δ]
    ring

/-- The pre-interpolation four-term estimate of CGL yields the target lower-strip
power from 0.706 through 0.8 for moduli with small prime-factor gaps. This uses one
divisor for the entire strip and keeps the caller's additive power loss. -/
theorem cgl_direct_strip_bound {q T P : ℕ} (hq : 1 < q) (hT : 0 < T)
    (hs : ∀ p ∈ q.primeFactors, p ≤ P) (hgap : Real.log (P : ℝ) ≤ Real.log ((q : ℝ) * T) / 10000)
    {σ C N ε : ℝ} (hl : 353 / 500 ≤ σ) (hu : σ ≤ 4 / 5) (hC : 0 ≤ C)
    (hN :
      ∀ d : ℕ,
        d ∣ q →
          let Q := (q : ℝ) * T
          let a := Real.log (d : ℝ) / Real.log Q
          let b := a + Real.log (T : ℝ) / Real.log Q
          N ≤ C * cglDirectDensitySum Q a b σ ε) :
    N ≤ (4 * C) * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε) := by
  obtain ⟨d, hd, ha, hb⟩ := cgl_direct_divisor_cover hq hT hs hgap
  obtain ⟨h₁, h₂, h₃, h₄⟩ := cgl_direct_strip_exponents ha hb hl hu
  have hQ : 1 ≤ (q : ℝ) * T :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (zero_lt_one.trans hq))
      (Nat.one_le_cast.mpr hT)
  have hp {e : ℝ} (he : e ≤ (30 / 13) * (1 - σ)) :
    ((q : ℝ) * T) ^ (e + ε) ≤ ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hQ (add_le_add he le_rfl)
  exact
    (hN d hd).trans
      ((mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add (add_le_add (hp h₁) (hp h₂)) (hp h₃)) (hp h₄)) hC).trans_eq
        (by ring))

/-- Transfer the split analytic inputs to the lower-strip divisor ledger.
The Ingham input covers ordinates with real part threshold at most 0.7, and the
direct-divisor estimate covers thresholds from 0.706 through 0.8. The intervening
strip has its own input, with the same power budget and uniform loss. -/
theorem cgl_banded_divisor_ledger {q T P : ℕ} (hq : 1 < q) (hT : 0 < T)
    (hs : ∀ p ∈ q.primeFactors, p ≤ P) (hgap : Real.log (P : ℝ) ≤ Real.log ((q : ℝ) * T) / 10000)
    {C ε σ : ℝ} (hC : 0 ≤ C) (hσ : σ ≤ 4 / 5) :
    let Q := (q : ℝ) * T
    let N := (((occurrenceLedger q σ T).filter (fun o ↦ o.1.val + 1 ∣ q)).card : ℝ)
    (σ ≤ 7 / 10 → N ≤ C * Q ^ (3 * (1 - σ) / (2 - σ) + ε)) →
      (7 / 10 < σ → σ < 353 / 500 → N ≤ C * Q ^ ((30 / 13) * (1 - σ) + ε)) →
        (353 / 500 ≤ σ →
            ∀ d : ℕ,
              d ∣ q →
                let a := Real.log (d : ℝ) / Real.log Q
                let b := a + Real.log (T : ℝ) / Real.log Q
                N ≤ C * cglDirectDensitySum Q a b σ ε) →
          N ≤ (4 * C) * Q ^ ((30 / 13) * (1 - σ) + ε) := by
  intro Q N hlow hmid hhigh
  have hQ : 1 ≤ Q :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (zero_lt_one.trans hq))
      (Nat.one_le_cast.mpr hT)
  have hg : C * Q ^ ((30 / 13) * (1 - σ) + ε) ≤ (4 * C) * Q ^ ((30 / 13) * (1 - σ) + ε) :=
    mul_le_mul_of_nonneg_right (by linarith only [hC]) (Real.rpow_nonneg (zero_le_one.trans hQ) _)
  by_cases hl : σ ≤ 7 / 10
  · exact ((hlow hl).trans (mul_le_mul_of_nonneg_left (cgl_ingham_power_le hQ hl) hC)).trans hg
  by_cases hh : 353 / 500 ≤ σ
  · exact cgl_direct_strip_bound hq hT hs hgap hh hσ hC (hhigh hh)
  exact (hmid (lt_of_not_ge hl) (lt_of_not_ge hh)).trans hg

/-- When the modulus grows at least exponentially in the prime bound, the
required prime-factor gap holds eventually, uniformly in every positive height. -/
theorem cgl_direct_gap_eventually {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z : ℕ in Filter.atTop,
      ∀ q T : ℕ,
        Real.exp (r * (z : ℝ)) ≤ q → 0 < T → Real.log (z : ℝ) ≤ Real.log ((q : ℝ) * T) / 10000 := by
  have ht :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := ht.eventually_lt_const (show (0 : ℝ) < r / 10000 from div_pos hr (by norm_num only))
  filter_upwards [hs, Filter.eventually_ge_atTop (1 : ℕ)] with z hz hz₁ q T hq hT
  have hz₀ : 0 < (z : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le hz₁)
  have hq₀ : 0 < (q : ℝ) := (Real.exp_pos _).trans_le hq
  have hQ : (q : ℝ) ≤ (q : ℝ) * T := le_mul_of_one_le_right hq₀.le (Nat.one_le_cast.mpr hT)
  have hl := Real.log_le_log (Real.exp_pos _) (hq.trans hQ)
  rw [Real.log_exp] at hl
  change Real.log (z : ℝ) / (z : ℝ) < r / 10000 at hz
  linarith only [(div_lt_iff₀ hz₀).mp hz, hl]

/-- Supply the AGP lower residual strip from the three analytic inputs on the
full divisor ledger. The residual filters only reduce its cardinality. -/
theorem cgl_supply_agp_lower {q H P : ℕ} (hq : 1 < q) (hs : ∀ p ∈ q.primeFactors, p ≤ P) {C : ℝ}
    (hC : 0 ≤ C) (hgap : Real.log (P : ℝ) ≤ Real.log (q : ℝ) / 10000)
    (hinput :
      ∀ J : ℕ,
        2 ≤ J →
          J ≤ H →
            (∀ p ∈ q.primeFactors, p ≤ J) →
              ∀ σ : ℝ,
                5666669 / 10000000 ≤ σ →
                  σ ≤ 4 / 5 →
                    let Q := (q : ℝ) * J
                    let N := (((occurrenceLedger q σ J).filter (fun o ↦ o.1.val + 1 ∣ q)).card : ℝ)
                    (σ ≤ 7 / 10 → N ≤ C * Q ^ (3 * (1 - σ) / (2 - σ) + 1 / 100000000)) ∧
                      (7 / 10 < σ →
                          σ < 353 / 500 → N ≤ C * Q ^ ((30 / 13) * (1 - σ) + 1 / 100000000)) ∧
                        (353 / 500 ≤ σ →
                          ∀ d : ℕ,
                            d ∣ q →
                              let a := Real.log (d : ℝ) / Real.log Q
                              let b := a + Real.log (J : ℝ) / Real.log Q
                              N ≤ C * cglDirectDensitySum Q a b σ (1 / 100000000))) :
    AGP.SmoothLowerDensityBeyond (4 * C) H q := by
  intro J hJ hH hJp σ hlo hhi _
  obtain ⟨hl, hm, hh⟩ := hinput J hJ hH hJp σ hlo hhi
  have hJ₀ := (by decide : 0 < 2).trans_le hJ
  have hq₀ : 0 < (q : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans hq)
  have hQ : (q : ℝ) ≤ (q : ℝ) * J := le_mul_of_one_le_right hq₀.le (Nat.one_le_cast.mpr hJ₀)
  have hg := hgap.trans (div_le_div_of_nonneg_right (Real.log_le_log hq₀ hQ) (by norm_num only))
  exact
    (Nat.cast_le.mpr
          (Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))).trans
      (cgl_banded_divisor_ledger hq hJ₀ hs hg hC hhi hl hm hh)

/-- The support of each dyadic detector block lies between half the
nominal length and the nominal length, with positive indices. -/
def cglDetectorSupport (N : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 N).filter (fun n ↦ N / 2 ≤ n)

/-- Every dyadic detector block is supported on positive indices up to its length. -/
theorem cglDetectorSupport_subset (N : ℕ) : cglDetectorSupport N ⊆ Finset.Ioc 0 N :=
  Finset.filter_subset _ _

/-- Normalize all Möbius detector coefficients once and assign each
detected occurrence to a dyadic block and a prefix in that block.
The construction is independent of the large-value counting method. -/
private theorem cgl_mobius_blocks {q : ℕ} [NeZero q] (S : Finset (DirichletCharacter ℂ q × ℂ × ℕ))
    {σ τ L V Y R A : ℝ} {X U : ℕ} (hσ : 0 ≤ σ) (hX : 1 ≤ X) (hXU : X ≤ U) (hY : 6 ≤ Y)
    (hU : 8 * Y * Real.log Y ≤ U) (hR : 0 < R) (hl : L ≤ X) (hu : 2 * (U : ℝ) ≤ V)
    (hcoeff : ∀ n ∈ Finset.Ioc X U, ‖cglMobiusCoeff X n * (Real.exp (-(n : ℝ) / Y) : ℂ)‖ ≤ A * R)
    (hbudget :
      ∀ j ∈ Finset.range (Nat.log 2 U + 1),
        X < 2 ^ (j + 1) →
          ((2 ^ (j + 1) : ℕ) : ℝ) ^ τ ≤ ((2 ^ j : ℕ) : ℝ) ^ σ / (9 * (Nat.log 2 U + 1 : ℕ) * R))
    (hS : ∀ o ∈ S, σ ≤ o.2.1.re) (hsmall : ∀ o ∈ S, ‖∑' n, cglMobiusTerm o.1 X Y o.2.1 n‖ ≤ 1 / 4) :
    ∃ (J : Finset (ℕ × Fin 3)) (F : DirichletCharacter ℂ q × ℂ × ℕ → ℕ × Fin 3),
      (∀ o ∈ S, F o ∈ J) ∧
        (J.card : ℝ) ≤ (3 : ℝ) * (Nat.log 2 U + 1 : ℕ) ∧
        ∀ w ∈ J,
          ∃ (N : ℕ) (I : Finset ℕ) (a : ℕ → ℂ) (f : DirichletCharacter ℂ q × ℂ × ℕ → ℕ),
            I ⊆ cglDetectorSupport N ∧
              L ≤ N ∧
              (N : ℝ) ≤ V ∧
              (∀ n ∈ I, ‖a n‖ ≤ A) ∧
              ∀ o ∈ S,
                F o = w →
                  (N : ℝ) ^ τ ≤
                    ‖hybridDirichletPoly (I.filter (fun n ↦ n < f o))
                        (fun n ↦ a n * o.1 (n : ZMod q)) o.2.1.im‖ := by
  classical
  let J :=
    ((Finset.range (Nat.log 2 U + 1)) ×ˢ (Finset.univ : Finset (Fin 3))).filter
      (fun b ↦ X < 2 ^ (b.1 + 1))
  let a : ℕ → ℂ := fun n ↦ cglMobiusCoeff X n * (Real.exp (-(n : ℝ) / Y) : ℂ)
  let I (b : ℕ × Fin 3) :=
    (Finset.Ioc X U).filter
      (fun n ↦ Nat.log 2 n = b.1 ∧ cglDetectorPiece ((2 : ℕ) ^ b.1 : ℕ) n = b.2)
  have hi (b : ℕ × Fin 3) (n : ℕ) (hn : n ∈ I b) : n ∈ Finset.Ioc 0 (2 ^ (b.1 + 1)) := by
    obtain ⟨hn, hj, _⟩ := Finset.mem_filter.mp hn
    have h₁ : 0 < n := (Nat.zero_lt_one.trans_le hX).trans (Finset.mem_Ioc.mp hn).1
    have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    exact Finset.mem_Ioc.mpr ⟨h₁, (hj ▸ h₂).le⟩
  have hpos :
    ∀ o ∈ S,
      ∃ b ∈ J,
        ∃ k : ℕ,
          ((2 ^ b.1 : ℕ) : ℝ) ^ σ / (9 * (Nat.log 2 U + 1 : ℕ)) ≤
            ‖hybridDirichletPoly ((I b).filter (fun n ↦ n < k)) (fun n ↦ a n * o.1 (n : ZMod q))
                o.2.1.im‖ := by
    intro o ho
    have hσ₀ : 0 ≤ σ := hσ
    obtain ⟨j, hj, i, k, _, h⟩ :=
      cgl_mobius_common_coeff_detect o.1 hX hXU hY hU hσ₀ (hS o ho) (hsmall o ho)
    have h' :
      ((2 ^ j : ℕ) : ℝ) ^ σ / (9 * (Nat.log 2 U + 1 : ℕ)) ≤
        ‖hybridDirichletPoly ((I (j, i)).filter (fun n ↦ n < k)) (fun n ↦ a n * o.1 (n : ZMod q))
            o.2.1.im‖ := by
      simpa only [I, a, Finset.filter_filter, and_assoc] using h
    have hcut : X < 2 ^ (j + 1) := by
      by_contra! hbad
      have hempty : I (j, i) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr
          (fun n hn ↦
            (Nat.not_lt_of_ge ((Finset.mem_Ioc.mp (hi _ n hn)).2.trans hbad))
              (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1)
      rw [hempty, Finset.filter_empty, hybridDirichletPoly, Finset.sum_empty, norm_zero] at h'
      exact
        (not_le_of_gt
            (div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (pow_pos zero_lt_two j)) _)
              (mul_pos (by norm_num only) (Nat.cast_pos.mpr (Nat.zero_lt_succ _)))))
          h'
    exact
      ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, Finset.mem_univ _⟩, hcut⟩, k, h'⟩
  choose b hb k hval using hpos
  let F (o : DirichletCharacter ℂ q × ℂ × ℕ) := if ho : o ∈ S then b o ho else (0, 0)
  let K (o : DirichletCharacter ℂ q × ℂ × ℕ) := if ho : o ∈ S then k o ho else 0
  refine ⟨J, F, fun o ho ↦ ?_, ?_, ?_⟩
  · simpa only [F, dite_eq_left ho] using hb o ho
  · refine (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans_eq ?_
    simp only [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_ofNat, mul_comm]
  intro w hw
  obtain ⟨hw', hcut⟩ := Finset.mem_filter.mp hw
  have hj := (Finset.mem_product.mp hw').1
  have hlen : 2 ^ w.1 ≤ U :=
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans
      (Nat.pow_log_le_self 2 (Nat.ne_of_gt (Nat.zero_lt_one.trans_le (hX.trans hXU))))
  refine
    ⟨2 ^ (w.1 + 1), I w, fun n ↦ (R : ℂ)⁻¹ * a n, K, ?_, hl.trans (Nat.cast_le.mpr hcut.le), ?_, ?_,
      ?_⟩
  · intro n hn
    have hn₀ : n ≠ 0 := ((Finset.mem_Ioc.mp (hi w n hn)).1).ne'
    have hlog := (Finset.mem_filter.mp hn).2.1
    refine Finset.mem_filter.mpr ⟨hi w n hn, ?_⟩
    rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2), ← hlog]
    exact Nat.pow_log_le_self 2 hn₀
  · rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlen) zero_le_two).trans hu
  · intro n hn
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le, inv_mul_eq_div]
    exact (div_le_iff₀ hR).mpr (hcoeff n (Finset.mem_filter.mp hn).1)
  · intro o ho hw
    have he : b o ho = w := by simpa only [F, dite_eq_left ho] using hw
    have h := hval o ho
    rw [he] at h
    have hs :
      hybridDirichletPoly ((I w).filter (fun n ↦ n < K o))
          (fun n ↦ (R : ℂ)⁻¹ * a n * o.1 (n : ZMod q)) o.2.1.im =
        (R : ℂ)⁻¹ *
          hybridDirichletPoly ((I w).filter (fun n ↦ n < k o ho)) (fun n ↦ a n * o.1 (n : ZMod q))
            o.2.1.im := by
      simp only [K, dite_eq_left ho, hybridDirichletPoly, Finset.mul_sum, mul_assoc]
    rw [hs, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le, inv_mul_eq_div]
    exact
      (hbudget w.1 hj hcut).trans
        ((by rw [div_div] : _ = _).le.trans (div_le_div_of_nonneg_right h hR.le))

/-- Package the dyadic detector for the indexed class-I count. A common
normalization controls the coefficient cap, while the explicit threshold
budget accounts for the normalization, the dyadic scale and the detector loss. -/
theorem ingham_mobius_class_one_density {A η ε D : ℝ} (hA : 0 ≤ A) (hη : 0 < η) (hD : 0 ≤ D)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {q : ℕ} [NeZero q] (_hq : 1 < q) (S : Finset (DirichletCharacter ℂ q × ℂ × ℕ)) {T σ : ℝ}
          (_hT : 1 ≤ T) (_hσ : 17 / 30 ≤ σ) (_hσ' : σ ≤ 7 / 10) {X U : ℕ} (_hX : 1 ≤ X)
          (_hXU : X ≤ U) {Y R : ℝ} (_hY : 6 ≤ Y) (_hU : 8 * Y * Real.log Y ≤ U) (_hR : 0 < R)
          (_hblocks : (3 : ℝ) * (Nat.log 2 U + 1 : ℕ) ≤ D * ((q : ℝ) * T) ^ (ε / 4))
          (_hl : ((q : ℝ) * T) ^ η ≤ X) (_hu : 2 * (U : ℝ) ≤ ((q : ℝ) * T) ^ (1 / 2 + ε / 32))
          (_hcoeff :
            ∀ n ∈ Finset.Ioc X U, ‖cglMobiusCoeff X n * (Real.exp (-(n : ℝ) / Y) : ℂ)‖ ≤ A * R)
          (_hbudget :
            ∀ j ∈ Finset.range (Nat.log 2 U + 1),
              X < 2 ^ (j + 1) →
                ((2 ^ (j + 1) : ℕ) : ℝ) ^ (σ - ε / 16) ≤
                  ((2 ^ j : ℕ) : ℝ) ^ σ / (9 * (Nat.log 2 U + 1 : ℕ) * R))
          (_hS :
            ∀ o ∈ S,
              o.1 ≠ 1 ∧
                σ ≤ o.2.1.re ∧
                o.2.1.re ≤ 1 ∧
                |o.2.1.im| + 1 / 2 ≤ T ∧
                o.1.completedLFunction o.2.1 = 0 ∧
                o.2.2 < analyticOrderNatAt o.1.completedLFunction o.2.1)
          (_hsmall : ∀ o ∈ S, ‖∑' n, cglMobiusTerm o.1 X Y o.2.1 n‖ ≤ 1 / 4),
          (S.card : ℝ) ≤ C * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε) := by
  classical
  obtain ⟨C, hC, hcount⟩ := ingham_class_one_density hA hη hD hε hε₁
  refine ⟨C, hC, ?_⟩
  intro q _ hq S T σ hT hσ hσ' X U hX hXU Y R hY hU hR hblocks hl hu hcoeff hbudget hS hsmall
  obtain ⟨J, F, hJ, hcard, hdet⟩ :=
    cgl_mobius_blocks S (show 0 ≤ σ by linarith only [hσ]) hX hXU hY hU hR hl hu hcoeff hbudget
      (fun o ho ↦ (hS o ho).2.1) hsmall
  refine hcount hq S J F hJ hT hσ hσ' (hcard.trans hblocks) hS ?_
  intro j hj
  obtain ⟨N, I, a, f, hI, hL, hU', ha, hval⟩ := hdet j hj
  exact ⟨N, I, a, f, hI.trans (cglDetectorSupport_subset N), hL, hU', ha, hval⟩

private theorem ingham_mobius_prefix_budget {Q σ ε η G R : ℝ} (hQ : 1 < Q) (hσ' : σ ≤ 1)
    (hε : 0 < ε) {X j U : ℕ} (hl : Q ^ η ≤ X) (hj : X < 2 ^ (j + 1)) (hQη : 2 ≤ Q ^ (η / 2))
    (hG : (Nat.log 2 U + 1 : ℕ) ≤ G) (hR : 0 < R) (hbudget : 18 * G * R ≤ Q ^ (η * ε / 32)) :
    ((2 ^ (j + 1) : ℕ) : ℝ) ^ (σ - ε / 16) ≤
      ((2 ^ j : ℕ) : ℝ) ^ σ / (9 * (Nat.log 2 U + 1 : ℕ) * R) := by
  let B : ℝ := ((2 ^ j : ℕ) : ℝ)
  have hB : 0 < B := by
    dsimp only [B]; exact Nat.cast_pos.mpr (pow_pos zero_lt_two j)
  have hQ₀ : 0 < Q := zero_lt_one.trans hQ
  have hQb : Q ^ (η / 2) ≤ B := by
    have hs : Q ^ η ≤ B * 2 :=
      hl.trans
        (Nat.cast_le.mpr hj.le |>.trans_eq
          (by simp only [pow_succ, Nat.cast_mul, Nat.cast_ofNat, B]))
    have ht : Q ^ (η / 2) * Q ^ (η / 2) ≤ B * 2 := by
      rwa [← Real.rpow_add hQ₀, show η / 2 + η / 2 = η by ring]
    exact
      le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hQη (Real.rpow_nonneg hQ₀.le _)).trans ht)
        zero_lt_two
  have hpow : Q ^ (η * ε / 32) ≤ B ^ (ε / 16) := by
    rw [show η * ε / 32 = (η / 2) * (ε / 16) by ring, Real.rpow_mul hQ₀.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hQ₀.le _) hQb (div_nonneg hε.le (by norm_num only))
  have hσe : σ - ε / 16 ≤ 1 := by linarith only [hσ', hε]
  have hscale : ((2 ^ (j + 1) : ℕ) : ℝ) ^ (σ - ε / 16) ≤ 2 * B ^ (σ - ε / 16) := by
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow hB.le zero_le_two]
    exact
      (mul_le_mul_of_nonneg_left
            ((Real.rpow_le_rpow_of_exponent_le (by norm_num only) hσe).trans_eq (Real.rpow_one _))
            (Real.rpow_nonneg hB.le _)).trans_eq
        (mul_comm _ _)
  have hden : 0 < 9 * (Nat.log 2 U + 1 : ℕ) * R :=
    mul_pos (mul_pos (by norm_num only) (Nat.cast_pos.mpr (Nat.zero_lt_succ _))) hR
  apply (le_div_iff₀ hden).mpr
  calc
    _ ≤ (2 * B ^ (σ - ε / 16)) * (9 * (Nat.log 2 U + 1 : ℕ) * R) :=
      mul_le_mul_of_nonneg_right hscale hden.le
    _ = B ^ (σ - ε / 16) * (18 * (Nat.log 2 U + 1 : ℕ) * R) := by ring
    _ ≤ B ^ (σ - ε / 16) * B ^ (ε / 16) :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by norm_num only)) hR.le).trans
          (hbudget.trans hpow))
        (Real.rpow_nonneg hB.le _)
    _ = _ := by rw [← Real.rpow_add hB, sub_add_cancel]

/-- For sufficiently large conductor-height product, the smoothed detector
fits the lower-strip Ingham count. The cutoff may exceed square-root length
by a small power. The common coefficient normalization and the logarithmic
number of blocks are absorbed in the prescribed loss. -/
theorem ingham_mobius_class_one_large {η ε : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) :
    ∃ Q₀ C : ℝ,
      1 ≤ Q₀ ∧
        0 ≤ C ∧
        ∀ {q : ℕ} [NeZero q] (_hq : 1 < q) (S : Finset (DirichletCharacter ℂ q × ℂ × ℕ)) {T σ : ℝ}
          (_hT : 1 ≤ T) (_hQ : Q₀ ≤ (q : ℝ) * T) (_hσ : 17 / 30 ≤ σ) (_hσ' : σ ≤ 7 / 10) {X U : ℕ}
          (_hX : 1 ≤ X) (_hXU : X ≤ U) {Y : ℝ} (_hY : 6 ≤ Y) (_hU : 8 * Y * Real.log Y ≤ U)
          (_hl : ((q : ℝ) * T) ^ η ≤ X) (_hu : (U : ℝ) ≤ ((q : ℝ) * T) ^ (1 / 2 + ε / 64))
          (_hS :
            ∀ o ∈ S,
              o.1 ≠ 1 ∧
                σ ≤ o.2.1.re ∧
                o.2.1.re ≤ 1 ∧
                |o.2.1.im| + 1 / 2 ≤ T ∧
                o.1.completedLFunction o.2.1 = 0 ∧
                o.2.2 < analyticOrderNatAt o.1.completedLFunction o.2.1)
          (_hsmall : ∀ o ∈ S, ‖∑' n, cglMobiusTerm o.1 X Y o.2.1 n‖ ≤ 1 / 4),
          (S.card : ℝ) ≤ C * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε) := by
  let β := η * ε / 128
  have hβ : 0 < β := div_pos (mul_pos hη hε) (by norm_num only)
  have hβε : β ≤ ε / 64 := by
    dsimp only [β]
    nlinarith only [mul_le_mul_of_nonneg_right hη₁ hε.le, hε.le]
  have hβη : β ≤ η / 2 := by
    dsimp only [β]
    nlinarith only [mul_le_mul_of_nonneg_left hε₁ hη.le, hη.le]
  let G : ℝ := (2 + 1 / Real.log 2) * (1 + 1 / (β / 2))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num only)
  have hlog := add_nonneg zero_le_two (div_nonneg zero_le_one hlog2.le)
  have hG : 0 ≤ G :=
    mul_nonneg hlog (add_nonneg zero_le_one (div_nonneg zero_le_one (half_pos hβ).le))
  let B := max 2 (18 * G)
  have hB : 1 ≤ B := one_le_two.trans (le_max_left _ _)
  let Q₀ := B ^ (1 / β)
  have hQ₀ : 1 ≤ Q₀ := Real.one_le_rpow hB (one_div_nonneg.mpr hβ.le)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / β)
  have hm₀ : 0 < m := Nat.cast_pos.mp ((one_div_pos.mpr hβ).trans hm)
  have hmβ : 1 / (m : ℝ) ≤ β :=
    (div_le_iff₀ (Nat.cast_pos.mpr hm₀)).mpr
      (by
        rw [mul_comm]; exact (div_le_iff₀ hβ).mp hm.le)
  let A := (NumberTheory.Heilbronn.divisorPowerBoundConstant m : ℝ) ^ (1 / (m : ℝ))
  have hA : 0 ≤ A := Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨C, hC, hcount⟩ :=
    ingham_mobius_class_one_density hA hη (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 3) hG) hε hε₁
  refine ⟨Q₀, C, hQ₀, hC, ?_⟩
  intro q _ hq S T σ hT hQ hσ hσ' X U hX hXU Y hY hU hl hu hS hsmall
  let Q := (q : ℝ) * T
  let R := Q ^ β
  have hQ₁ : 1 < Q :=
    (Nat.one_lt_cast.mpr hq).trans_le (le_mul_of_one_le_right (Nat.cast_nonneg _) hT)
  have hR : 0 < R := Real.rpow_pos_of_pos (zero_lt_one.trans hQ₁) _
  have hBR : B ≤ R := by
    have he : Q₀ ^ β = B := by
      dsimp only [Q₀]
      rw [← Real.rpow_mul (zero_le_one.trans hB), one_div_mul_cancel hβ.ne', Real.rpow_one]
    exact he ▸ Real.rpow_le_rpow (zero_le_one.trans hQ₀) hQ hβ.le
  have hR₁ : 1 ≤ R := hB.trans hBR
  have hUQ : (U : ℝ) ≤ Q :=
    hu.trans
      (by
        rw [← Real.rpow_one Q]
        exact Real.rpow_le_rpow_of_exponent_le hQ₁.le (by linarith only [hε₁]))
  have hlog : (Nat.log 2 U + 1 : ℕ) ≤ G * R := by
    have hU₀ : 0 < U := Nat.zero_lt_one.trans_le (hX.trans hXU)
    have hlog' := ingham_log_depth_le hU₀ (le_refl (U : ℝ))
    have hpow : (U : ℝ) ≤ Q ^ (2 : ℝ) :=
      hUQ.trans
        (by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le hQ₁.le (by norm_num only : (1 : ℝ) ≤ 2))
    have hL := log_sampling_loss_le (Nat.one_le_cast.mpr hU₀) hpow (half_pos hβ)
    rw [← Real.rpow_mul (zero_le_one.trans hQ₁.le), show (2 : ℝ) * (β / 2) = β by ring] at hL
    have he := mul_le_mul_of_nonneg_left hL hlog
    push_cast
    refine
      (by linarith only : (Nat.log 2 U : ℝ) + 1 ≤ (Nat.log 2 U : ℝ) + 2).trans
        (hlog'.trans
          (he.trans_eq
            (by
              dsimp only [G, R]; ring)))
  refine hcount hq S hT hσ hσ' hX hXU hY hU hR ?_ hl ?_ ?_ ?_ hS hsmall
  · have hb := mul_le_mul_of_nonneg_left hlog (by norm_num only : (0 : ℝ) ≤ 3)
    rw [← mul_assoc] at hb
    exact
      hb.trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hQ₁.le (by linarith only [hβε, hε.le]))
          (mul_nonneg (by norm_num only) hG))
  · have h₂ :=
      (le_max_left (2 : ℝ) (18 * G)).trans (hBR.trans (Real.rpow_le_rpow_of_exponent_le hQ₁.le hβε))
    calc
      _ ≤ Q ^ (ε / 64) * Q ^ (1 / 2 + ε / 64) :=
        mul_le_mul h₂ hu (Nat.cast_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hQ₁.le) _)
      _ = _ := by
        rw [← Real.rpow_add (zero_lt_one.trans hQ₁)]; congr 1; ring
  · intro n hn
    have hp := Finset.mem_Ioc.mp hn
    refine
      (cgl_mobius_coeff_smoothed_le X ((Nat.zero_lt_one.trans_le hX).trans hp.1) hp.2 hm₀
            (by linarith only [hY])).trans
        ?_
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact
      mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow (Nat.cast_nonneg _) hUQ (one_div_nonneg.mpr (Nat.cast_nonneg _))).trans
          (Real.rpow_le_rpow_of_exponent_le hQ₁.le hmβ))
        hA
  · intro j _ hj
    have h₂ :=
      (le_max_left (2 : ℝ) (18 * G)).trans (hBR.trans (Real.rpow_le_rpow_of_exponent_le hQ₁.le hβη))
    apply ingham_mobius_prefix_budget hQ₁ (hσ'.trans (by norm_num only)) hε hl hj h₂ hlog hR
    have hG' : 18 * G ≤ R ^ 2 :=
      ((le_max_right (2 : ℝ) (18 * G)).trans hBR).trans
        (by simpa only [pow_one] using pow_le_pow_right₀ hR₁ (by decide : 1 ≤ 2))
    calc
      _ = (18 * G) * (R * R) := by ring
      _ ≤ R ^ 2 * (R * R) := mul_le_mul_of_nonneg_right hG' (mul_nonneg hR.le hR.le)
      _ = _ := by
        dsimp only [R]
        rw [sq, ← Real.rpow_add (zero_lt_one.trans hQ₁), ← Real.rpow_add (zero_lt_one.trans hQ₁)]
        congr 1
        dsimp only [β]
        ring

/-- The class-I bound applies to completed zeros whose absolute shifted
integrals satisfy the critical-line cutoff. The contour shift supplies
the small-sum hypothesis of the Möbius large-value count. -/
theorem ingham_mobius_class_one_critical {η ε : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) :
    ∃ Q₀ C : ℝ,
      1 ≤ Q₀ ∧
        0 ≤ C ∧
        ∀ {q : ℕ} [NeZero q] (_hq : 1 < q) (S : Finset (DirichletCharacter ℂ q × ℂ × ℕ)) {T σ : ℝ}
          (_hT : 1 ≤ T) (_hQ : Q₀ ≤ (q : ℝ) * T) (_hσ : 17 / 30 ≤ σ) (_hσ' : σ ≤ 7 / 10) {X U : ℕ}
          (_hX : 1 ≤ X) (_hXU : X ≤ U) {Y : ℝ} (_hY : 6 ≤ Y) (_hU : 8 * Y * Real.log Y ≤ U)
          (_hl : ((q : ℝ) * T) ^ η ≤ X) (_hu : (U : ℝ) ≤ ((q : ℝ) * T) ^ (1 / 2 + ε / 64))
          (_hS :
            ∀ o ∈ S,
              o.1 ≠ 1 ∧
                σ ≤ o.2.1.re ∧
                o.2.1.re ≤ 1 ∧
                |o.2.1.im| + 1 / 2 ≤ T ∧
                o.1.completedLFunction o.2.1 = 0 ∧
                o.2.2 < analyticOrderNatAt o.1.completedLFunction o.2.1)
          (_hleft :
            ∀ o ∈ S,
              (∫ t : ℝ,
                  ‖cglRegularDetector o.1 X Y o.2.1
                      (((1 / 2 - o.2.1.re : ℝ) : ℂ) + Complex.I * t)‖) ≤
                Real.pi / 2),
          (S.card : ℝ) ≤ C * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε) := by
  obtain ⟨Q₀, C, hQ₀, hC, hcount⟩ := ingham_mobius_class_one_large hη hη₁ hε hε₁
  refine ⟨Q₀, C, hQ₀, hC, ?_⟩
  intro q _ hq S T σ hT hQ hσ hσ' X U hX hXU Y hY hU hl hu hS hleft
  refine hcount hq S hT hQ hσ hσ' hX hXU hY hU hl hu hS ?_
  intro o ho
  have hz := hS o ho
  exact
    cgl_mobius_small_of_critical_line hq o.1 hz.1 X (by linarith only [hY]) hz.2.2.2.2.1
      (by linarith only [hσ, hz.2.1]) hz.2.2.1 (hleft o ho)

/-- The inverse quadratic weight is nonnegative for every real input.
Invert the sum of one and a square to bound the family and window integrals. -/
private theorem ingham_weight_nonneg (x : ℝ) : 0 ≤ (1 + x ^ 2)⁻¹ := by
  exact inv_nonneg.mpr (add_nonneg zero_le_one (sq_nonneg x))

/-- Bound class-II occurrences using a single family moment with a height
envelope. The Jensen bound controls the bin multiplicity uniformly in the
character, and the bin kernel retains its decay outside `[-T,T]`. -/
theorem ingham_class_two_family_moment :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {q : ℕ} [NeZero q] (_hq : 1 < q) (S : Finset (DirichletCharacter ℂ q × ℂ × ℕ)) (X : ℕ)
          {T Y σ M : ℝ} (_hT : 1 ≤ T) (_hY : 1 ≤ Y) (_hσ : 17 / 30 ≤ σ) (_hσ' : σ ≤ 1)
          (_hS :
            ∀ o ∈ S,
              o.1 ≠ 1 ∧
                σ ≤ o.2.1.re ∧
                o.2.1.re ≤ 1 ∧
                |o.2.1.im| + 1 / 2 ≤ T ∧
                o.1.completedLFunction o.2.1 = 0 ∧
                o.2.2 < analyticOrderNatAt o.1.completedLFunction o.2.1)
          (_hleft :
            ∀ o ∈ S,
              Real.pi / 2 <
                ∫ t : ℝ,
                  ‖cglRegularDetector o.1 X Y o.2.1
                      (((1 / 2 - o.2.1.re : ℝ) : ℂ) + Complex.I * t)‖),
          let F (χ : DirichletCharacter ℂ q) (t : ℝ) :=
            (1 + (max 0 (|t| - T)) ^ 2)⁻¹ *
              ‖cglMobiusPolynomial χ X ⟨1 / 2, t⟩ * χ.LFunction ⟨1 / 2, t⟩‖ ^ 4
          let H : Finset (DirichletCharacter ℂ q) := by classical exact Finset.univ.erase 1
          (∀ χ ∈ H, MeasureTheory.Integrable (F χ)) →
            (∑ χ ∈ H, ∫ t, F χ t) ≤ M →
            (S.card : ℝ) ≤
              C * Y ^ (2 - 4 * σ) * (⌈3 * Real.log (18 * (q : ℝ) * T) / Real.log (30 / 29)⌉₊ : ℕ) *
                M := by
  classical
  obtain ⟨C, hC, hcount⟩ := cgl_class_two_count_fourth
  let K := 3 * ∑' j : ℤ, (1 + (j : ℝ) ^ 2)⁻¹
  have hK : 0 ≤ K := mul_nonneg (by norm_num only) (tsum_nonneg fun _ ↦ ingham_weight_nonneg _)
  refine ⟨C * K, mul_nonneg hC.le hK, ?_⟩
  intro q _ hq S X T Y σ M hT hY hσ hσ' hS hleft F H hi hm
  let B := ⌈3 * Real.log (18 * (q : ℝ) * T) / Real.log (30 / 29)⌉₊
  have hmap (o : DirichletCharacter ℂ q × ℂ × ℕ) (ho : o ∈ S) : o.1 ∈ H :=
    Finset.mem_erase.mpr ⟨(hS o ho).1, Finset.mem_univ _⟩
  have hsum : (∑ o ∈ S, cglCriticalFourth o.1 X o.2.1.im) ≤ K * (B : ℝ) * M := by
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    calc
      _ ≤ ∑ χ ∈ H, K * (B : ℝ) * ∫ t, F χ t := by
        apply Finset.sum_le_sum
        intro χ hχ
        let U := S.filter (fun o ↦ o.1 = χ)
        have he :
          (∑ o ∈ U, cglCriticalFourth o.1 X o.2.1.im) = ∑ o ∈ U, cglCriticalFourth χ X o.2.1.im :=
          Finset.sum_congr rfl fun o ho ↦ by rw [(Finset.mem_filter.mp ho).2]
        rw [he]
        apply
          cgl_fourth_sum_bin_bound hq χ (Finset.mem_erase.mp hχ).1 X U (fun o ↦ o.2.1.im) B _ (T :=
            T) _ (hi χ hχ)
        · intro j
          simpa only [U, Finset.filter_filter] using ingham_zero_bin_card hq S hT hσ hσ' hS χ j
        · intro o ho
          exact
            ((le_add_of_nonneg_right (by norm_num only : (0 : ℝ) ≤ 1 / 2))).trans
              (hS o (Finset.mem_filter.mp ho).1).2.2.2.1
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hm (mul_nonneg hK (Nat.cast_nonneg _))
  have hc :=
    hcount hq S X hY hσ
      (fun o ho ↦ ⟨(hS o ho).1, (hS o ho).2.1, (hS o ho).2.2.1, (hS o ho).2.2.2.2.1⟩) hleft
  exact
    hc.trans
      ((mul_le_mul_of_nonneg_left hsum
            (mul_nonneg hC.le (Real.rpow_nonneg (zero_le_one.trans hY) _))).trans_eq
        (by ring))

/-- An ordinary fourth moment over the nonprincipal family suffices for the
class-II count. The pointwise Möbius bound contributes the square of the
mollifier cutoff; the height envelope and bin factor are unchanged. -/
theorem ingham_class_two_ordinary_moment :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {q : ℕ} [NeZero q] (_hq : 1 < q) (S : Finset (DirichletCharacter ℂ q × ℂ × ℕ)) (X : ℕ)
          {T Y σ M : ℝ} (_hT : 1 ≤ T) (_hY : 1 ≤ Y) (_hσ : 17 / 30 ≤ σ) (_hσ' : σ ≤ 1)
          (_hS :
            ∀ o ∈ S,
              o.1 ≠ 1 ∧
                σ ≤ o.2.1.re ∧
                o.2.1.re ≤ 1 ∧
                |o.2.1.im| + 1 / 2 ≤ T ∧
                o.1.completedLFunction o.2.1 = 0 ∧
                o.2.2 < analyticOrderNatAt o.1.completedLFunction o.2.1)
          (_hleft :
            ∀ o ∈ S,
              Real.pi / 2 <
                ∫ t : ℝ,
                  ‖cglRegularDetector o.1 X Y o.2.1
                      (((1 / 2 - o.2.1.re : ℝ) : ℂ) + Complex.I * t)‖),
          let W (χ : DirichletCharacter ℂ q) (t : ℝ) :=
            (1 + (max 0 (|t| - T)) ^ 2)⁻¹ * ‖χ.LFunction ⟨1 / 2, t⟩‖ ^ 4
          let H : Finset (DirichletCharacter ℂ q) := by classical exact Finset.univ.erase 1
          (∀ χ ∈ H, MeasureTheory.Integrable (W χ)) →
            (∑ χ ∈ H, ∫ t, W χ t) ≤ M →
            (S.card : ℝ) ≤
              C * Y ^ (2 - 4 * σ) * (⌈3 * Real.log (18 * (q : ℝ) * T) / Real.log (30 / 29)⌉₊ : ℕ) *
                ((X : ℝ) ^ 2 * M) := by
  classical
  obtain ⟨C, hC, hcount⟩ := ingham_class_two_family_moment
  refine ⟨16 * C, mul_nonneg (by norm_num only) hC, ?_⟩
  intro q _ hq S X T Y σ M hT hY hσ hσ' hS hleft W H hi hm
  let F (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    (1 + (max 0 (|t| - T)) ^ 2)⁻¹ *
      ‖cglMobiusPolynomial χ X ⟨1 / 2, t⟩ * χ.LFunction ⟨1 / 2, t⟩‖ ^ 4
  let B := 16 * (X : ℝ) ^ 2
  have hB : 0 ≤ B := by exact mul_nonneg (by norm_num only) (sq_nonneg _)
  have hpt (χ : DirichletCharacter ℂ q) (t : ℝ) : F χ t ≤ B * W χ t := by
    exact
      (mul_le_mul_of_nonneg_left (cgl_critical_product_fourth_le χ X t)
            (ingham_weight_nonneg _)).trans_eq
        (by
          dsimp only [B, W]; ring)
  have hFi (χ : DirichletCharacter ℂ q) (hχ : χ ∈ H) : MeasureTheory.Integrable (F χ) := by
    have hne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
    let s (t : ℝ) : ℂ := ⟨1 / 2, t⟩
    have hs : Continuous s :=
      Complex.equivRealProdCLM.symm.continuous.comp
        ((continuous_const (y := (1 / 2 : ℝ))).prodMk continuous_id)
    have hW : Continuous (fun t : ℝ ↦ (1 + (max 0 (|t| - T)) ^ 2)⁻¹) := by
      have hh : Continuous (fun t : ℝ ↦ 1 + (max 0 (|t| - T)) ^ 2) := by fun_prop
      exact hh.inv₀ (fun t ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne')
    have hc : Continuous (F χ) :=
      hW.mul
        ((((cgl_mobius_poly_differentiable χ X).continuous.comp hs).mul
              ((DirichletCharacter.differentiable_LFunction hne).continuous.comp hs)).norm.pow
          4)
    refine
      ((hi χ hχ).const_mul B).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (ingham_weight_nonneg _) (pow_nonneg (norm_nonneg _) _))]
    exact hpt χ t
  have hmoment : (∑ χ ∈ H, ∫ t, F χ t) ≤ B * M := by
    calc
      _ ≤ ∑ χ ∈ H, ∫ t, B * W χ t :=
        Finset.sum_le_sum fun χ hχ ↦
          MeasureTheory.integral_mono (hFi χ hχ) ((hi χ hχ).const_mul B) (hpt χ)
      _ ≤ _ := by
        simp_rw [MeasureTheory.integral_const_mul]
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hm hB
  exact
    (hcount hq S X hT hY hσ hσ' hS hleft hFi hmoment).trans_eq
      (by
        dsimp only [B]; ring)

/-- Finite-window fourth moments suffice for the class-II estimate. A
geometric growth bound below the quadratic envelope's decay rate supplies
both full-line integrability and the bound on the aggregate energy. -/
theorem ingham_class_two_window_moments :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {q : ℕ} [NeZero q] (_hq : 1 < q) (S : Finset (DirichletCharacter ℂ q × ℂ × ℕ)) (X : ℕ)
          {T Y σ M r : ℝ} (_hT : 1 ≤ T) (_hY : 1 ≤ Y) (_hσ : 17 / 30 ≤ σ) (_hσ' : σ ≤ 1)
          (_hr₀ : 0 ≤ r) (_hr₄ : r < 4)
          (_hS :
            ∀ o ∈ S,
              o.1 ≠ 1 ∧
                σ ≤ o.2.1.re ∧
                o.2.1.re ≤ 1 ∧
                |o.2.1.im| + 1 / 2 ≤ T ∧
                o.1.completedLFunction o.2.1 = 0 ∧
                o.2.2 < analyticOrderNatAt o.1.completedLFunction o.2.1)
          (_hleft :
            ∀ o ∈ S,
              Real.pi / 2 <
                ∫ t : ℝ,
                  ‖cglRegularDetector o.1 X Y o.2.1
                      (((1 / 2 - o.2.1.re : ℝ) : ℂ) + Complex.I * t)‖),
          let H : Finset (DirichletCharacter ℂ q) := by classical exact Finset.univ.erase 1
          (∀ n : ℕ,
              (∑ χ ∈ H,
                  ∫ t in Set.Icc (-(2 ^ (n + 1) * T)) (2 ^ (n + 1) * T),
                    ‖χ.LFunction ⟨1 / 2, t⟩‖ ^ 4) ≤
                M * r ^ n) →
            (S.card : ℝ) ≤
              C * Y ^ (2 - 4 * σ) * (⌈3 * Real.log (18 * (q : ℝ) * T) / Real.log (30 / 29)⌉₊ : ℕ) *
                ((X : ℝ) ^ 2 * (M + M * r * (1 - r / 4)⁻¹)) := by
  classical
  obtain ⟨C, hC, hcount⟩ := ingham_class_two_ordinary_moment
  refine ⟨C, hC, ?_⟩
  intro q _ hq S X T Y σ M r hT hY hσ hσ' hr₀ hr₄ hS hleft H hwin
  let f (χ : DirichletCharacter ℂ q) (t : ℝ) := ‖χ.LFunction ⟨1 / 2, t⟩‖ ^ 4
  let g (t : ℝ) := ∑ χ ∈ H, f χ t
  let w (t : ℝ) := (1 + (max 0 (|t| - T)) ^ 2)⁻¹
  have hf (χ : DirichletCharacter ℂ q) (hχ : χ ∈ H) : Continuous (f χ) := by
    let z (t : ℝ) : ℂ := ⟨1 / 2, t⟩
    have hz : Continuous z :=
      Complex.equivRealProdCLM.symm.continuous.comp
        ((continuous_const (y := (1 / 2 : ℝ))).prodMk continuous_id)
    exact
      ((DirichletCharacter.differentiable_LFunction (Finset.mem_erase.mp hχ).1).continuous.comp
            hz).norm.pow
        4
  have hg : Continuous g := continuous_finsetSum _ hf
  have hfun :
    ∀ n : ℕ, (∫ t in Set.Icc (-(2 ^ (n + 1) * T)) (2 ^ (n + 1) * T), g t) ≤ M * r ^ n := by
    intro n
    dsimp only [g]
    rw [MeasureTheory.integral_finsetSum H
        (fun χ hχ ↦ (hf χ hχ).continuousOn.integrableOn_compact isCompact_Icc)]
    exact hwin n
  obtain ⟨hI, hM⟩ :=
    cgl_height_moment_of_dyadic g hg
      (fun t ↦ Finset.sum_nonneg fun χ _ ↦ pow_nonneg (norm_nonneg _) _) hT hr₀ hr₄ hfun
  have hi (χ : DirichletCharacter ℂ q) (hχ : χ ∈ H) :
    MeasureTheory.Integrable (fun t ↦ w t * f χ t) := by
    have hw : Continuous w := by
      have h : Continuous (fun t : ℝ ↦ 1 + (max 0 (|t| - T)) ^ 2) := by fun_prop
      exact h.inv₀ (fun t ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne')
    refine hI.mono' (hw.mul (hf χ hχ)).aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    have hw₀ : 0 ≤ w t := by exact ingham_weight_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg hw₀ (pow_nonneg (norm_nonneg _) _))]
    exact
      mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun χ ↦ f χ t) (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) hχ) hw₀
  apply hcount hq S X hT hY hσ hσ' hS hleft hi
  change (∑ χ ∈ H, ∫ t, w t * f χ t) ≤ _
  rw [← MeasureTheory.integral_finsetSum H hi]
  simpa only [g, Finset.mul_sum] using hM

/-- Choose the truncations for the smoothed Möbius detector. For sufficiently
large Q, the logarithmic tail cutoff at the square-root smoothing scale fits
inside any prescribed positive power slack. -/
theorem cgl_mobius_choose_lengths {η δ : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 2) (hδ : 0 < δ) :
    ∃ Q₀ : ℝ,
      1 ≤ Q₀ ∧
        ∀ {Q : ℝ},
          Q₀ ≤ Q →
            ∃ X U : ℕ,
              let Y := Q ^ (1 / 2 : ℝ)
              1 ≤ X ∧
                X ≤ U ∧
                6 ≤ Y ∧
                8 * Y * Real.log Y ≤ U ∧
                Q ^ η ≤ X ∧ (X : ℝ) ≤ 2 * Q ^ η ∧ (U : ℝ) ≤ Q ^ (1 / 2 + δ) := by
  let e := δ / 2
  have he : 0 < e := half_pos hδ
  let B := 8 * (1 + 1 / e)
  have hB : 1 ≤ B := by
    dsimp only [B]
    linarith only [one_div_pos.mpr he]
  let Q₀ := max 36 (B ^ (1 / e))
  refine ⟨Q₀, (by norm_num only : (1 : ℝ) ≤ 36).trans (le_max_left _ _), ?_⟩
  intro Q hQ
  have h36 : 36 ≤ Q := (le_max_left _ _).trans hQ
  have hQ₁ : 1 ≤ Q := (by norm_num only : (1 : ℝ) ≤ 36).trans h36
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ₁
  let Y := Q ^ (1 / 2 : ℝ)
  have hY : 6 ≤ Y := by
    dsimp only [Y]
    rw [← Real.sqrt_eq_rpow]
    have h : 6 ≤ Real.sqrt (36 : ℝ) := by
      nlinarith only [Real.sq_sqrt (by norm_num only : (0 : ℝ) ≤ 36), Real.sqrt_nonneg (36 : ℝ)]
    exact h.trans (Real.sqrt_le_sqrt h36)
  have hY₁ : 1 ≤ Y := (by norm_num only : (1 : ℝ) ≤ 6).trans hY
  let X := ⌈Q ^ η⌉₊
  have hX₁ : 1 ≤ X := Nat.one_le_cast.mp ((Real.one_le_rpow hQ₁ hη.le).trans (Nat.le_ceil _))
  have hX : (X : ℝ) ≤ 2 * Q ^ η :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg hQ₀.le _)).le.trans
      (by linarith only [Real.one_le_rpow hQ₁ hη.le])
  have hXY : (X : ℝ) ≤ 2 * Y :=
    hX.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ₁ hη₁) zero_le_two)
  have htail : 0 ≤ 8 * Y * Real.log Y := by
    exact mul_nonneg (mul_nonneg (by norm_num only) (zero_le_one.trans hY₁)) (Real.log_nonneg hY₁)
  let U := ⌈8 * Y * Real.log Y + X⌉₊
  have hU := Nat.le_ceil (8 * Y * Real.log Y + X)
  have hU' : (U : ℝ) ≤ 8 * (1 + Real.log Y) * Y := by
    have h := (Nat.ceil_lt_add_one (add_nonneg htail (Nat.cast_nonneg X))).le
    exact h.trans (by nlinarith only [hXY, hY₁])
  have hYQ : Y ≤ Q := by
    dsimp only [Y]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hQ₁ (show (1 / 2 : ℝ) ≤ 1 by norm_num only)
  have hlog := log_sampling_loss_le hY₁ hYQ he
  have hBQ : B ≤ Q ^ e := by
    have h : (B ^ (1 / e)) ^ e ≤ Q ^ e :=
      Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hB) _)
        ((le_max_right 36 (B ^ (1 / e))).trans hQ) he.le
    rwa [← Real.rpow_mul (zero_le_one.trans hB), one_div_mul_cancel he.ne', Real.rpow_one] at h
  refine ⟨X, U, hX₁, Nat.cast_le.mp (le_trans ?_ hU), hY, ?_, Nat.le_ceil _, hX, ?_⟩
  · linarith only [htail]
  · exact (le_add_of_nonneg_right (Nat.cast_nonneg X)).trans hU
  · calc
      _ ≤ 8 * (1 + Real.log Y) * Y := hU'
      _ ≤ B * Q ^ e * Y := by
        dsimp only [B]
        nlinarith only [mul_le_mul_of_nonneg_right hlog (zero_le_one.trans hY₁)]
      _ ≤ Q ^ e * Q ^ e * Y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBQ (Real.rpow_nonneg hQ₀.le _))
          (zero_le_one.trans hY₁)
      _ = _ := by
        dsimp only [Y, e]
        rw [← Real.rpow_add hQ₀, ← Real.rpow_add hQ₀]
        congr 1
        ring

/-- The class-II count has exponent `2(1-σ)+5ε/8` on the whole range
`17/30 ≤ σ ≤ 1`. This part uses the ordinary fourth moment and
does not constrain the class-I polynomial amplification. -/
theorem cgl_class_two_fourth_window {ε A : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hA : 0 ≤ A) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {q : ℕ} [NeZero q] (_hq : 1 < q) (S : Finset (DirichletCharacter ℂ q × ℂ × ℕ)) {T σ : ℝ}
          (_hT : 1 ≤ T) (_hσ : 17 / 30 ≤ σ) (_hσ' : σ ≤ 1) (X : ℕ)
          (_hX : (X : ℝ) ≤ 2 * ((q : ℝ) * T) ^ (ε / 16))
          (_hS :
            ∀ o ∈ S,
              o.1 ≠ 1 ∧
                σ ≤ o.2.1.re ∧
                o.2.1.re ≤ 1 ∧
                |o.2.1.im| + 1 / 2 ≤ T ∧
                o.1.completedLFunction o.2.1 = 0 ∧
                o.2.2 < analyticOrderNatAt o.1.completedLFunction o.2.1)
          (_hleft :
            ∀ o ∈ S,
              Real.pi / 2 <
                ∫ t : ℝ,
                  ‖cglRegularDetector o.1 X (((q : ℝ) * T) ^ (1 / 2 : ℝ)) o.2.1
                      (((1 / 2 - o.2.1.re : ℝ) : ℂ) + Complex.I * t)‖)
          (_hmoment :
            let H : Finset (DirichletCharacter ℂ q) := by classical exact Finset.univ.erase 1
            ∀ V : ℝ,
              T ≤ V →
                (∑ χ ∈ H, ∫ t in Set.Icc (-V) V, ‖χ.LFunction ⟨1 / 2, t⟩‖ ^ 4) ≤
                  A * ((q : ℝ) * V) ^ (1 + ε / 4)),
          (S.card : ℝ) ≤ C * ((q : ℝ) * T) ^ (2 - 2 * σ + 5 * ε / 8) := by
  classical
  let η := ε / 16
  let e := ε / 4
  have he : 0 < e := div_pos hε (by norm_num only)
  have he₁ : e < 1 := by
    dsimp only [e]; linarith only [hε₁]
  let r : ℝ := 2 ^ (1 + e)
  have hr : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have hr₄ : r < 4 := by
    have h :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num only : (1 : ℝ) < 2)
        (show 1 + e < 2 by linarith only [he₁])
    simpa only [Real.rpow_two, show (2 : ℝ) ^ 2 = 4 by norm_num only] using h
  let D := A * r * (1 + r * (1 - r / 4)⁻¹)
  have hD : 0 ≤ D := by
    have hd : 0 < 1 - r / 4 := by linarith only [hr₄]
    dsimp only [D]
    exact
      mul_nonneg (mul_nonneg hA hr.le)
        (add_nonneg zero_le_one (mul_nonneg hr.le (inv_nonneg.mpr hd.le)))
  obtain ⟨C₂, hC₂, hII⟩ := ingham_class_two_window_moments
  obtain ⟨G, hG, hcap⟩ := ingham_bin_cap_power e he
  refine ⟨4 * C₂ * G * D, mul_nonneg (mul_nonneg (mul_nonneg (by norm_num only) hC₂) hG) hD, ?_⟩
  intro q _ hq S T σ hT hσ hσ' X hX₀ hS hleft hmoment
  let Q := (q : ℝ) * T
  let Y := Q ^ (1 / 2 : ℝ)
  have hQ₀ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hq.le) hT
  have hQpos := zero_lt_one.trans_le hQ₀
  let M := A * r * Q ^ (1 + e)
  have hwin (n : ℕ) :
      let V := 2 ^ (n + 1) * T
      (∑ χ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ q)),
        ∫ t in Set.Icc (-V) V, ‖χ.LFunction ⟨1 / 2, t⟩‖ ^ 4) ≤
      M * r ^ n := by
    intro V
    have hV : T ≤ V := le_mul_of_one_le_left (zero_le_one.trans hT) (one_le_pow₀ (by norm_num only))
    refine (hmoment V hV).trans_eq ?_
    have hv : (q : ℝ) * V = (2 : ℝ) ^ (n + 1) * Q := by
      dsimp only [V, Q]
      ring
    rw [hv, Real.mul_rpow (pow_nonneg zero_le_two _) hQpos.le, ← Real.rpow_natCast, ←
      Real.rpow_mul zero_le_two]
    have hpow : (2 : ℝ) ^ (↑(n + 1) * (1 + e)) = r * r ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
      congr 1
      push_cast
      ring
    rw [hpow]
    dsimp only [M]
    ring
  have hY : 1 ≤ Y := Real.one_le_rpow hQ₀ (by norm_num only)
  have hcard₂ := hII hq S X hT hY hσ hσ' hr.le hr₄ hS hleft hwin
  let B := (⌈3 * Real.log (18 * (q : ℝ) * T) / Real.log (30 / 29)⌉₊ : ℕ)
  have hB : (B : ℝ) ≤ G * Q ^ e := hcap (Nat.one_le_cast.mpr (Nat.zero_lt_one.trans hq)) hT
  have hmoment' : M + M * r * (1 - r / 4)⁻¹ = D * Q ^ (1 + e) := by
    dsimp only [M, D]
    ring
  have hYpow : Y ^ (2 - 4 * σ) = Q ^ (1 - 2 * σ) := by
    dsimp only [Y]
    rw [← Real.rpow_mul hQpos.le]
    congr 1
    ring
  have hXpow : (X : ℝ) ^ 2 ≤ 4 * Q ^ (2 * η) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hX₀ 2).trans_eq ?_
    change (2 * Q ^ η) ^ 2 = _
    rw [mul_pow]
    conv_lhs =>
      arg 2; rw [← Real.rpow_two, ← Real.rpow_mul hQpos.le]
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num only, mul_comm η 2]
  rw [hmoment', hYpow] at hcard₂
  have hp := mul_le_mul hB hXpow (sq_nonneg _) (mul_nonneg hG (Real.rpow_nonneg hQpos.le _))
  have hp' :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hp (mul_nonneg hD (Real.rpow_nonneg hQpos.le (1 + e))))
      (mul_nonneg hC₂ (Real.rpow_nonneg hQpos.le (1 - 2 * σ)))
  calc
    _ ≤ C₂ * Q ^ (1 - 2 * σ) * ((B : ℝ) * (X : ℝ) ^ 2 * (D * Q ^ (1 + e))) :=
      hcard₂.trans_eq
        (by
          change C₂ * Q ^ (1 - 2 * σ) * (B : ℝ) * ((X : ℝ) ^ 2 * (D * Q ^ (1 + e))) = _; ring)
    _ ≤ C₂ * Q ^ (1 - 2 * σ) * ((G * Q ^ e) * (4 * Q ^ (2 * η)) * (D * Q ^ (1 + e))) := hp'
    _ = (4 * C₂ * G * D) * Q ^ (2 - 2 * σ + 2 * η + 2 * e) := by
      conv_rhs => rw [show 2 - 2 * σ + 2 * η + 2 * e = (1 - 2 * σ) + e + (2 * η) + (1 + e) by ring]
      simp only [Real.rpow_add hQpos]
      ring
    _ = _ := by
      congr 2
      dsimp only [η, e]
      ring

/-- In the Ingham strip, a near-linear ordinary fourth moment on finite
height windows gives the desired indexed zero count. The detector uses the
square-root smoothing scale and splits the occurrences by their shifted
integrals. Both class estimates use the same Möbius cutoff. -/
theorem cgl_lower_strip_of_fourth_moment {ε A : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hA : 0 ≤ A) :
    ∃ Q₀ C : ℝ,
      1 ≤ Q₀ ∧
        0 ≤ C ∧
          ∀ {q : ℕ} [NeZero q] (_hq : 1 < q) (S : Finset (DirichletCharacter ℂ q × ℂ × ℕ)) {T σ : ℝ}
            (_hT : 1 ≤ T) (_hQ : Q₀ ≤ (q : ℝ) * T) (_hσ : 17 / 30 ≤ σ) (_hσ' : σ ≤ 7 / 10)
            (_hS :
              ∀ o ∈ S,
                o.1 ≠ 1 ∧
                  σ ≤ o.2.1.re ∧
                  o.2.1.re ≤ 1 ∧
                  |o.2.1.im| + 1 / 2 ≤ T ∧
                  o.1.completedLFunction o.2.1 = 0 ∧
                  o.2.2 < analyticOrderNatAt o.1.completedLFunction o.2.1)
            (_hmoment :
              let H : Finset (DirichletCharacter ℂ q) := by classical exact Finset.univ.erase 1
              ∀ V : ℝ,
                T ≤ V →
                  (∑ χ ∈ H, ∫ t in Set.Icc (-V) V, ‖χ.LFunction ⟨1 / 2, t⟩‖ ^ 4) ≤
                    A * ((q : ℝ) * V) ^ (1 + ε / 4)),
            (S.card : ℝ) ≤ C * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε) := by
  classical
  let η := ε / 16
  have hη : 0 < η := div_pos hε (by norm_num only)
  have hη₁ : η ≤ 1 / 2 := by
    dsimp only [η]; linarith only [hε₁]
  obtain ⟨Q₁, hQ₁, hlen⟩ :=
    cgl_mobius_choose_lengths hη hη₁ (show 0 < ε / 64 from div_pos hε (by norm_num only))
  obtain ⟨Q₂, C₁, hQ₂, hC₁, hI⟩ :=
    ingham_mobius_class_one_critical hη (hη₁.trans (by norm_num only)) hε hε₁
  obtain ⟨C₂, hC₂, hII⟩ := cgl_class_two_fourth_window hε hε₁ hA
  refine ⟨max Q₁ Q₂, C₁ + C₂, hQ₁.trans (le_max_left _ _), add_nonneg hC₁ hC₂, ?_⟩
  intro q _ hq S T σ hT hQ hσ hσ' hS hmoment
  let Q := (q : ℝ) * T
  have hQ₀ : 1 ≤ Q := hQ₁.trans ((le_max_left _ _).trans hQ)
  obtain ⟨X, U, hX, hXU, hY, hU, hl, hX₀, hu⟩ := hlen ((le_max_left _ _).trans hQ)
  let Y := Q ^ (1 / 2 : ℝ)
  let F (o : DirichletCharacter ℂ q × ℂ × ℕ) :=
    ∫ t : ℝ, ‖cglRegularDetector o.1 X Y o.2.1 (((1 / 2 - o.2.1.re : ℝ) : ℂ) + Complex.I * t)‖
  let S₁ := S.filter (fun o ↦ F o ≤ Real.pi / 2)
  let S₂ := S.filter (fun o ↦ ¬F o ≤ Real.pi / 2)
  let E := (30 / 13 : ℝ) * (1 - σ) + ε
  have hcard₁ : (S₁.card : ℝ) ≤ C₁ * Q ^ E :=
    hI hq S₁ hT ((le_max_right _ _).trans hQ) hσ hσ' hX hXU hY hU hl hu
      (fun o ho ↦ hS o (Finset.mem_filter.mp ho).1) (fun _ ho ↦ (Finset.mem_filter.mp ho).2)
  have hcard₂' : (S₂.card : ℝ) ≤ C₂ * Q ^ E := by
    refine
      (hII hq S₂ hT hσ (by linarith only [hσ']) X hX₀ (fun o ho ↦ hS o (Finset.mem_filter.mp ho).1)
            (fun _ ho ↦ lt_of_not_ge (Finset.mem_filter.mp ho).2) hmoment).trans
        ?_
    exact
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hQ₀
          (by
            dsimp only [E]; linarith only [hσ', hε.le]))
        hC₂
  have hcard : (S₁.card : ℝ) + (S₂.card : ℝ) = S.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) (p := fun o ↦ F o ≤ Real.pi / 2)
  rw [← hcard]
  exact (add_le_add hcard₁ hcard₂').trans_eq (by ring)

/-- In the Ingham strip, it suffices to prove a near-linear fourth moment for
primitive nonprincipal characters. Change of level and the divisor bound
absorb the Euler factors before applying the combined detector count. -/
theorem cgl_lower_strip_of_primitive_fourth {ε A : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hA : 0 ≤ A)
    (hprim :
      ∀ {d : ℕ} [NeZero d] {T : ℝ},
        1 ≤ T →
          let P : Finset (DirichletCharacter ℂ d) := by
            classical exact (primitiveCharacters d).erase 1
          (∑ χ ∈ P, ∫ t in Set.Icc (-T) T, ‖χ.LFunction ⟨1 / 2, t⟩‖ ^ 4) ≤
            A * ((d : ℝ) * T) ^ (1 + ε / 8)) :
    ∃ Q₀ C : ℝ,
      1 ≤ Q₀ ∧
        0 ≤ C ∧
        ∀ {q : ℕ} [NeZero q] (_hq : 1 < q) (S : Finset (DirichletCharacter ℂ q × ℂ × ℕ)) {T σ : ℝ}
          (_hT : 1 ≤ T) (_hQ : Q₀ ≤ (q : ℝ) * T) (_hσ : 17 / 30 ≤ σ) (_hσ' : σ ≤ 7 / 10)
          (_hS :
            ∀ o ∈ S,
              o.1 ≠ 1 ∧
                σ ≤ o.2.1.re ∧
                o.2.1.re ≤ 1 ∧
                |o.2.1.im| + 1 / 2 ≤ T ∧
                o.1.completedLFunction o.2.1 = 0 ∧
                o.2.2 < analyticOrderNatAt o.1.completedLFunction o.2.1),
          (S.card : ℝ) ≤ C * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε) := by
  have hε₈ : 0 < ε / 8 := div_pos hε (by norm_num only)
  obtain ⟨B, hB, hmoment⟩ := cgl_nonprincipal_fourth_of_primitive hε₈.le hε₈ hA hprim
  obtain ⟨Q₀, C, hQ₀, hC, hcount⟩ := cgl_lower_strip_of_fourth_moment hε hε₁ hB
  refine ⟨Q₀, C, hQ₀, hC, ?_⟩
  intro q _ hq S T σ hT hQ hσ hσ' hS
  apply hcount hq S hT hQ hσ hσ' hS
  intro H V hV
  have h := hmoment (q := q) (hT.trans hV)
  simpa only [show 1 + ε / 8 + ε / 8 = 1 + ε / 4 by ring] using h

/-- The CGL lower strip has indexed density with exponent
`(30/13)(1-σ)+ε` for sufficiently large modulus-height product.
The primitive fourth-moment estimate supplies the analytic input to
the two-class detector count. -/
theorem cgl_lower_strip_density {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ Q₀ C : ℝ,
      1 ≤ Q₀ ∧
        0 ≤ C ∧
        ∀ {q : ℕ} [NeZero q] (_hq : 1 < q) (S : Finset (DirichletCharacter ℂ q × ℂ × ℕ)) {T σ : ℝ}
          (_hT : 1 ≤ T) (_hQ : Q₀ ≤ (q : ℝ) * T) (_hσ : 17 / 30 ≤ σ) (_hσ' : σ ≤ 7 / 10)
          (_hS :
            ∀ o ∈ S,
              o.1 ≠ 1 ∧
                σ ≤ o.2.1.re ∧
                o.2.1.re ≤ 1 ∧
                |o.2.1.im| + 1 / 2 ≤ T ∧
                o.1.completedLFunction o.2.1 = 0 ∧
                o.2.2 < analyticOrderNatAt o.1.completedLFunction o.2.1),
          (S.card : ℝ) ≤ C * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε) := by
  obtain ⟨A, hA, hprim⟩ :=
    cgl_primitive_fourth_uniform (show 0 < ε / 8 by linarith only [hε])
      (show ε / 8 ≤ 1 by linarith only [hε₁])
  exact cgl_lower_strip_of_primitive_fourth hε hε₁ hA hprim

/-- At a fixed conductor, the primitive rectangle count can be represented
by triples of a character, a zero and a natural multiplicity index.
The image preserves the exact rectangle count and fits the indexed
zero-density hypotheses after adding half a unit to the height. -/
private theorem cgl_primitive_rectangle_indexed {R J : ℕ} (j : Fin R) {σ : ℝ} (hσ : σ ≤ 1) :
    ∃ S : Finset (DirichletCharacter ℂ (j.val + 1) × ℂ × ℕ),
      (S.card : ℝ) = primitiveHeightZeros R j σ J ∧
        ∀ o ∈ S,
          o.1.IsPrimitive ∧
            o.1 ≠ 1 ∧
            σ ≤ o.2.1.re ∧
            o.2.1.re ≤ 1 ∧
            |o.2.1.im| + 1 / 2 ≤ (J : ℝ) + 1 / 2 ∧
            o.1.completedLFunction o.2.1 = 0 ∧
            o.2.2 < analyticOrderNatAt o.1.completedLFunction o.2.1 := by
  classical
  let L :
    Finset
      (Σ χ : DirichletCharacter ℂ (j.val + 1),
        Σ ρ : ℂ, Fin (analyticOrderNatAt χ.completedLFunction ρ)) :=
    Finset.univ.sigma fun χ ↦
      if hχ : χ ≠ 1 then
        if χ.IsPrimitive then
          DirichletL.completedZeroMultiplicityOccurrences χ hχ ((σ : ℂ) - (J : ℝ) * Complex.I)
            (1 + (J : ℝ) * Complex.I)
        else ∅
      else ∅
  let f
    (o :
      Σ χ : DirichletCharacter ℂ (j.val + 1),
        Σ ρ : ℂ, Fin (analyticOrderNatAt χ.completedLFunction ρ)) :
    DirichletCharacter ℂ (j.val + 1) × ℂ × ℕ := (o.1, o.2.1, o.2.2.val)
  have hf : Function.Injective f := by
    rintro ⟨χ, ρ, i⟩ ⟨ψ, γ, k⟩ h
    change (χ, ρ, i.val) = (ψ, γ, k.val) at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, hi⟩ := h
    have hk : i = k := Fin.ext hi
    subst k
    rfl
  refine ⟨L.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf]
    simp only [L, Finset.card_sigma, Nat.cast_sum, primitiveHeightZeros]
    apply Finset.sum_congr rfl
    intro χ _
    by_cases hχ : χ ≠ 1
    · by_cases hp : χ.IsPrimitive
      · simp only [dite_eq_left hχ, ite_eq_left hp, dite_eq_left hp, DirichletL.completedZeroCount]
        exact (DirichletL.completedMultiplicityCount_eq_card χ hχ _ _).symm
      · simp only [dite_eq_left hχ, ite_eq_right hp, dite_eq_right hp, Finset.card_empty,
          Nat.cast_zero]
    · simp only [dite_eq_right hχ, Finset.card_empty, Nat.cast_zero]
  · intro o ho
    obtain ⟨⟨χ, ρ, i⟩, hm, rfl⟩ := Finset.mem_image.mp ho
    have hm' := (Finset.mem_sigma.mp hm).2
    by_cases hχ : χ ≠ 1
    · by_cases hp : χ.IsPrimitive
      · simp only [dite_eq_left hχ, ite_eq_left hp, DirichletL.completedZeroMultiplicityOccurrences,
          Finset.mem_sigma, Finset.mem_univ, and_true] at hm'
        obtain ⟨hbox, hz⟩ := DirichletL.mem_completedZerosInRectangle_iff.mp hm'
        rw [DirichletL.completedRectangleBox, Rectangle.rectangleClosedBox,
          Complex.mem_reProdIm] at hbox
        obtain ⟨hr, hi⟩ := hbox
        have hJ : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.one_re, Complex.one_im, mul_zero, sub_zero, add_zero, zero_add, mul_one,
          zero_sub] at hr hi
        rw [Set.uIcc_of_le hσ] at hr
        rw [Set.uIcc_of_le (by linarith only [hJ])] at hi
        exact ⟨hp, hχ, hr.1, hr.2, add_le_add_left (abs_le.mpr hi) _, hz, i.isLt⟩
      · simp only [dite_eq_left hχ, ite_eq_right hp, Finset.notMem_empty] at hm'
    · simp only [dite_eq_right hχ, Finset.notMem_empty] at hm'

/-- For natural conductor and height, every real power of their product is nonnegative.
Combine the two cast bounds before applying the real power bound in rectangle estimates. -/
private theorem cgl_product_rpow_nonneg (q J : ℕ) (a : ℝ) : 0 ≤ ((q : ℝ) * J) ^ a := by
  exact Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _

/-- Pass a fixed-level indexed estimate to primitive rectangles at
integer height. A constant height enlargement absorbs the initial
modulus-height cutoff and preserves smoothness. -/
private theorem cgl_rectangle_of_indexed {ε Q₀ C lo hi w : ℝ} {smooth : Prop} (hε₁ : ε ≤ 1)
    (hw₁ : w ≤ 30 / 13) (hQ₀ : 1 ≤ Q₀) (hC : 0 ≤ C) (hlo : 17 / 30 ≤ lo) (hhi : hi ≤ 1)
    (hcount :
      ∀ {q : ℕ} [NeZero q],
        1 < q →
          ∀ (S : Finset (DirichletCharacter ℂ q × ℂ × ℕ)) {T σ : ℝ},
            1 ≤ T →
              Q₀ ≤ (q : ℝ) * T →
              (smooth → ∀ p ∈ q.primeFactors, (p : ℝ) ≤ T) →
              lo ≤ σ →
              σ ≤ hi →
              (∀ o ∈ S, o.1.IsPrimitive) →
              (∀ o ∈ S,
                o.1 ≠ 1 ∧
                  σ ≤ o.2.1.re ∧
                  o.2.1.re ≤ 1 ∧
                  |o.2.1.im| + 1 / 2 ≤ T ∧
                  o.1.completedLFunction o.2.1 = 0 ∧
                  o.2.2 < analyticOrderNatAt o.1.completedLFunction o.2.1) →
              (S.card : ℝ) ≤ C * ((q : ℝ) * T) ^ (w * (1 - σ) + ε)) :
    ∃ K : ℝ,
      0 ≤ K ∧
        ∀ {R J : ℕ} (j : Fin R) {σ : ℝ},
          1 ≤ J →
            (smooth → ∀ p ∈ (j.val + 1).primeFactors, p ≤ J) →
            lo ≤ σ →
            σ ≤ hi →
            primitiveHeightZeros R j σ J ≤ K * (((j.val + 1 : ℕ) : ℝ) * J) ^ (w * (1 - σ) + ε) := by
  let A := Q₀ + 1
  have hA : 1 ≤ A := by
    dsimp only [A]; linarith only [hQ₀]
  refine ⟨C * A ^ 2, mul_nonneg hC (sq_nonneg _), ?_⟩
  intro R J j σ hJ hs hσ hσ'
  obtain ⟨S, hS, hmem⟩ := cgl_primitive_rectangle_indexed (J := J) j (hσ'.trans hhi)
  let d := j.val + 1
  let T := A * (J : ℝ)
  let a := w * (1 - σ) + ε
  have hJ' : 1 ≤ (J : ℝ) := Nat.one_le_cast.mpr hJ
  have hd' : 1 ≤ (d : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos j.val)
  have hT : A ≤ T := le_mul_of_one_le_right (zero_le_one.trans hA) hJ'
  have hQa : Q₀ ≤ (d : ℝ) * T :=
    (le_add_of_nonneg_right zero_le_one : Q₀ ≤ A).trans
      (hT.trans (le_mul_of_one_le_left (zero_le_one.trans (hA.trans hT)) hd'))
  have ht : (J : ℝ) + 1 / 2 ≤ T := by
    dsimp only [T, A]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hQ₀) (sub_nonneg.mpr hJ'), hQ₀, hJ']
  have hpow : A ^ a ≤ A ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast A (2 : ℕ)]
    refine Real.rpow_le_rpow_of_exponent_le hA ?_
    dsimp only [a]
    norm_num only [Nat.cast_ofNat]
    have hnonneg := sub_nonneg.mpr (hσ'.trans hhi)
    have hwa := mul_le_mul_of_nonneg_right hw₁ hnonneg
    linarith only [hσ, hlo, hε₁, hwa]
  rw [← hS]
  change (S.card : ℝ) ≤ C * A ^ 2 * ((d : ℝ) * J) ^ a
  by_cases hd₂ : 1 < d
  · let : NeZero d := ⟨(Nat.succ_pos j.val).ne'⟩
    have hs' (o : DirichletCharacter ℂ d × ℂ × ℕ) (ho : o ∈ S) :
      o.1 ≠ 1 ∧
        σ ≤ o.2.1.re ∧
        o.2.1.re ≤ 1 ∧
        |o.2.1.im| + 1 / 2 ≤ T ∧
        o.1.completedLFunction o.2.1 = 0 ∧
        o.2.2 < analyticOrderNatAt o.1.completedLFunction o.2.1 := by
      obtain ⟨_, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hmem o ho
      exact ⟨h₁, h₂, h₃, h₄.trans ht, h₅, h₆⟩
    have hsT (h : smooth) (p : ℕ) (hp : p ∈ d.primeFactors) : (p : ℝ) ≤ T := by
      exact
        (Nat.cast_le.mpr (hs h p hp)).trans
          ((le_mul_of_one_le_left (zero_le_one.trans hJ') hA) : (J : ℝ) ≤ T)
    refine (hcount hd₂ S (hA.trans hT) hQa hsT hσ hσ' (fun o ho ↦ (hmem o ho).1) hs').trans ?_
    change C * ((d : ℝ) * T) ^ a ≤ _
    rw [show (d : ℝ) * T = A * ((d : ℝ) * J) by
        dsimp only [T]; ring,
      Real.mul_rpow (zero_le_one.trans hA) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), ←
      mul_assoc]
    exact
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) (cgl_product_rpow_nonneg _ _ _)
  · have hd₁ : d = 1 := (Nat.le_of_not_gt hd₂).antisymm (Nat.succ_pos j.val)
    have hone (k : ℕ) (hk : k = 1) (χ : DirichletCharacter ℂ k) : χ = 1 := by
      subst k
      exact χ.level_one
    have hnone (o : DirichletCharacter ℂ d × ℂ × ℕ) (ho : o ∈ S) : False := by
      exact (hmem o ho).2.1 (hone d hd₁ o.1)
    have hz : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr hnone
    rw [hz, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg hC (sq_nonneg _)) (cgl_product_rpow_nonneg _ _ _)

/-- The fixed-conductor rectangle bound is uniform at natural heights at
least one, including small modulus-height products. Enlarge the height by
a fixed factor to reach the indexed density theorem's threshold. -/
theorem cgl_primitive_rectangle_density {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {R J : ℕ} (j : Fin R) {σ : ℝ},
          1 ≤ J →
            17 / 30 ≤ σ →
            σ ≤ 7 / 10 →
            primitiveHeightZeros R j σ J ≤
              C * (((j.val + 1 : ℕ) : ℝ) * J) ^ ((30 / 13) * (1 - σ) + ε) := by
  obtain ⟨Q₀, C, hQ₀, hC, hcount⟩ := cgl_lower_strip_density hε hε₁
  obtain ⟨K, hK, hrect⟩ :=
    cgl_rectangle_of_indexed (smooth := False) (w := 30 / 13) hε₁ le_rfl hQ₀ hC
      (le_refl (17 / 30 : ℝ)) (by norm_num only : (7 / 10 : ℝ) ≤ 1)
      (by
        intro q inst hq S T σ hT hQ _ hlo hhi _ hS
        exact hcount hq S hT hQ hlo hhi hS)
  refine ⟨K, hK, ?_⟩
  intro R J j σ hJ hlo hhi
  exact hrect j hJ False.elim hlo hhi

/-- Sum rectangle bounds over divisor conductors and absorb the divisor
count with half of the power margin. Smoothness passes to each divisor. -/
private theorem cgl_divisor_ledger_of_rectangles {ε A lo hi w : ℝ} {smooth : Prop} (hε : 0 < ε)
    (hw : 0 ≤ w) (hA : 0 ≤ A) (hband : hi ≤ 1)
    (hlocal :
      ∀ {R J : ℕ} (j : Fin R) {σ : ℝ},
        1 ≤ J →
          (smooth → ∀ p ∈ (j.val + 1).primeFactors, p ≤ J) →
          lo ≤ σ →
          σ ≤ hi →
          primitiveHeightZeros R j σ J ≤ A * (((j.val + 1 : ℕ) : ℝ) * J) ^ (w * (1 - σ) + ε / 2)) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {R q J : ℕ},
          0 < q →
            1 ≤ J →
            ∀ {σ : ℝ},
              (smooth → ∀ p ∈ q.primeFactors, p ≤ J) →
                lo ≤ σ →
                σ ≤ hi →
                (((occurrenceLedger R σ J).filter (fun o ↦ o.1.val + 1 ∣ q)).card : ℝ) ≤
                  C * ((q : ℝ) * J) ^ (w * (1 - σ) + ε) := by
  let η := ε / 2
  have hη : 0 < η := by
    dsimp only [η]; linarith only [hε]
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / η)
  have hmR : 0 < (m : ℝ) := (one_div_pos.mpr hη).trans hm
  have hm₀ : 0 < m := Nat.cast_pos.mp hmR
  have hmη : 1 / (m : ℝ) ≤ η := by
    exact (div_le_iff₀ hmR).mpr (by linarith only [(div_lt_iff₀ hη).mp hm])
  let D := (NumberTheory.Heilbronn.divisorPowerBoundConstant m : ℝ) ^ (1 / (m : ℝ))
  have hD : 0 ≤ D := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨D * A, mul_nonneg hD hA, ?_⟩
  intro R q J hq hJ σ hs hlo hhi
  let Q := (q : ℝ) * J
  let a := w * (1 - σ) + η
  have ha : 0 ≤ a := add_nonneg (mul_nonneg hw (sub_nonneg.mpr (hhi.trans hband))) hη.le
  have hQ : (q : ℝ) ≤ Q := le_mul_of_one_le_right (Nat.cast_nonneg q) (Nat.one_le_cast.mpr hJ)
  have hQ₁ : 1 ≤ Q := (Nat.one_le_cast.mpr hq).trans hQ
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ₁
  have hdiv : (q.divisors.card : ℝ) ≤ D * Q ^ η := by
    have h := divisors_card_le_at_cutoff hq (le_refl q) hm₀
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at h
    exact
      h.trans
        (mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow (Nat.cast_nonneg _) hQ (one_div_nonneg.mpr hmR.le)).trans
            (Real.rpow_le_rpow_of_exponent_le hQ₁ hmη))
          hD)
  refine (divisor_ledger_le_sum R q hq σ J).trans ?_
  calc
    _ ≤ ∑ _d ∈ q.divisors, A * Q ^ a := by
      apply Finset.sum_le_sum
      intro d hd
      have hd₀ := Nat.pos_of_mem_divisors hd
      simp only [dite_eq_left hd₀]
      have hd' : d - 1 + 1 = d := Nat.sub_add_cancel hd₀
      have hds : smooth → ∀ p ∈ (d - 1 + 1).primeFactors, p ≤ J := by
        intro hh p hp
        rw [hd'] at hp
        exact
          hs hh p
            (Nat.mem_primeFactors.mpr
              ⟨Nat.prime_of_mem_primeFactors hp,
                (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors hd), hq.ne'⟩)
      have h := hlocal (⟨d - 1, Nat.pred_lt hd₀.ne'⟩ : Fin d) hJ hds hlo hhi
      change primitiveHeightZeros d _ σ J ≤ _
      simp only [hd'] at h
      exact
        h.trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hd)))
                (Nat.cast_nonneg _))
              ha)
            hA)
    _ = (q.divisors.card : ℝ) * (A * Q ^ a) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (D * Q ^ η) * (A * Q ^ a) :=
      mul_le_mul_of_nonneg_right hdiv (mul_nonneg hA (Real.rpow_nonneg hQ₀.le _))
    _ = _ := by
      rw [show (D * Q ^ η) * (A * Q ^ a) = (D * A) * (Q ^ η * Q ^ a) by ring, ← Real.rpow_add hQ₀]
      congr 2
      dsimp only [η, a]
      ring

/-- On the CGL lower strip the divisor-filtered occurrence ledger has the
same density exponent as a fixed conductor. Use half the exponent margin
for the fixed-conductor bound and half to absorb the number of divisors. -/
theorem cgl_divisor_ledger_lower_density {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {R q J : ℕ} (_hq : 0 < q) (_hJ : 1 ≤ J) {σ : ℝ},
          17 / 30 ≤ σ →
            σ ≤ 7 / 10 →
            (((occurrenceLedger R σ J).filter (fun o ↦ o.1.val + 1 ∣ q)).card : ℝ) ≤
              C * ((q : ℝ) * J) ^ ((30 / 13) * (1 - σ) + ε) := by
  have hη : 0 < ε / 2 := by linarith only [hε]
  obtain ⟨A, hA, hlocal⟩ :=
    cgl_primitive_rectangle_density hη (show ε / 2 ≤ 1 by linarith only [hε₁])
  obtain ⟨C, hC, h⟩ :=
    cgl_divisor_ledger_of_rectangles (smooth := False) (w := 30 / 13) hε (by norm_num only) hA
      (by norm_num only : (7 / 10 : ℝ) ≤ 1)
      (by
        intro R J j σ hJ _ hlo hhi
        exact hlocal j hJ hlo hhi)
  refine ⟨C, hC, ?_⟩
  intro R q J hq hJ σ hlo hhi
  exact h hq hJ False.elim hlo hhi

/-- The AGP lower residual density now needs analytic inputs only above
0.7. The fixed-conductor fourth-moment argument and divisor summation
supply the first band without a zero-counting hypothesis. -/
theorem cgl_supply_agp_lower_above_seven {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ,
      0 ≤ K ∧
        ∀ {q H P : ℕ} (_hq : 1 < q) (_hs : ∀ p ∈ q.primeFactors, p ≤ P)
          (_hgap : Real.log (P : ℝ) ≤ Real.log (q : ℝ) / 10000),
          (∀ J : ℕ,
              2 ≤ J →
                J ≤ H →
                  (∀ p ∈ q.primeFactors, p ≤ J) →
                    ∀ σ : ℝ,
                      7 / 10 < σ →
                        σ ≤ 4 / 5 →
                          let Q := (q : ℝ) * J
                          let N :=
                            (((occurrenceLedger q σ J).filter (fun o ↦ o.1.val + 1 ∣ q)).card : ℝ)
                          (σ < 353 / 500 → N ≤ C * Q ^ ((30 / 13) * (1 - σ) + 1 / 100000000)) ∧
                            (353 / 500 ≤ σ →
                              ∀ d : ℕ,
                                d ∣ q →
                                  let a := Real.log (d : ℝ) / Real.log Q
                                  let b := a + Real.log (J : ℝ) / Real.log Q
                                  N ≤ C * cglDirectDensitySum Q a b σ (1 / 100000000))) →
            AGP.SmoothLowerDensityBeyond K H q := by
  obtain ⟨A, hA, hlow⟩ :=
    cgl_divisor_ledger_lower_density (show (0 : ℝ) < 1 / 100000000 by norm_num only)
      (show (1 / 100000000 : ℝ) ≤ 1 by norm_num only)
  refine ⟨max A (4 * C), hA.trans (le_max_left _ _), ?_⟩
  intro q H P hq hs hgap hinput J hJ hH hJp σ hlo hhi _
  have hJ₁ : 1 ≤ J := (by decide : 1 ≤ 2).trans hJ
  have hJ₀ : 0 < J := Nat.zero_lt_one.trans_le hJ₁
  have hq₀ : 0 < q := Nat.zero_lt_one.trans hq
  have hqQ : (q : ℝ) ≤ (q : ℝ) * J :=
    le_mul_of_one_le_right (Nat.cast_nonneg q) (Nat.one_le_cast.mpr hJ₁)
  have hg :=
    hgap.trans
      (div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hq₀) hqQ) (by norm_num only))
  refine
    (Nat.cast_le.mpr
          (Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))).trans
      ?_
  by_cases hσ : σ ≤ 7 / 10
  · exact
      (hlow (R := q) hq₀ hJ₁ (by linarith only [hlo]) hσ).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (cgl_product_rpow_nonneg _ _ _))
  · obtain ⟨hm, hh⟩ := hinput J hJ hH hJp σ (lt_of_not_ge hσ) hhi
    by_cases hu : 353 / 500 ≤ σ
    · exact
        (cgl_direct_strip_bound hq hJ₀ hs hg hu hhi hC (hh hu)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (cgl_product_rpow_nonneg _ _ _))
    · exact
        (hm (lt_of_not_ge hu)).trans
          (mul_le_mul_of_nonneg_right ((by linarith only [hC] : C ≤ 4 * C).trans (le_max_right _ _))
            (cgl_product_rpow_nonneg _ _ _))

/-- Supply the AGP lower residual condition from the four-term estimate
where its adaptive divisor exists and from a separate estimate only at
insufficient heights below 1200039/1700000. The band through 0.7 is unconditional. -/
theorem cgl_supply_agp_lower_adaptive {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ,
      0 ≤ K ∧
        ∀ {q H P : ℕ} (_hq : 1 < q) (_hs : ∀ p ∈ q.primeFactors, p ≤ P)
          (_hgap : Real.log (P : ℝ) ≤ Real.log (q : ℝ) / 10000),
          (∀ J : ℕ,
              2 ≤ J →
                J ≤ H →
                  (∀ p ∈ q.primeFactors, p ≤ J) →
                    ∀ σ : ℝ,
                      7 / 10 < σ →
                        σ ≤ 4 / 5 →
                          let Q := (q : ℝ) * J
                          let N :=
                            (((occurrenceLedger q σ J).filter (fun o ↦ o.1.val + 1 ∣ q)).card : ℝ)
                          let M := Real.log (P : ℝ) + ((120 - 170 * σ) / 39) * Real.log Q
                          (σ < 1200039 / 1700000 →
                              Real.log (J : ℝ) < M →
                              N ≤ C * Q ^ ((30 / 13) * (1 - σ) + 1 / 100000000)) ∧
                            (M ≤ Real.log (J : ℝ) →
                              ∀ d : ℕ,
                                d ∣ q →
                                  Real.log (q : ℝ) / 2 ≤ Real.log (d : ℝ) →
                                    let a := Real.log (d : ℝ) / Real.log Q
                                    let b := a + Real.log (J : ℝ) / Real.log Q
                                    N ≤ C * cglDirectDensitySum Q a b σ (1 / 100000000))) →
            AGP.SmoothLowerDensityBeyond K H q := by
  obtain ⟨A, hA, hlow⟩ :=
    cgl_divisor_ledger_lower_density (show (0 : ℝ) < 1 / 100000000 by norm_num only)
      (show (1 / 100000000 : ℝ) ≤ 1 by norm_num only)
  refine ⟨max A (4 * C), hA.trans (le_max_left _ _), ?_⟩
  intro q H P hq hs hgap hinput J hJ hH hJp σ hlo hhi _
  have hJ₁ : 1 ≤ J := (by decide : 1 ≤ 2).trans hJ
  have hJ₀ : 0 < J := Nat.zero_lt_one.trans_le hJ₁
  have hq₀ : 0 < q := Nat.zero_lt_one.trans hq
  have hqQ : (q : ℝ) ≤ (q : ℝ) * J :=
    le_mul_of_one_le_right (Nat.cast_nonneg q) (Nat.one_le_cast.mpr hJ₁)
  have hg :=
    hgap.trans
      (div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hq₀) hqQ) (by norm_num only))
  refine
    (Nat.cast_le.mpr
          (Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))).trans
      ?_
  by_cases hσ : σ ≤ 7 / 10
  · exact
      (hlow (R := q) hq₀ hJ₁ (by linarith only [hlo]) hσ).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (cgl_product_rpow_nonneg _ _ _))
  · obtain ⟨hm, hh⟩ := hinput J hJ hH hJp σ (lt_of_not_ge hσ) hhi
    by_cases ht :
      Real.log (P : ℝ) + ((120 - 170 * σ) / 39) * Real.log ((q : ℝ) * J) ≤ Real.log (J : ℝ)
    · exact
        (cgl_adaptive_strip_bound hq hJ₀ hs hg (le_of_not_ge hσ) hhi hC ht (hh ht)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (cgl_product_rpow_nonneg _ _ _))
    · have hu : σ < 1200039 / 1700000 :=
        lt_of_not_ge fun hu ↦ ht (cgl_adaptive_height_of_threshold hq hJ₀ hg hu)
      exact
        (hm hu (lt_of_not_ge ht)).trans
          (mul_le_mul_of_nonneg_right ((by linarith only [hC] : C ≤ 4 * C).trans (le_max_right _ _))
            (cgl_product_rpow_nonneg _ _ _))

/-- An indexed class-I bound of slope at least two combines with the fourth-moment
class-II bound on any subinterval of the zero detector's valid band. -/
private theorem cgl_smooth_band_of_class_one {ε Q₁ C₁ lo hi w : ℝ} {prim : Prop} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (hl : 17 / 30 ≤ lo) (hh : hi ≤ 1) (hw : 2 ≤ w) (hQ₁ : 1 ≤ Q₁) (hC₁ : 0 ≤ C₁)
    (hclass :
      ∀ {q : ℕ} [NeZero q],
        1 < q →
          ∀ (S : Finset (DirichletCharacter ℂ q × ℂ × ℕ)) {T σ : ℝ},
            1 ≤ T →
              Q₁ ≤ (q : ℝ) * T →
                (∀ p ∈ q.primeFactors, (p : ℝ) ≤ T) →
                  lo ≤ σ →
                    σ ≤ hi →
                      (prim → ∀ o ∈ S, o.1.IsPrimitive) →
                        ∀ {X U : ℕ},
                          1 ≤ X →
                            X ≤ U →
                              let Q := (q : ℝ) * T
                              let Y := Q ^ (1 / 2 : ℝ)
                              6 ≤ Y →
                                8 * Y * Real.log Y ≤ U →
                                Q ^ (ε / 16) ≤ X →
                                (X : ℝ) ≤ 2 * Q ^ (ε / 16) →
                                (U : ℝ) ≤ Q ^ (1 / 2 + ε / 64) →
                                (∀ o ∈ S,
                                  o.1 ≠ 1 ∧
                                    σ ≤ o.2.1.re ∧
                                    o.2.1.re ≤ 1 ∧
                                    |o.2.1.im| + 1 / 2 ≤ T ∧
                                    o.1.completedLFunction o.2.1 = 0 ∧
                                    o.2.2 < analyticOrderNatAt o.1.completedLFunction o.2.1) →
                                (∀ o ∈ S,
                                  (∫ t : ℝ,
                                      ‖cglRegularDetector o.1 X Y o.2.1
                                          (((1 / 2 - o.2.1.re : ℝ) : ℂ) + Complex.I * t)‖) ≤
                                    Real.pi / 2) →
                                (S.card : ℝ) ≤ C₁ * Q ^ (w * (1 - σ) + ε)) :
    ∃ Q₀ C : ℝ,
      1 ≤ Q₀ ∧
        0 ≤ C ∧
        ∀ {q : ℕ} [NeZero q],
          1 < q →
            ∀ (S : Finset (DirichletCharacter ℂ q × ℂ × ℕ)) {T σ : ℝ},
              1 ≤ T →
                Q₀ ≤ (q : ℝ) * T →
                (∀ p ∈ q.primeFactors, (p : ℝ) ≤ T) →
                lo ≤ σ →
                σ ≤ hi →
                (prim → ∀ o ∈ S, o.1.IsPrimitive) →
                (∀ o ∈ S,
                  o.1 ≠ 1 ∧
                    σ ≤ o.2.1.re ∧
                    o.2.1.re ≤ 1 ∧
                    |o.2.1.im| + 1 / 2 ≤ T ∧
                    o.1.completedLFunction o.2.1 = 0 ∧
                    o.2.2 < analyticOrderNatAt o.1.completedLFunction o.2.1) →
                (S.card : ℝ) ≤ C * ((q : ℝ) * T) ^ (w * (1 - σ) + ε) := by
  classical
  have hη : 0 < ε / 16 := by linarith only [hε]
  obtain ⟨Q₂, hQ₂, hlen⟩ :=
    cgl_mobius_choose_lengths hη (show ε / 16 ≤ 1 / 2 by linarith only [hε₁])
      (show 0 < ε / 64 by linarith only [hε])
  obtain ⟨A, hA, hprim⟩ :=
    cgl_primitive_fourth_uniform (show 0 < ε / 8 by linarith only [hε])
      (show ε / 8 ≤ 1 by linarith only [hε₁])
  have hε₈ : 0 < ε / 8 := by linarith only [hε]
  obtain ⟨B, hB, hmoment⟩ := cgl_nonprincipal_fourth_of_primitive hε₈.le hε₈ hA hprim
  obtain ⟨C₂, hC₂, hII⟩ := cgl_class_two_fourth_window hε hε₁ hB
  refine ⟨max Q₁ Q₂, C₁ + C₂, hQ₁.trans (le_max_left _ _), add_nonneg hC₁ hC₂, ?_⟩
  intro q inst hq S T σ hT hQ hs hσ hσ' hprimS hS
  let Q := (q : ℝ) * T
  let Y := Q ^ (1 / 2 : ℝ)
  let E := w * (1 - σ) + ε
  obtain ⟨X, U, hX, hXU, hY, hU, hXl, hX₀, hu⟩ := hlen ((le_max_right _ _).trans hQ)
  let F (o : DirichletCharacter ℂ q × ℂ × ℕ) :=
    ∫ t : ℝ, ‖cglRegularDetector o.1 X Y o.2.1 (((1 / 2 - o.2.1.re : ℝ) : ℂ) + Complex.I * t)‖
  let S₁ := S.filter (fun o ↦ F o ≤ Real.pi / 2)
  let S₂ := S.filter (fun o ↦ ¬F o ≤ Real.pi / 2)
  have h₁ : (S₁.card : ℝ) ≤ C₁ * Q ^ E :=
    hclass hq S₁ hT ((le_max_left _ _).trans hQ) hs hσ hσ'
      (fun hp o ho ↦ hprimS hp o (Finset.mem_filter.mp ho).1) hX hXU hY hU hXl hX₀ hu
      (fun o ho ↦ hS o (Finset.mem_filter.mp ho).1) (fun _ ho ↦ (Finset.mem_filter.mp ho).2)
  have h₂ : (S₂.card : ℝ) ≤ C₂ * Q ^ E := by
    refine
      (hII hq S₂ hT (hl.trans hσ) (hσ'.trans hh) X hX₀ (fun o ho ↦ hS o (Finset.mem_filter.mp ho).1)
            (fun _ ho ↦ lt_of_not_ge (Finset.mem_filter.mp ho).2) (fun V hV ↦ ?_)).trans
        ?_
    · simpa only [show 1 + ε / 8 + ε / 8 = 1 + ε / 4 by ring] using hmoment (q := q) (hT.trans hV)
    · exact
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (hQ₂.trans ((le_max_right _ _).trans hQ))
            (by
              dsimp only [E]
              have hr := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr (hσ'.trans hh))
              linarith only [hr, hε.le]))
          hC₂
  have hcard : (S₁.card : ℝ) + S₂.card = S.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) (p := fun o ↦ F o ≤ Real.pi / 2)
  rw [← hcard, add_mul]
  exact add_le_add h₁ h₂

/-- In the smooth upper part of the CGL strip, a bound for the class-I
occurrences alone implies the full indexed density bound. The critical
fourth moment supplies class II on this entire band. -/
theorem cgl_smooth_strip_of_class_one {ε Q₁ C₁ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hQ₁ : 1 ≤ Q₁)
    (hC₁ : 0 ≤ C₁)
    (hclass :
      ∀ {q : ℕ} [NeZero q],
        1 < q →
          ∀ (S : Finset (DirichletCharacter ℂ q × ℂ × ℕ)) {T σ : ℝ},
            1 ≤ T →
              Q₁ ≤ (q : ℝ) * T →
                (∀ p ∈ q.primeFactors, (p : ℝ) ≤ T) →
                  7 / 10 ≤ σ →
                    σ ≤ 4 / 5 →
                      ∀ {X U : ℕ},
                        1 ≤ X →
                          X ≤ U →
                            let Q := (q : ℝ) * T
                            let Y := Q ^ (1 / 2 : ℝ)
                            6 ≤ Y →
                              8 * Y * Real.log Y ≤ U →
                              Q ^ (ε / 16) ≤ X →
                              (X : ℝ) ≤ 2 * Q ^ (ε / 16) →
                              (U : ℝ) ≤ Q ^ (1 / 2 + ε / 64) →
                              (∀ o ∈ S,
                                o.1 ≠ 1 ∧
                                  σ ≤ o.2.1.re ∧
                                  o.2.1.re ≤ 1 ∧
                                  |o.2.1.im| + 1 / 2 ≤ T ∧
                                  o.1.completedLFunction o.2.1 = 0 ∧
                                  o.2.2 < analyticOrderNatAt o.1.completedLFunction o.2.1) →
                              (∀ o ∈ S,
                                (∫ t : ℝ,
                                    ‖cglRegularDetector o.1 X Y o.2.1
                                        (((1 / 2 - o.2.1.re : ℝ) : ℂ) + Complex.I * t)‖) ≤
                                  Real.pi / 2) →
                              (S.card : ℝ) ≤ C₁ * Q ^ ((30 / 13) * (1 - σ) + ε)) :
    ∃ Q₀ C : ℝ,
      1 ≤ Q₀ ∧
        0 ≤ C ∧
        ∀ {q : ℕ} [NeZero q],
          1 < q →
            ∀ (S : Finset (DirichletCharacter ℂ q × ℂ × ℕ)) {T σ : ℝ},
              1 ≤ T →
                Q₀ ≤ (q : ℝ) * T →
                (∀ p ∈ q.primeFactors, (p : ℝ) ≤ T) →
                7 / 10 ≤ σ →
                σ ≤ 4 / 5 →
                (∀ o ∈ S,
                  o.1 ≠ 1 ∧
                    σ ≤ o.2.1.re ∧
                    o.2.1.re ≤ 1 ∧
                    |o.2.1.im| + 1 / 2 ≤ T ∧
                    o.1.completedLFunction o.2.1 = 0 ∧
                    o.2.2 < analyticOrderNatAt o.1.completedLFunction o.2.1) →
                (S.card : ℝ) ≤ C * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε) := by
  obtain ⟨Q₀, C, hQ₀, hC, hcount⟩ :=
    cgl_smooth_band_of_class_one (prim := False) (lo := 7 / 10) (hi := 4 / 5) (w := 30 / 13) hε hε₁
      (by norm_num only) (by norm_num only) (by norm_num only) hQ₁ hC₁
      (by
        intro q inst hq S T σ hT hQ hs hlo hhi _
        exact hclass hq S hT hQ hs hlo hhi)
  refine ⟨Q₀, C, hQ₀, hC, ?_⟩
  intro q inst hq S T σ hT hQ hs hlo hhi
  exact hcount hq S hT hQ hs hlo hhi (fun h ↦ h.elim)

/-- The class-I estimate for primitive characters on the upper band ending at `1 - δ`.
The smaller slope leaves room for summing the conductor rectangles. -/
abbrev CGLUpperClassOne (δ ε Q₁ C₁ : ℝ) : Prop :=
  ∀ {q : ℕ} [NeZero q],
    1 < q →
      ∀ (S : Finset (DirichletCharacter ℂ q × ℂ × ℕ)) {T σ : ℝ},
        1 ≤ T →
          Q₁ ≤ (q : ℝ) * T →
            (∀ p ∈ q.primeFactors, (p : ℝ) ≤ T) →
              4 / 5 ≤ σ →
                σ ≤ 1 - δ →
                  (∀ o ∈ S, o.1.IsPrimitive) →
                    ∀ {X U : ℕ},
                      1 ≤ X →
                        X ≤ U →
                          let Q := (q : ℝ) * T
                          let Y := Q ^ (1 / 2 : ℝ)
                          6 ≤ Y →
                            8 * Y * Real.log Y ≤ U →
                            Q ^ (ε / 16) ≤ X →
                            (X : ℝ) ≤ 2 * Q ^ (ε / 16) →
                            (U : ℝ) ≤ Q ^ (1 / 2 + ε / 64) →
                            (∀ o ∈ S,
                              o.1 ≠ 1 ∧
                                σ ≤ o.2.1.re ∧
                                o.2.1.re ≤ 1 ∧
                                |o.2.1.im| + 1 / 2 ≤ T ∧
                                o.1.completedLFunction o.2.1 = 0 ∧
                                o.2.2 < analyticOrderNatAt o.1.completedLFunction o.2.1) →
                            (∀ o ∈ S,
                              (∫ t : ℝ,
                                  ‖cglRegularDetector o.1 X Y o.2.1
                                      (((1 / 2 - o.2.1.re : ℝ) : ℂ) + Complex.I * t)‖) ≤
                                Real.pi / 2) →
                            (S.card : ℝ) ≤ C₁ * Q ^ ((41 / 20) * (1 - σ) + ε)

/-- On a compact upper band, the fourth moment and the divisor sum raise
the class-I slope 41/20 to at most 83/40, leaving room to enlarge the height. -/
theorem cgl_upper_ledger_of_class_one {δ Q₁ C₁ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 5) (hQ₁ : 1 ≤ Q₁)
    (hC₁ : 0 ≤ C₁) (hclass : CGLUpperClassOne δ (δ / 80) Q₁ C₁) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {R q J : ℕ},
          0 < q →
            1 ≤ J →
            ∀ {σ : ℝ},
              (∀ p ∈ q.primeFactors, p ≤ J) →
                4 / 5 ≤ σ →
                σ ≤ 1 - δ →
                (((occurrenceLedger R σ J).filter (fun o ↦ o.1.val + 1 ∣ q)).card : ℝ) ≤
                  C * ((q : ℝ) * J) ^ ((83 / 40) * (1 - σ)) := by
  have hε : 0 < δ / 80 := div_pos hδ (by norm_num only)
  have hε₁ : δ / 80 ≤ 1 := by linarith only [hδ₁]
  have hband : 1 - δ ≤ 1 := sub_le_self _ hδ.le
  obtain ⟨Q₀, A, hQ₀, hA, hcount⟩ :=
    cgl_smooth_band_of_class_one (prim := True) (lo := 4 / 5) (hi := 1 - δ) (w := 41 / 20) hε hε₁
      (by norm_num only : (17 / 30 : ℝ) ≤ 4 / 5) hband (by norm_num only) hQ₁ hC₁
      (by
        intro q inst hq S T σ hT hQ hs hlo hhi hp
        exact hclass hq S hT hQ hs hlo hhi (hp trivial))
  obtain ⟨K, hK, hrect⟩ :=
    cgl_rectangle_of_indexed (smooth := True) (lo := 4 / 5) hε₁
      (by norm_num only : (41 / 20 : ℝ) ≤ 30 / 13) hQ₀ hA (by norm_num only) hband
      (by
        intro q inst hq S T σ hT hQ hs hlo hhi hp hS
        exact hcount hq S hT hQ (hs trivial) hlo hhi (fun _ ↦ hp) hS)
  have hsplit : δ / 40 / 2 = δ / 80 := by ring
  obtain ⟨C, hC, hledger⟩ :=
    cgl_divisor_ledger_of_rectangles (ε := δ / 40) (div_pos hδ (by norm_num only))
      (by norm_num only : (0 : ℝ) ≤ 41 / 20) hK hband
      (by
        rw [hsplit]; exact hrect)
  refine ⟨C, hC, ?_⟩
  intro R q J hq hJ σ hs hlo hhi
  refine (hledger (R := R) hq hJ (fun _ ↦ hs) hlo hhi).trans ?_
  have hQ : 1 ≤ (q : ℝ) * J :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hq) (Nat.one_le_cast.mpr hJ)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ (by linarith only [hhi])) hC

/-- Increase the height to the largest prime factor when necessary. On the
compact upper band a modulus whose prime factors are at most its 1/100 power
still fits the AGP density slope after this enlargement. -/
theorem cgl_upper_ledger_of_small_primes {δ Q₁ C₁ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 5) (hQ₁ : 1 ≤ Q₁)
    (hC₁ : 0 ≤ C₁) (hclass : CGLUpperClassOne δ (δ / 80) Q₁ C₁) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {R q J : ℕ},
          0 < q →
            1 ≤ J →
            ∀ {σ : ℝ},
              (∀ p ∈ q.primeFactors, (p : ℝ) ≤ (q : ℝ) ^ (1 / 100 : ℝ)) →
                4 / 5 ≤ σ →
                σ ≤ 1 - δ →
                (((occurrenceLedger R σ J).filter (fun o ↦ o.1.val + 1 ∣ q)).card : ℝ) ≤
                  C * ((q : ℝ) * J) ^ ((21 / 10) * (1 - σ)) := by
  obtain ⟨C, hC, hcount⟩ := cgl_upper_ledger_of_class_one hδ hδ₁ hQ₁ hC₁ hclass
  refine ⟨C, hC, ?_⟩
  intro R q J hq hJ σ hp hlo hhi
  let J' := max J (q.primeFactors.sup id)
  have hJJ' : J ≤ J' := le_max_left _ _
  have hJ' : 1 ≤ J' := hJ.trans hJJ'
  have hs (p) (hp : p ∈ q.primeFactors) : p ≤ J' :=
    (Finset.le_sup (f := id) hp).trans (le_max_right _ _)
  have hσ : σ ≤ 1 := hhi.trans (sub_le_self _ hδ.le)
  have hsub : occurrenceLedger R σ J ⊆ occurrenceLedger R σ J' := by
    intro o ho
    exact
      ledger_filter_subset (occurrenceLedger R σ J) Finset.Subset.rfl
        (Finset.mem_filter.mpr
          ⟨ho, occurrence_re_ge hσ ho, (occurrence_height_le ho).trans (Nat.cast_le.mpr hJJ')⟩)
  refine
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hsub))).trans
      ((hcount hq hJ' hs hlo hhi).trans (mul_le_mul_of_nonneg_left ?_ hC))
  let Q := (q : ℝ) * J
  have hq₁ : 1 ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hJ₁ : 1 ≤ (J : ℝ) := Nat.one_le_cast.mpr hJ
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hq₁ hJ₁
  have hpow : 1 ≤ (q : ℝ) ^ (1 / 100 : ℝ) := Real.one_le_rpow hq₁ (by norm_num only)
  have hJ'q : (J' : ℝ) ≤ (J : ℝ) * (q : ℝ) ^ (1 / 100 : ℝ) := by
    rw [Nat.cast_max]
    refine max_le (le_mul_of_one_le_right (Nat.cast_nonneg _) hpow) ?_
    apply
      (show (↑(q.primeFactors.sup id) : ℝ) ≤ (q : ℝ) ^ (1 / 100 : ℝ) from ?_).trans
        (le_mul_of_one_le_left (zero_le_one.trans hpow) hJ₁)
    by_cases he : q.primeFactors.Nonempty
    · obtain ⟨p, hp', hEq⟩ := Finset.exists_mem_eq_sup _ he id
      rw [hEq]
      exact hp p hp'
    · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sup_empty, Nat.bot_eq_zero, Nat.cast_zero]
      exact zero_le_one.trans hpow
  have hqQ : (q : ℝ) ≤ Q := le_mul_of_one_le_right (Nat.cast_nonneg _) hJ₁
  have hprod : (q : ℝ) * J' ≤ Q ^ (1 + 1 / 100 : ℝ) := by
    rw [Real.rpow_add (zero_lt_one.trans_le hQ), Real.rpow_one]
    exact
      (mul_le_mul_of_nonneg_left hJ'q (Nat.cast_nonneg _)).trans
        (by
          rw [← mul_assoc]
          exact
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hqQ (by norm_num only))
              (zero_le_one.trans hQ))
  have he : 0 ≤ (83 / 40 : ℝ) * (1 - σ) := mul_nonneg (by norm_num only) (sub_nonneg.mpr hσ)
  refine (Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hprod he).trans ?_
  rw [← Real.rpow_mul (zero_le_one.trans hQ)]
  exact Real.rpow_le_rpow_of_exponent_le hQ (by linarith only [hσ])

/-- Primorial divisors above the exponential conductor cutoff satisfy the
small-prime hypothesis eventually, so the compact upper count holds at
every natural height, including heights below the primorial cutoff. -/
theorem cgl_upper_ledger_of_primorial {δ Q₁ C₁ c ρ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 5)
    (hQ₁ : 1 ≤ Q₁) (hC₁ : 0 ≤ C₁) (hc : 0 < c) (hρ : 0 < ρ)
    (hclass : CGLUpperClassOne δ (δ / 80) Q₁ C₁) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ᶠ z : ℕ in Filter.atTop,
          ∀ {R q J : ℕ},
            Real.exp (ρ * (z : ℝ)) ^ c < q →
              q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
              1 ≤ J →
              ∀ {σ : ℝ},
                4 / 5 ≤ σ →
                  σ ≤ 1 - δ →
                  (((occurrenceLedger R σ J).filter (fun o ↦ o.1.val + 1 ∣ q)).card : ℝ) ≤
                    C * ((q : ℝ) * J) ^ ((21 / 10) * (1 - σ)) := by
  obtain ⟨C, hC, hcount⟩ := cgl_upper_ledger_of_small_primes hδ hδ₁ hQ₁ hC₁ hclass
  have hlog :=
    (isLittleO_log_rpow_atTop (by norm_num only : (0 : ℝ) < 1 / 100)).bound (mul_pos hc hρ)
  obtain ⟨Z, hZ⟩ := Filter.eventually_atTop.mp hlog
  have ht :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (mul_pos hc hρ))
  refine ⟨C, hC, ?_⟩
  filter_upwards [ht.eventually_ge_atTop Z] with z hz
  intro R q J hq hd hJ σ hlo hhi
  have hx : 0 < Real.exp (ρ * (z : ℝ)) ^ c := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hq₀ : 0 < q := Nat.cast_pos.mp (hx.trans hq)
  have hq₁ : 1 ≤ (q : ℝ) := Nat.one_le_cast.mpr hq₀
  have hqZ : Z ≤ (q : ℝ) := by
    refine hz.trans ?_
    change Real.exp (c * ρ * (z : ℝ)) ≤ q
    rw [show c * ρ * (z : ℝ) = (ρ * z) * c by ring]
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp] at hq
    exact hq.le
  have hlogq : Real.log q ≤ (c * ρ) * (q : ℝ) ^ (1 / 100 : ℝ) := by
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hq₁),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) _)] using hZ q hqZ
  have hzq : c * ρ * z < Real.log q := by
    have h := Real.log_lt_log hx hq
    rw [Real.log_rpow (Real.exp_pos _), Real.log_exp] at h
    simpa only [mul_assoc] using h
  refine hcount hq₀ hJ (fun p hp ↦ ?_) hlo hhi
  have hpd := (Nat.dvd_of_mem_primeFactors hp).trans hd
  obtain ⟨r, hr, hpr⟩ := ((Nat.prime_of_mem_primeFactors hp).prime.dvd_finsetProd_iff id).mp hpd
  have hrz : r ≤ z := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
  have hz' : (z : ℝ) ≤ (q : ℝ) ^ (1 / 100 : ℝ) :=
    le_of_mul_le_mul_left (hzq.le.trans hlogq) (mul_pos hc hρ)
  exact (Nat.cast_le.mpr ((Nat.le_of_dvd (Finset.mem_filter.mp hr).2.pos hpr).trans hrz)).trans hz'

/-- The AGP upper density residual restricted to real parts above `1 - δ`.
The logarithmic band and previously covered occurrence regions are still removed. -/
abbrev CGLUpperDensityNearOne (δ M C : ℝ) (H q : ℕ) : Prop :=
  ∀ J : ℕ,
    2 ≤ J →
      J ≤ H →
      ∀ σ : ℝ,
        1 - δ < σ →
          σ < 1 →
          M < (1 - σ) * Real.log (((q + 1 : ℕ) : ℝ) * J) →
          ((((occurrenceLedger q σ J).filter (fun o ↦ o.1.val + 1 ∣ q)).filter
                  (fun o ↦
                    ¬AGP.smallDensityRegion J σ ((21 / 10) * (1 - σ) - 1 / 100000000)
                          ((21 / 10) * (1 - σ)) o ∧
                      AGP.HeightResidualGeometry J σ ((21 / 10) * (1 - σ)) o)).card :
              ℝ) ≤
            C * ((q : ℝ) * J) ^ ((21 / 10) * (1 - σ))

/-- For the primorial divisors in AGP, a compact-band class-I count and the
near-one residual count supply the entire remaining upper density input. -/
theorem cgl_agp_upper_of_class_one {δ Q₁ C₁ c ρ M B : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 5)
    (hQ₁ : 1 ≤ Q₁) (hC₁ : 0 ≤ C₁) (hc : 0 < c) (hρ : 0 < ρ)
    (hclass : CGLUpperClassOne δ (δ / 80) Q₁ C₁) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ᶠ z : ℕ in Filter.atTop,
          ∀ {H q : ℕ},
            Real.exp (ρ * (z : ℝ)) ^ c < q →
              q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
              CGLUpperDensityNearOne δ M B H q → AGP.SmoothUpperDensityBeyond M C H q := by
  obtain ⟨A, hA, hcount⟩ := cgl_upper_ledger_of_primorial hδ hδ₁ hQ₁ hC₁ hc hρ hclass
  refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
  filter_upwards [hcount] with z hz
  intro H q hq hd hnear J hJ hJH σ hlo hhi hwidth
  by_cases hσ : σ ≤ 1 - δ
  · refine (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans ?_
    exact
      (hz (R := q) hq hd ((by decide : 1 ≤ 2).trans hJ) hlo.le hσ).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (cgl_product_rpow_nonneg _ _ _))
  · exact
      (hnear J hJ hJH σ (lt_of_not_ge hσ) hhi hwidth).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (cgl_product_rpow_nonneg _ _ _))

/-- A smooth-modulus separated-prefix count on a real-part band and a range
of lengths, with slope `w` and additive loss determined by `ε`.
When `prim` holds, every character with a sampled height must be primitive. -/
abbrev CGLPrefixWindow (lo hi w ε : ℝ) (lower upper : ℝ → ℝ)
    (admit : ℝ → ℝ → ℝ → Prop := fun _ _ _ ↦ True) (support : ℕ → Finset ℕ := Finset.Ioc 0)
    (prim : Prop := False) : Prop :=
  ∀ A : ℝ,
    0 ≤ A →
      ∃ C : ℝ,
        0 ≤ C ∧
          ∀ {q N : ℕ} [NeZero q] (I : Finset ℕ),
            I ⊆ support N →
              ∀ {T σ : ℝ},
                1 ≤ T →
                  1 < (q : ℝ) * T →
                  (∀ p ∈ q.primeFactors, (p : ℝ) ≤ T) →
                  lo ≤ σ →
                  σ ≤ hi →
                  ((q : ℝ) * T) ^ lower σ ≤ N →
                  (N : ℝ) ≤ ((q : ℝ) * T) ^ upper σ →
                  admit ((q : ℝ) * T) N σ →
                  ∀ (H : DirichletCharacter ℂ q → Finset ℝ),
                    (prim → ∀ χ, ∀ t ∈ H χ, χ.IsPrimitive) →
                      (∀ χ, ∀ t ∈ H χ, |t| + 1 / 2 ≤ T) →
                      (∀ χ, ∀ t ∈ H χ, ∀ u ∈ H χ, t ≠ u → 1 ≤ |t - u|) →
                      ∀ (a : ℕ → ℂ),
                        (∀ n ∈ I, ‖a n‖ ≤ A) →
                          ∀ (f : DirichletCharacter ℂ q → ℝ → ℕ),
                            (∀ χ,
                                ∀ t ∈ H χ,
                                  (N : ℝ) ^ (σ - ε / 16) ≤
                                    ‖hybridDirichletPoly (I.filter (fun n ↦ n < f χ t))
                                        (fun n ↦ a n * χ (n : ZMod q)) t‖) →
                              (∑ χ, (H χ).card : ℕ) ≤ C * ((q : ℝ) * T) ^ (w * (1 - σ) + ε / 2)

/-- The prefix count required by the smooth lower-strip detector. -/
abbrev CGLSmoothPrefixBound (η ε : ℝ) : Prop :=
  CGLPrefixWindow (7 / 10) (4 / 5) (30 / 13) ε (fun _ ↦ η) (fun _ ↦ 1 / 2 + ε / 32)

/-- The fixed-support large-value estimate used to supply a prefix count.
The small extra power in the threshold and a constant absorb the dyadic loss.
When `prim` holds, every character with a sampled height must be primitive. -/
abbrev CGLFixedWindow (lo hi w ε : ℝ) (lower upper : ℝ → ℝ) (admit : ℝ → ℝ → ℝ → Prop)
    (support : ℕ → Finset ℕ := Finset.Ioc 0) (prim : Prop := False) : Prop :=
  ∀ A B : ℝ,
    0 ≤ A →
      1 ≤ B →
      ∃ C : ℝ,
        0 ≤ C ∧
          ∀ {q N : ℕ} [NeZero q] (I : Finset ℕ),
            I ⊆ support N →
              ∀ {T σ : ℝ},
                1 ≤ T →
                  1 < (q : ℝ) * T →
                  (∀ p ∈ q.primeFactors, (p : ℝ) ≤ T) →
                  lo ≤ σ →
                  σ ≤ hi →
                  ((q : ℝ) * T) ^ lower σ ≤ N →
                  (N : ℝ) ≤ ((q : ℝ) * T) ^ upper σ →
                  admit ((q : ℝ) * T) N σ →
                  ∀ (H : DirichletCharacter ℂ q → Finset ℝ),
                    (prim → ∀ χ, ∀ t ∈ H χ, χ.IsPrimitive) →
                      (∀ χ, ∀ t ∈ H χ, |t| + 1 / 2 ≤ T) →
                      (∀ χ, ∀ t ∈ H χ, ∀ u ∈ H χ, t ≠ u → 1 ≤ |t - u|) →
                      ∀ a : ℕ → ℂ,
                        (∀ n ∈ I, ‖a n‖ ≤ A) →
                          (∀ χ,
                            ∀ t ∈ H χ,
                              (N : ℝ) ^ (σ - ε / 16 - ε / 32) / B ≤
                                ‖hybridDirichletPoly I (fun n ↦ a n * χ (n : ZMod q)) t‖) →
                          (∑ χ, (H χ).card : ℕ) ≤ C * ((q : ℝ) * T) ^ (w * (1 - σ) + ε / 4)

/-- A coefficient-capped fixed-support count implies the prefix count on
the same length domain. Signed dyadic blocks retain the coefficient cap,
and the depth losses are absorbed by the prescribed power margins. -/
theorem cgl_prefix_of_fixed_window {lo hi w ε : ℝ} {prim : Prop} {lower upper : ℝ → ℝ}
    {admit : ℝ → ℝ → ℝ → Prop} {support : ℕ → Finset ℕ} (hε : 0 < ε)
    (hsupport : ∀ N, support N ⊆ Finset.Ioc 0 N) (hlower : ∀ σ ∈ Set.Icc lo hi, 0 ≤ lower σ)
    (hupper : ∀ σ ∈ Set.Icc lo hi, upper σ ≤ 1)
    (hfixed : CGLFixedWindow lo hi w ε lower upper admit support prim) :
    CGLPrefixWindow lo hi w ε lower upper admit support prim := by
  classical
  let ξ := ε / 32
  let G := (2 + 1 / Real.log (2 : ℝ)) * (1 + 1 / ξ)
  have hξ : 0 < ξ := div_pos hε (by norm_num only)
  have hlog := one_div_pos.mpr (Real.log_pos (by norm_num only : (1 : ℝ) < 2))
  have hG : 1 ≤ G :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hlog])
      (le_add_of_nonneg_right (one_div_nonneg.mpr hξ.le))
  intro A hA
  obtain ⟨C, hC, hcount⟩ := hfixed A G hA hG
  have hGC := mul_nonneg (mul_nonneg zero_le_two (zero_le_one.trans hG)) hC
  refine ⟨2 * G * C, hGC, ?_⟩
  intro q N inst I hI T σ hT hQ hs hlo hhi hl hu hadmit H hprim hH hsep a ha f hlarge
  let Q := (q : ℝ) * T
  let d := Nat.log 2 N + 1
  let S := Finset.univ.sigma H
  let k (i : Σ χ : DirichletCharacter ℂ q, ℝ) := min (f i.1 i.2) (2 ^ d)
  let V := (N : ℝ) ^ (σ - ε / 16)
  let M := C * Q ^ (w * (1 - σ) + ε / 4)
  have hM : 0 ≤ M := mul_nonneg hC (Real.rpow_nonneg (zero_lt_one.trans hQ).le _)
  have hN₁ : 1 ≤ (N : ℝ) := (Real.one_le_rpow hQ.le (hlower σ ⟨hlo, hhi⟩)).trans hl
  have hN : 0 < N := Nat.cast_pos.mp (zero_lt_one.trans_le hN₁)
  have hNQ : (N : ℝ) ≤ Q :=
    hu.trans
      (by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hQ.le (hupper σ ⟨hlo, hhi⟩))
  have hpad : I ⊆ Finset.range (2 ^ d) := fun n hn ↦
    Finset.mem_range.mpr
      ((Finset.mem_Ioc.mp (hsupport N (hI hn))).2.trans_lt (Nat.lt_pow_succ_log_self (by decide) N))
  have hdepth : (d : ℝ) + 1 ≤ G * (N : ℝ) ^ ξ := by
    dsimp only [d, G]
    rw [Nat.cast_add, Nat.cast_one, add_assoc, show (1 + 1 : ℝ) = 2 by norm_num only]
    exact
      (ingham_log_depth_le hN (le_refl (N : ℝ))).trans
        ((mul_le_mul_of_nonneg_left (log_sampling_loss_le hN₁ le_rfl hξ)
              (add_nonneg zero_le_two hlog.le)).trans_eq
          (mul_assoc _ _ _).symm)
  have hthreshold : (N : ℝ) ^ (σ - ε / 16 - ε / 32) / G ≤ V / ((d : ℝ) + 1) := by
    change (N : ℝ) ^ (σ - ε / 16 - ξ) / G ≤ _
    rw [Real.rpow_sub (zero_lt_one.trans_le hN₁), div_div, mul_comm ((N : ℝ) ^ ξ) G]
    exact
      div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_add_one_pos d)
        hdepth
  have hdepth' : (d : ℝ) + 1 ≤ G * Q ^ ξ :=
    hdepth.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hNQ hξ.le)
        (zero_le_one.trans hG))
  have hsign :=
    cgl_hybrid_prefix_count_of_signs S (fun i ↦ i.1) (fun i ↦ i.2) I a k d hpad
      (fun i _ ↦ min_le_right _ _) ha (V := V) (B := ⌊M⌋₊) ?_ ?_
  · change ((↑(∑ χ, (H χ).card) : ℝ)) ≤ _
    rw [← Finset.card_sigma]
    refine (Nat.cast_le.mpr hsign).trans ?_
    push_cast
    refine
      (mul_le_mul (mul_le_mul_of_nonneg_left hdepth' zero_le_two) (Nat.floor_le hM)
            (Nat.cast_nonneg _)
            (mul_nonneg zero_le_two
              (mul_nonneg (zero_le_one.trans hG)
                (Real.rpow_nonneg (zero_lt_one.trans hQ).le _)))).trans
        ?_
    dsimp only [M]
    rw [show
        2 * (G * Q ^ ξ) * (C * Q ^ (w * (1 - σ) + ε / 4)) =
          (2 * G * C) * (Q ^ ξ * Q ^ (w * (1 - σ) + ε / 4))
        by ring,
      ← Real.rpow_add (zero_lt_one.trans hQ)]
    exact
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hQ.le
          (by
            dsimp only [ξ]; linarith only [hε]))
        (hGC)
  · intro i hi
    have he : I.filter (fun n ↦ n < k i) = I.filter (fun n ↦ n < f i.1 i.2) := by
      ext n
      simp only [Finset.mem_filter, k, lt_min_iff]
      exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, Finset.mem_range.mp (hpad h.1)⟩⟩
    rw [he]
    exact hlarge i.1 i.2 (Finset.mem_sigma.mp hi).2
  · intro c hc
    let H' (χ : DirichletCharacter ℂ q) :=
      (H χ).filter
        (fun t ↦ V / ((d : ℝ) + 1) ≤ ‖hybridDirichletPoly I (fun n ↦ c n * χ (n : ZMod q)) t‖)
    have he :
      S.filter
          (fun i ↦
            V / ((d : ℝ) + 1) ≤ ‖hybridDirichletPoly I (fun n ↦ c n * i.1 (n : ZMod q)) i.2‖) =
        Finset.univ.sigma H' := by
      ext i
      simp only [S, H', Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and]
    rw [he, Finset.card_sigma]
    apply Nat.le_floor
    exact
      hcount I hI hT hQ hs hlo hhi hl hu hadmit H'
        (fun hp χ t ht ↦ hprim hp χ t (Finset.mem_filter.mp ht).1)
        (fun χ t ht ↦ hH χ t (Finset.mem_filter.mp ht).1)
        (fun χ t ht u hu hne ↦
          hsep χ t (Finset.mem_filter.mp ht).1 u (Finset.mem_filter.mp hu).1 hne)
        c hc (fun χ t ht ↦ hthreshold.trans (Finset.mem_filter.mp ht).2)

/-- A prefix count on a larger support also holds for the smaller support. -/
private theorem cgl_prefix_restrict_support {lo hi w ε : ℝ} {prim : Prop} {lower upper : ℝ → ℝ}
    {admit : ℝ → ℝ → ℝ → Prop} {support support' : ℕ → Finset ℕ}
    (hsub : ∀ N, support' N ⊆ support N)
    (hcount : CGLPrefixWindow lo hi w ε lower upper admit support prim) :
    CGLPrefixWindow lo hi w ε lower upper admit support' prim := by
  intro A hA
  obtain ⟨C, hC, hCcount⟩ := hcount A hA
  refine ⟨C, hC, ?_⟩
  intro q N inst I hI
  exact hCcount I (hI.trans (hsub N))

/-- The energy-normalized large-value estimate required at amplified
lengths. The coefficient cap is one, and the count is proportional to
the actual coefficient energy divided by the length. -/
abbrev CGLPowerEnergyWindow (lo hi w ε : ℝ) (lower upper : ℝ → ℝ) : Prop :=
  ∀ B : ℝ,
    1 ≤ B →
      ∃ C : ℝ,
        0 ≤ C ∧
          ∀ {q M : ℕ} [NeZero q] {T σ : ℝ},
            1 ≤ T →
              1 < (q : ℝ) * T →
              (∀ p ∈ q.primeFactors, (p : ℝ) ≤ T) →
              lo ≤ σ →
              σ ≤ hi →
              ((q : ℝ) * T) ^ lower σ ≤ M →
              (M : ℝ) ≤ ((q : ℝ) * T) ^ upper σ →
              ∀ (H : DirichletCharacter ℂ q → Finset ℝ),
                (∀ χ, ∀ t ∈ H χ, |t| + 1 / 2 ≤ T) →
                  (∀ χ, ∀ t ∈ H χ, ∀ u ∈ H χ, t ≠ u → 1 ≤ |t - u|) →
                  ∀ (a : ℕ → ℂ),
                    (∀ n ∈ Finset.Ioc 0 M, ‖a n‖ ≤ 1) →
                      (∀ χ,
                        ∀ t ∈ H χ,
                          (M : ℝ) ^ (σ - ε / 16 - ε / 32) / B ≤
                            ‖hybridDirichletPoly (Finset.Ioc 0 M) (fun n ↦ a n * χ (n : ZMod q))
                                t‖) →
                      (∑ χ, (H χ).card : ℕ) ≤
                        C * ((q : ℝ) * T) ^ (w * (1 - σ) + ε / 4) / M *
                          ∑ n ∈ Finset.Ioc 0 M, ‖a n‖ ^ 2

/-- The powered estimate on the lower band with the existing minimum length. -/
abbrev CGLSmoothPowerEnergyBoundUpTo (ε : ℝ) (upper : ℝ → ℝ) : Prop :=
  CGLPowerEnergyWindow (7 / 10) (4 / 5) (30 / 13) ε (fun σ ↦ 5 / (3 + 5 * σ)) upper

/-- The powered energy estimate throughout the full amplification window. -/
abbrev CGLSmoothPowerEnergyBound (ε : ℝ) : Prop :=
  CGLSmoothPowerEnergyBoundUpTo ε (fun σ ↦ 3 * (5 / (3 + 5 * σ)) / 2)

/-- The portion of the powered estimate below the point where the
ordinary hybrid mean square is sufficient. -/
abbrev CGLSmoothShortEnergyBound (ε : ℝ) : Prop :=
  CGLSmoothPowerEnergyBoundUpTo ε (fun σ ↦ min 1 (75 * (1 - σ) / ((3 + 5 * σ) * (18 - 20 * σ))))

/-- The fixed-level hybrid second moment gives a weak count linear in
the coefficient energy at any positive threshold. -/
private theorem cgl_separated_weak_energy {q M : ℕ} [NeZero q] (hM : 0 < M) {T : ℝ} (hT : 1 ≤ T)
    (H : DirichletCharacter ℂ q → Finset ℝ) (hH : ∀ χ, ∀ t ∈ H χ, |t| + 1 / 2 ≤ T)
    (hsep : ∀ χ, ∀ t ∈ H χ, ∀ u ∈ H χ, t ≠ u → 1 ≤ |t - u|) (a : ℕ → ℂ) {V : ℝ} (hV : 0 < V)
    (hval :
      ∀ χ, ∀ t ∈ H χ, V ≤ ‖hybridDirichletPoly (Finset.Ioc 0 M) (fun n ↦ a n * χ (n : ZMod q)) t‖) :
    (∑ χ, (H χ).card : ℕ) ≤
      (192 * Real.pi * (1 + 2 * (1 / 2 : ℝ) ^ 2 * Real.log M ^ 2)) * ((M : ℝ) + q * T) / V ^ 2 *
        ∑ n ∈ Finset.Ioc 0 M, ‖a n‖ ^ 2 := by
  let S := Finset.Ioc 0 M
  let E := ∑ n ∈ S, ‖a n‖ ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hMr : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have he : E / M * M = E := div_mul_cancel₀ _ hMr.ne'
  have hm :=
    separated_moment_of_coeff_energy S (Finset.Subset.rfl) hT (by norm_num only : (0 : ℝ) < 1 / 2) H
      hH
      (fun χ s hs t ht hst ↦ by
        norm_num only
        exact hsep χ s hs t ht hst)
      a (div_nonneg hE hMr.le) he.ge
  have hl :
    ((∑ χ, (H χ).card : ℕ) : ℝ) * V ^ 2 ≤
      ∑ χ, ∑ t ∈ H χ, ‖hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ 2 := by
    simp only [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun χ _ ↦ ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun t ht ↦ pow_le_pow_left₀ hV.le (hval χ t ht) 2
  rw [div_mul_eq_mul_div]
  refine (le_div_iff₀ (pow_pos hV 2)).mpr (hl.trans (hm.trans_eq ?_))
  have hh :
    (E / M + 2 * (1 / 2 : ℝ) ^ 2 * (Real.log M ^ 2 * (E / M))) =
      (1 + 2 * (1 / 2 : ℝ) ^ 2 * Real.log M ^ 2) * (E / M) := by
    ring
  rw [hh]
  change _ = _ * E
  rw [show
      96 * Real.pi * ((1 + 2 * (1 / 2 : ℝ) ^ 2 * Real.log M ^ 2) * (E / M)) / (1 / 2) *
          (((M : ℝ) + q * T) * M) =
        192 * Real.pi * (1 + 2 * (1 / 2 : ℝ) ^ 2 * Real.log M ^ 2) * ((M : ℝ) + q * T) * (E / M * M)
      by ring,
    he]

/-- A separated character family has at most a constant times its
conductor-height product many samples. Use the length-one polynomial. -/
private theorem cgl_sample_card_le {q : ℕ} [NeZero q] {T : ℝ} (hT : 1 ≤ T) (hQ : 1 ≤ (q : ℝ) * T)
    (H : DirichletCharacter ℂ q → Finset ℝ) (hH : ∀ χ, ∀ t ∈ H χ, |t| + 1 / 2 ≤ T)
    (hsep : ∀ χ, ∀ t ∈ H χ, ∀ u ∈ H χ, t ≠ u → 1 ≤ |t - u|) :
    (∑ χ, (H χ).card : ℕ) ≤ 384 * Real.pi * ((q : ℝ) * T) := by
  have he : Finset.Ioc (0 : ℕ) 1 = {1} := by decide
  have h :=
    cgl_separated_weak_energy (M := 1) (by decide) hT H hH hsep (fun _ ↦ 1) (V := 1) zero_lt_one
      (fun χ t _ ↦ by
        simp only [he, hybridDirichletPoly, Finset.sum_singleton, Nat.cast_one, map_one,
          Real.log_one, mul_zero, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
          norm_one, one_mul, le_refl])
  simp only [he, Nat.cast_one, Real.log_one, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
    mul_one, one_pow, div_one, Finset.sum_singleton, norm_one] at h
  linarith only [h, mul_le_mul_of_nonneg_left hQ Real.pi_pos.le]

/-- Removing the single lower endpoint of the dyadic detector support
reduces its fixed-support count to the standard half-open interval.
Small lengths have bounded conductor-height product and are absorbed
into the common constant. -/
theorem cgl_detector_fixed_of_half_open {lo hi w ε η : ℝ} {prim : Prop} {upper : ℝ → ℝ}
    {admit : ℝ → ℝ → ℝ → Prop} (hlo₀ : 7 / 10 ≤ lo) (hhi₁ : hi ≤ 1) (hw : 0 ≤ w) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (hη : 0 < η)
    (hfixed :
      CGLFixedWindow lo hi w ε (fun _ ↦ η) upper admit (fun N ↦ Finset.Ioc (N / 2) N) prim) :
    CGLFixedWindow lo hi w ε (fun _ ↦ η) upper admit cglDetectorSupport prim := by
  classical
  intro A B hA hB
  obtain ⟨C, hC, hcount⟩ := hfixed A (2 * B) hA (by linarith only [hB])
  let K := max 1 ((2 * A * B) ^ 2)
  let D := 384 * Real.pi * K ^ (1 / η)
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨max C D, hC.trans (le_max_left _ _), ?_⟩
  intro q N inst I hI T σ hT hQ hs hlo hhi hl hu hadmit H hprim hH hsep a ha hval
  let Q := (q : ℝ) * T
  let θ := σ - ε / 16 - ε / 32
  have hN : 1 ≤ (N : ℝ) := (Real.one_le_rpow hQ.le hη.le).trans hl
  have hθ : 1 / 2 ≤ θ := by
    dsimp only [θ]; linarith only [hlo, hlo₀, hε₁]
  by_cases hNK : K ≤ (N : ℝ)
  · let J := I.erase (N / 2)
    have hJ : J ⊆ Finset.Ioc (N / 2) N := by
      intro n hn
      obtain ⟨hne, hnI⟩ := Finset.mem_erase.mp hn
      obtain ⟨hpos, hlo⟩ := Finset.mem_filter.mp (hI hnI)
      exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_ne hlo (Ne.symm hne), (Finset.mem_Ioc.mp hpos).2⟩
    let V := (N : ℝ) ^ θ / B
    have hB₀ : 0 < B := zero_lt_one.trans_le hB
    have hV : 2 * A ≤ V := by
      apply (le_div_iff₀ hB₀).mpr
      have hAB : 0 ≤ (2 : ℝ) * A * B := mul_nonneg (mul_nonneg zero_le_two hA) hB₀.le
      calc
        _ = (((2 : ℝ) * A * B) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hAB]
          norm_num only [Nat.cast_ofNat, Real.rpow_one]
        _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (sq_nonneg _) ((le_max_right _ _).trans hNK) (by norm_num only)
        _ ≤ (N : ℝ) ^ θ := Real.rpow_le_rpow_of_exponent_le hN hθ
    have hval' (χ) (t) (ht : t ∈ H χ) :
      (N : ℝ) ^ θ / (2 * B) ≤ ‖hybridDirichletPoly J (fun n ↦ a n * χ (n : ZMod q)) t‖ := by
      have hf : V ≤ ‖hybridDirichletPoly J (fun n ↦ a n * χ (n : ZMod q)) t‖ + A := by
        by_cases hm : N / 2 ∈ I
        · let g (n : ℕ) := a n * χ (n : ZMod q) * Complex.exp ((-(t * Real.log n) : ℝ) * Complex.I)
          have hg : ‖g (N / 2)‖ ≤ A := by
            dsimp only [g]
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul]
            exact
              (mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)).trans
                (ha _ hm)
          exact
            (hval χ t ht).trans
              ((congrArg norm (Finset.sum_erase_add I g hm).symm).le.trans
                ((norm_add_le _ _).trans (add_le_add le_rfl hg)))
        · dsimp only [J]
          rw [Finset.erase_eq_of_notMem hm]
          exact (hval χ t ht).trans (le_add_of_nonneg_right hA)
      rw [show (N : ℝ) ^ θ / (2 * B) = V / 2 by
          dsimp only [V]; rw [div_div, mul_comm]]
      linarith only [hf, hV]
    exact
      (hcount J hJ hT hQ hs hlo hhi hl hu hadmit H hprim hH hsep a
            (fun n hn ↦ ha n (Finset.mem_of_mem_erase hn)) hval').trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (zero_lt_one.trans hQ).le _))
  · have hQK : Q ≤ K ^ (1 / η) := by
      have ht :=
        Real.rpow_le_rpow (Real.rpow_nonneg (zero_lt_one.trans hQ).le _)
          (hl.trans (le_of_not_ge hNK)) (one_div_nonneg.mpr hη.le)
      rwa [← Real.rpow_mul (zero_lt_one.trans hQ).le, mul_one_div_cancel hη.ne', Real.rpow_one] at
        ht
    have hpow : 1 ≤ Q ^ (w * (1 - σ) + ε / 4) :=
      Real.one_le_rpow hQ.le
        (add_nonneg (mul_nonneg hw (sub_nonneg.mpr (hhi.trans hhi₁)))
          (div_nonneg hε.le (by norm_num only)))
    have hπ : 0 ≤ 384 * Real.pi := mul_nonneg (by norm_num only) Real.pi_pos.le
    have hD : 0 ≤ D := mul_nonneg hπ (Real.rpow_nonneg (zero_le_one.trans hK) _)
    refine (cgl_sample_card_le hT hQ.le H hH hsep).trans ?_
    calc
      _ ≤ D := mul_le_mul_of_nonneg_left hQK hπ
      _ ≤ max C D := le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_right (hD.trans (le_max_right _ _)) hpow

/-- The separated hybrid mean square bounds the count once the two length
terms fit the target power. The threshold and sampling losses use less
than `ε / 4` when the length is at most `Q^(7/6)`. -/
private theorem cgl_energy_of_length_terms {ε B w γ : ℝ} (hε : 0 < ε) (hB : 1 ≤ B)
    (hγ : γ ≤ ε / 64) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {q M : ℕ} [NeZero q] {T σ : ℝ},
          1 ≤ T →
            1 < (q : ℝ) * T →
            1 ≤ M →
            (M : ℝ) ≤ ((q : ℝ) * T) ^ (7 / 6 : ℝ) →
            (M : ℝ) ^ (2 - 2 * σ) + ((q : ℝ) * T) * (M : ℝ) ^ (1 - 2 * σ) ≤
              2 * ((q : ℝ) * T) ^ (w * (1 - σ) + γ) →
            ∀ (H : DirichletCharacter ℂ q → Finset ℝ),
              (∀ χ, ∀ t ∈ H χ, |t| + 1 / 2 ≤ T) →
                (∀ χ, ∀ t ∈ H χ, ∀ u ∈ H χ, t ≠ u → 1 ≤ |t - u|) →
                ∀ a : ℕ → ℂ,
                  (∀ χ,
                      ∀ t ∈ H χ,
                        (M : ℝ) ^ (σ - ε / 16 - ε / 32) / B ≤
                          ‖hybridDirichletPoly (Finset.Ioc 0 M) (fun n ↦ a n * χ (n : ZMod q)) t‖) →
                    (∑ χ, (H χ).card : ℕ) ≤
                      C * ((q : ℝ) * T) ^ (w * (1 - σ) + ε / 4) / M *
                        ∑ n ∈ Finset.Ioc 0 M, ‖a n‖ ^ 2 := by
  let δ := ε / 192
  have hδ : 0 < δ := by
    dsimp only [δ]; linarith only [hε]
  let D := 1 + 1 / δ
  let C := 384 * Real.pi * B ^ 2 * D ^ 2
  have hC : 0 ≤ C :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num only) Real.pi_pos.le) (sq_nonneg B))
      (sq_nonneg D)
  refine ⟨C, hC, ?_⟩
  intro q M inst T σ hT hQ hMₙ₁ hMu hsum H hH hsep a hval
  let Q := (q : ℝ) * T
  let V := (M : ℝ) ^ (σ - ε / 16 - ε / 32) / B
  let E := ∑ n ∈ Finset.Ioc 0 M, ‖a n‖ ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQ₀ := zero_lt_one.trans hQ
  have hM₁ : 1 ≤ (M : ℝ) := Nat.one_le_cast.mpr hMₙ₁
  have hM := zero_lt_one.trans_le hM₁
  have hMₙ : 0 < M := Nat.cast_pos.mp hM
  have hv : 0 < V := div_pos (Real.rpow_pos_of_pos hM _) (zero_lt_one.trans_le hB)
  have hMl : (M : ℝ) ≤ Q ^ (3 / 2 : ℝ) :=
    hMu.trans (Real.rpow_le_rpow_of_exponent_le hQ.le (by norm_num only))
  have hlog := log_sampling_loss_le hM₁ hMl hδ
  rw [← Real.rpow_mul hQ₀.le,
    show (3 / 2 : ℝ) * δ = ε / 128 by
      dsimp only [δ]; ring] at hlog
  have hlog₂ : 1 + 2 * (1 / 2 : ℝ) ^ 2 * Real.log M ^ 2 ≤ D ^ 2 * Q ^ (ε / 64) := by
    calc
      _ ≤ (1 + Real.log M) ^ 2 := by nlinarith only [Real.log_nonneg hM₁, sq_nonneg (Real.log M)]
      _ ≤ (D * Q ^ (ε / 128)) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [Real.log_nonneg hM₁]) hlog 2
      _ = _ := by
        rw [mul_pow, pow_two (Q ^ (ε / 128)), ← Real.rpow_add hQ₀]
        congr 2
        ring
  have hmε : (M : ℝ) ^ (3 * ε / 16) ≤ Q ^ (7 * ε / 32) := by
    have h := Real.rpow_le_rpow hM.le hMu (show 0 ≤ 3 * ε / 16 by linarith only [hε])
    rwa [← Real.rpow_mul hQ₀.le, show (7 / 6 : ℝ) * (3 * ε / 16) = 7 * ε / 32 by ring] at h
  have hfactor :
    ((M : ℝ) + Q) / V ^ 2 =
      B ^ 2 * (M : ℝ) ^ (3 * ε / 16) *
        (((M : ℝ) ^ (2 - 2 * σ) + Q * (M : ℝ) ^ (1 - 2 * σ)) / M) := by
    have hv' : (V ^ 2)⁻¹ = B ^ 2 * ((M : ℝ) ^ (3 * ε / 16) * (M : ℝ) ^ (-2 * σ)) := by
      dsimp only [V]
      rw [div_pow, inv_div, pow_two ((M : ℝ) ^ (σ - ε / 16 - ε / 32)), ← Real.rpow_add hM,
        div_eq_mul_inv, ← Real.rpow_neg hM.le, ← Real.rpow_add hM]
      congr 2
      ring
    have hL :
      (((M : ℝ) ^ (2 - 2 * σ) + Q * (M : ℝ) ^ (1 - 2 * σ)) / M) =
        ((M : ℝ) + Q) * (M : ℝ) ^ (-2 * σ) := by
      have hsub (r : ℝ) : (M : ℝ) ^ r / M = (M : ℝ) ^ (r - 1) := by
        rw [Real.rpow_sub hM, Real.rpow_one]
      rw [add_div, mul_div_assoc, hsub, hsub]
      rw [show (2 - 2 * σ) - 1 = 1 + (-2 * σ) by ring, show (1 - 2 * σ) - 1 = -2 * σ by ring,
        Real.rpow_add hM, Real.rpow_one]
      ring
    rw [div_eq_mul_inv, hv', hL]
    ring
  have h := cgl_separated_weak_energy hMₙ hT H hH hsep a hv hval
  refine h.trans ?_
  change 192 * Real.pi * (1 + 2 * (1 / 2 : ℝ) ^ 2 * Real.log M ^ 2) * ((M : ℝ) + Q) / V ^ 2 * E ≤ _
  rw [mul_div_assoc _ ((M : ℝ) + Q), hfactor]
  have hπ : 0 ≤ 192 * Real.pi := mul_nonneg (by norm_num only) Real.pi_pos.le
  have hterms : 0 ≤ (M : ℝ) ^ (2 - 2 * σ) + (q : ℝ) * T * (M : ℝ) ^ (1 - 2 * σ) :=
    add_nonneg (Real.rpow_nonneg hM.le _) (mul_nonneg hQ₀.le (Real.rpow_nonneg hM.le _))
  have haux :=
    mul_le_mul (mul_le_mul_of_nonneg_left hlog₂ hπ)
      (div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hmε (sq_nonneg B)) hsum hterms
          (mul_nonneg (sq_nonneg B) (Real.rpow_nonneg hQ₀.le _)))
        hM.le)
      (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg B) (Real.rpow_nonneg hM.le _)) hterms) hM.le)
      (mul_nonneg hπ (mul_nonneg (sq_nonneg D) (Real.rpow_nonneg hQ₀.le _)))
  have heq :
    192 * Real.pi * (D ^ 2 * Q ^ (ε / 64)) *
        ((B ^ 2 * Q ^ (7 * ε / 32) * (2 * Q ^ (w * (1 - σ) + γ))) / M) =
      C * Q ^ (w * (1 - σ) + 15 * ε / 64 + γ) / M := by
    rw [show w * (1 - σ) + 15 * ε / 64 + γ = ε / 64 + (7 * ε / 32 + (w * (1 - σ) + γ)) by ring,
      Real.rpow_add hQ₀ (ε / 64), Real.rpow_add hQ₀ (7 * ε / 32)]
    dsimp only [C]
    ring
  have haux' :
    192 * Real.pi * (1 + 2 * (1 / 2 : ℝ) ^ 2 * Real.log M ^ 2) *
        (B ^ 2 * (M : ℝ) ^ (3 * ε / 16) *
          (((M : ℝ) ^ (2 - 2 * σ) + Q * (M : ℝ) ^ (1 - 2 * σ)) / M)) ≤
      C * Q ^ (w * (1 - σ) + 15 * ε / 64 + γ) / M := by
    convert haux.trans_eq heq using 1
    ring
  exact
    mul_le_mul_of_nonneg_right
      (haux'.trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hQ.le (by linarith only [hγ])) hC)
          hM.le))
      hE

/-- At long amplified lengths the ordinary hybrid moment proves the
energy-normalized estimate, including the lower detecting threshold. -/
private theorem cgl_smooth_long_energy {ε B : ℝ} (hε : 0 < ε) (hB : 1 ≤ B) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {q M : ℕ} [NeZero q] {T σ : ℝ},
          1 ≤ T →
            1 < (q : ℝ) * T →
            7 / 10 ≤ σ →
            σ ≤ 4 / 5 →
            ((q : ℝ) * T) ^ (min 1 (75 * (1 - σ) / ((3 + 5 * σ) * (18 - 20 * σ)))) ≤ M →
            (M : ℝ) ≤ ((q : ℝ) * T) ^ (3 * (5 / (3 + 5 * σ)) / 2) →
            ∀ (H : DirichletCharacter ℂ q → Finset ℝ),
              (∀ χ, ∀ t ∈ H χ, |t| + 1 / 2 ≤ T) →
                (∀ χ, ∀ t ∈ H χ, ∀ u ∈ H χ, t ≠ u → 1 ≤ |t - u|) →
                ∀ a : ℕ → ℂ,
                  (∀ χ,
                      ∀ t ∈ H χ,
                        (M : ℝ) ^ (σ - ε / 16 - ε / 32) / B ≤
                          ‖hybridDirichletPoly (Finset.Ioc 0 M) (fun n ↦ a n * χ (n : ZMod q)) t‖) →
                    (∑ χ, (H χ).card : ℕ) ≤
                      C * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε / 4) / M *
                        ∑ n ∈ Finset.Ioc 0 M, ‖a n‖ ^ 2 := by
  obtain ⟨C, hC, hcount⟩ :=
    cgl_energy_of_length_terms (w := 30 / 13) (γ := 0) hε hB (div_nonneg hε.le (by norm_num only))
  refine ⟨C, hC, ?_⟩
  intro q M inst T σ hT hQ hlo hhi hl hu H hH hsep a hv
  let Q := (q : ℝ) * T
  have hα : 0 < 3 + 5 * σ := by linarith only [hlo]
  have hM₁ : 1 ≤ (M : ℝ) :=
    (Real.one_le_rpow hQ.le
          (le_min zero_le_one
            (div_nonneg (by linarith only [hhi]) (mul_pos hα (by linarith only [hhi])).le))).trans
      hl
  have hu' : (M : ℝ) ≤ Q ^ (15 / (2 * (3 + 5 * σ))) := by
    have h : 3 * (5 / (3 + 5 * σ)) / 2 = 15 / (2 * (3 + 5 * σ)) := by
      rw [mul_div_assoc, div_div, mul_comm (3 + 5 * σ) (2 : ℝ), ← mul_div_assoc]
      norm_num only
    exact h ▸ hu
  have hMu : (M : ℝ) ≤ Q ^ (7 / 6 : ℝ) :=
    hu.trans
      (Real.rpow_le_rpow_of_exponent_le hQ.le
        (by
          have h : (5 : ℝ) / (3 + 5 * σ) ≤ 10 / 13 := (div_le_iff₀ hα).mpr (by linarith only [hlo])
          linarith only [h]))
  have hsum : (M : ℝ) ^ (2 - 2 * σ) + Q * (M : ℝ) ^ (1 - 2 * σ) ≤ 2 * Q ^ ((30 / 13) * (1 - σ)) :=
    (long_length_bound_30_13 hQ.le (zero_lt_one.trans_le hM₁) hlo hhi zero_le_one
          ((Real.rpow_le_rpow_of_exponent_le hQ.le (mean_value_cutoff_le hlo hhi)).trans hl) hu'
          (by rw [one_mul])).trans_eq
      (by rw [mul_one])
  exact
    hcount hT hQ (Nat.one_le_cast.mp hM₁) hMu (by simpa only [add_zero] using hsum) H hH hsep a hv

/-- Only the powered estimate below the hybrid mean-square cutoff is
needed. The larger lengths are covered unconditionally. -/
theorem cgl_smooth_power_energy_of_short {ε : ℝ} (hε : 0 < ε)
    (hshort : CGLSmoothShortEnergyBound ε) : CGLSmoothPowerEnergyBound ε := by
  intro B hB
  obtain ⟨A, hA, hshort'⟩ := hshort B hB
  obtain ⟨D, hD, hlong⟩ := cgl_smooth_long_energy hε hB
  refine ⟨max A D, hA.trans (le_max_left _ _), ?_⟩
  intro q M inst T σ hT hQ hs hlo hhi hMl hMu H hH hsep a ha hv
  have hnonneg :
    0 ≤ ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε / 4) / M * ∑ n ∈ Finset.Ioc 0 M, ‖a n‖ ^ 2 := by
    exact
      mul_nonneg (div_nonneg (Real.rpow_nonneg (zero_lt_one.trans hQ).le _) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hcoef {C : ℝ} (hC : C ≤ max A D) :
    C * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε / 4) / M * ∑ n ∈ Finset.Ioc 0 M, ‖a n‖ ^ 2 ≤
      max A D * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε / 4) / M *
        ∑ n ∈ Finset.Ioc 0 M, ‖a n‖ ^ 2 := by
    convert mul_le_mul_of_nonneg_right hC hnonneg using 1 <;> ring
  by_cases hl : ((q : ℝ) * T) ^ (min 1 (75 * (1 - σ) / ((3 + 5 * σ) * (18 - 20 * σ)))) ≤ M
  · exact (hlong hT hQ hlo hhi hl hMu H hH hsep a hv).trans (hcoef (le_max_right _ _))
  · exact
      (hshort' hT hQ hs hlo hhi hMl (le_of_not_ge hl) H hH hsep a ha hv).trans
        (hcoef (le_max_left _ _))

/-- An energy-normalized estimate at the amplified length gives the
separated-prefix estimate. Dyadic selection loses only a logarithm,
and powering the partition preserves its total coefficient energy. -/
private theorem cgl_prefix_of_power_window {η ε lo hi w : ℝ} {prim : Prop} {l₁ u₁ l₂ u₂ : ℝ → ℝ}
    {admit : ℝ → ℝ → ℝ → Prop} {support : ℕ → Finset ℕ} (hsupport : ∀ N, support N ⊆ Finset.Ioc 0 N)
    (hη : 0 < η) (hη₁ : η ≤ 1) (hε : 0 < ε) (hloη : ∀ σ ∈ Set.Icc lo hi, η ≤ l₁ σ)
    (hup : ∀ σ ∈ Set.Icc lo hi, u₁ σ ≤ 1)
    (hchoose :
      ∀ {Q X σ : ℝ},
        1 < Q →
          σ ∈ Set.Icc lo hi →
          Q ^ l₁ σ ≤ X →
          X ≤ Q ^ u₁ σ →
          admit Q X σ →
          ∃ l : ℕ,
            0 < l ∧
              l ≤ max 2 ⌈1 / η⌉₊ ∧ Q ^ l₂ σ ≤ X ^ l ∧ X ^ l ≤ Q ^ u₂ σ ∧ X ^ l ≤ Q ^ (3 / 2 : ℝ))
    (hpower : CGLPowerEnergyWindow lo hi w ε l₂ u₂) :
    CGLPrefixWindow lo hi w ε l₁ u₁ admit support prim := by
  classical
  intro A hA
  let A₁ := max 1 A
  let δ := ε / 32
  let ξ := η * δ / 2
  let K₀ := max 2 ⌈1 / η⌉₊
  have hA₁ : 1 ≤ A₁ := le_max_left _ _
  have hδ : 0 < δ := by
    dsimp only [δ]; linarith only [hε]
  have hξ : 0 < ξ := div_pos (mul_pos hη hδ) zero_lt_two
  obtain ⟨m, hm⟩ := exists_nat_gt ((3 / 2 : ℝ) / ξ)
  have hmR : 0 < (m : ℝ) := (div_pos (by norm_num only) hξ).trans hm
  have hm₀ : 0 < m := Nat.cast_pos.mp hmR
  have hmξ : (3 / 2 : ℝ) * (1 / (m : ℝ)) ≤ ξ := by
    rw [mul_one_div]
    exact (div_le_iff₀ hmR).mpr ((div_lt_iff₀ hξ).mp hm |>.le.trans_eq (mul_comm _ _))
  let D₀ := max 1 ((NumberTheory.Heilbronn.divisorPowerBoundConstant m : ℝ) ^ (1 / (m : ℝ)))
  let G := (2 + 1 / Real.log (2 : ℝ)) * (1 + 1 / ξ)
  let B := (D₀ * A₁ * G) ^ K₀
  have hD₀ : 1 ≤ D₀ := le_max_left _ _
  have hlog := one_div_pos.mpr (Real.log_pos (by norm_num only : (1 : ℝ) < 2))
  have hG : 1 ≤ G := by
    exact
      one_le_mul_of_one_le_of_one_le (by linarith only [hlog])
        (le_add_of_nonneg_right (one_div_nonneg.mpr hξ.le))
  have hB₀ : 1 ≤ D₀ * A₁ * G :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD₀ hA₁) hG
  obtain ⟨C, hC, hcount⟩ := hpower B (one_le_pow₀ hB₀)
  refine ⟨G * C, mul_nonneg (zero_le_one.trans hG) hC, ?_⟩
  intro q X inst W hWs T σ hT hQ hs hlo hhi hl hu hadmit H _ hH hsep a ha f hlarge
  have hW := hWs.trans (hsupport X)
  let Q := (q : ℝ) * T
  have hQ₀ : 0 < Q := zero_lt_one.trans hQ
  have hσ : σ ∈ Set.Icc lo hi := ⟨hlo, hhi⟩
  have hlη : Q ^ η ≤ X := (Real.rpow_le_rpow_of_exponent_le hQ.le (hloη σ hσ)).trans hl
  obtain ⟨l, hl₀, hl₁, hll, hlu, hlim⟩ := hchoose hQ hσ hl hu hadmit
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl₀.ne'
  let M := X ^ (k + 1)
  have hX : 1 ≤ X := Nat.one_le_cast.mp ((Real.one_le_rpow hQ.le hη.le).trans hlη)
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (pow_pos (Nat.zero_lt_one.trans_le hX) _)
  have hMl : Q ^ l₂ σ ≤ M := by simpa only [M, Nat.cast_pow] using hll
  have hMu : (M : ℝ) ≤ Q ^ u₂ σ := by simpa only [M, Nat.cast_pow] using hlu
  have hMu' : (M : ℝ) ≤ Q ^ (3 / 2 : ℝ) := by simpa only [M, Nat.cast_pow] using hlim
  let D := D₀ * Q ^ ξ
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hD₀ (Real.one_le_rpow hQ.le hξ.le)
  have hdiv (n : ℕ) (hn : n ∈ Finset.Ioc 0 M) : (n.divisors.card : ℝ) ≤ D := by
    obtain ⟨hn₀, hnM⟩ := Finset.mem_Ioc.mp hn
    have h := divisors_card_le_at_cutoff hn₀ hnM hm₀
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at h
    refine
      h.trans
        (mul_le_mul (le_max_right _ _) ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (zero_le_one.trans hD₀))
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hMu' (one_div_nonneg.mpr hmR.le)).trans ?_
    rw [← Real.rpow_mul hQ₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hQ.le hmξ
  let d := Nat.log 2 X + 1
  let f' (χ : DirichletCharacter ℂ q) (t : ℝ) := min (f χ t) (2 ^ d)
  have hpad : W ⊆ Finset.range (2 ^ d) := fun n hn ↦
    Finset.mem_range.mpr
      ((Finset.mem_Ioc.mp (hW hn)).2.trans_lt (Nat.lt_pow_succ_log_self (by decide) X))
  have hlarge' (χ : DirichletCharacter ℂ q) (t : ℝ) (ht : t ∈ H χ) :
    (X : ℝ) ^ (σ - ε / 16) ≤
      ‖hybridDirichletPoly (W.filter (fun n ↦ n < f' χ t)) (fun n ↦ a n * χ (n : ZMod q)) t‖ := by
    have hf : W.filter (fun n ↦ n < f' χ t) = W.filter (fun n ↦ n < f χ t) := by
      ext n
      simp only [Finset.mem_filter, f', lt_min_iff]
      exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, Finset.mem_range.mp (hpad h.1)⟩⟩
    rw [hf]
    exact hlarge χ t ht
  have hXu : (X : ℝ) ≤ Q :=
    hu.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hQ.le (hup σ hσ))
  have hdepth : (d : ℝ) + 1 ≤ G * Q ^ ξ := by
    dsimp only [d, G]
    rw [Nat.cast_add, Nat.cast_one, add_assoc, show (1 + 1 : ℝ) = 2 by norm_num only]
    exact
      (ingham_log_depth_le (zero_lt_one.trans_le hX) hXu).trans
        ((mul_le_mul_of_nonneg_left (log_sampling_loss_le hQ.le le_rfl hξ)
              (add_nonneg zero_le_two hlog.le)).trans_eq
          (by ring))
  let Z := (D * A₁) ^ (k + 1)
  have hDA := mul_pos (zero_lt_one.trans_le hD) (zero_lt_one.trans_le hA₁)
  have hZ : 0 < Z := pow_pos hDA _
  have hbd : D * A₁ * ((d : ℝ) + 1) ≤ (D₀ * A₁ * G) * (X : ℝ) ^ δ := by
    calc
      _ ≤ D * A₁ * (G * Q ^ ξ) := mul_le_mul_of_nonneg_left hdepth hDA.le
      _ = (D₀ * A₁ * G) * (Q ^ ξ * Q ^ ξ) := by
        dsimp only [D]; ring
      _ ≤ _ := by
        rw [← Real.rpow_add hQ₀,
          show ξ + ξ = η * δ by
            dsimp only [ξ]; ring,
          Real.rpow_mul hQ₀.le]
        exact
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.rpow_nonneg hQ₀.le _) hlη hδ.le)
            (zero_le_one.trans hB₀)
  have hZdepth : Z * ((d : ℝ) + 1) ^ (k + 1) ≤ B * (M : ℝ) ^ δ := by
    rw [← mul_pow]
    refine (pow_le_pow_left₀ (mul_nonneg hDA.le (Nat.cast_add_one_pos d).le) hbd _).trans ?_
    rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ δ) _, ← Real.rpow_mul (Nat.cast_nonneg X),
      mul_comm δ, Real.rpow_mul (Nat.cast_nonneg X), Real.rpow_natCast]
    simp only [M, Nat.cast_pow]
    exact
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB₀ hl₁)
        (Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _)
  let S₀ := C * Q ^ (w * (1 - σ) + ε / 4) / M
  have hS₀ : 0 ≤ S₀ := by exact div_nonneg (mul_nonneg hC (Real.rpow_nonneg hQ₀.le _)) hM.le
  have hbound :=
    cgl_hybrid_prefix_count_of_power_energy W hW hX d hpad a k (zero_le_one.trans hA₁)
      (zero_le_one.trans hD) (div_nonneg hS₀ (sq_nonneg Z))
      (fun n hn ↦ (ha n hn).trans (le_max_right _ _)) hdiv H f' (fun _ _ _ ↦ min_le_right _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg X) _) hlarge' ?_
  · change _ ≤ (G * C) * Q ^ (w * (1 - σ) + ε / 2)
    refine hbound.trans ?_
    have hmass : (D * A₁) ^ (k + 1) * A₁ ^ (k + 1) * (X : ℝ) ^ (k + 1) ≤ Z ^ 2 * M := by
      dsimp only [Z]
      rw [sq, show (X : ℝ) ^ (k + 1) = (M : ℝ) by simp only [M, Nat.cast_pow]]
      exact
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (zero_le_one.trans hA₁)
              (le_mul_of_one_le_left (zero_le_one.trans hA₁) hD) _)
            hZ.le)
          hM.le
    refine
      (mul_le_mul hdepth (mul_le_mul_of_nonneg_left hmass (div_nonneg hS₀ (sq_nonneg _)))
            (mul_nonneg (div_nonneg hS₀ (sq_nonneg _))
              (mul_nonneg (mul_nonneg hZ.le (pow_nonneg (zero_le_one.trans hA₁) _))
                (pow_nonneg (Nat.cast_nonneg X) _)))
            (mul_nonneg (zero_le_one.trans hG) (Real.rpow_nonneg hQ₀.le _))).trans
        ?_
    rw [div_mul_eq_mul_div, mul_div_assoc,
      show Z ^ 2 * (M : ℝ) / Z ^ 2 = (M : ℝ) by
        rw [mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hZ.ne')]]
    have hcancel : S₀ * M = C * Q ^ (w * (1 - σ) + ε / 4) := by
      dsimp only [S₀]
      rw [div_mul_cancel₀ _ hM.ne']
    have heq : G * Q ^ ξ * (S₀ * M) = (G * C) * Q ^ (ξ + (w * (1 - σ) + ε / 4)) := by
      rw [hcancel]
      calc
        _ = (G * C) * (Q ^ ξ * Q ^ (w * (1 - σ) + ε / 4)) := by ring
        _ = _ := by rw [← Real.rpow_add hQ₀]
    rw [heq]
    exact
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hQ.le
          (by
            dsimp only [ξ, δ]
            nlinarith only [mul_le_mul_of_nonneg_right hη₁ hε.le, hε]))
        (mul_nonneg (zero_le_one.trans hG) hC)
  · intro b hb H' hsub hbvalue
    let b' (n : ℕ) := (Z : ℂ)⁻¹ * b n
    have hb' (n : ℕ) (hn : n ∈ Finset.Ioc 0 M) : ‖b' n‖ ≤ 1 := by
      change ‖(Z : ℂ)⁻¹ * b n‖ ≤ 1
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hZ.le, inv_mul_eq_div]
      exact (div_le_one hZ).mpr (hb n hn)
    have hv (χ : DirichletCharacter ℂ q) (t : ℝ) (ht : t ∈ H' χ) :
      (M : ℝ) ^ (σ - ε / 16 - δ) / B ≤
        ‖hybridDirichletPoly (Finset.Ioc 0 M) (fun n ↦ b' n * χ (n : ZMod q)) t‖ := by
      have hp : ((X : ℝ) ^ (σ - ε / 16)) ^ (k + 1) = (M : ℝ) ^ (σ - ε / 16) := by
        rw [← Real.rpow_natCast ((X : ℝ) ^ (σ - ε / 16)) _, ← Real.rpow_mul (Nat.cast_nonneg X),
          mul_comm (σ - ε / 16), Real.rpow_mul (Nat.cast_nonneg X), Real.rpow_natCast]
        simp only [M, Nat.cast_pow]
      have h := hbvalue χ t ht
      rw [div_pow, hp] at h
      have heq :
        hybridDirichletPoly (Finset.Ioc 0 M) (fun n ↦ b' n * χ (n : ZMod q)) t =
          (Z : ℂ)⁻¹ * hybridDirichletPoly (Finset.Ioc 0 M) (fun n ↦ b n * χ (n : ZMod q)) t := by
        simp only [hybridDirichletPoly, b', Finset.mul_sum, mul_assoc]
      rw [heq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hZ.le, inv_mul_eq_div]
      refine le_trans ?_ (div_le_div_of_nonneg_right h hZ.le)
      rw [div_div, mul_comm (((d : ℝ) + 1) ^ (k + 1)) Z, Real.rpow_sub hM, div_div]
      exact
        div_le_div_of_nonneg_left (Real.rpow_nonneg hM.le _)
          (mul_pos hZ (pow_pos (Nat.cast_add_one_pos d) _)) (hZdepth.trans_eq (mul_comm _ _))
    have h :=
      hcount hT hQ hs hlo hhi hMl hMu H' (fun χ t ht ↦ hH χ t (hsub χ ht))
        (fun χ t ht u hu' hne ↦ hsep χ t (hsub χ ht) u (hsub χ hu') hne) b' hb' hv
    refine h.trans_eq ?_
    change S₀ * (∑ n ∈ Finset.Ioc 0 M, ‖b' n‖ ^ 2) = _
    simp only [b', M, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hZ.le, mul_pow,
      inv_pow, ← Finset.mul_sum, div_eq_mul_inv, mul_assoc]

/-- Amplification in the lower CGL band using the usual length interval. -/
theorem cgl_smooth_prefix_of_power_energy {η ε : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (hpower : CGLSmoothPowerEnergyBound ε) : CGLSmoothPrefixBound η ε := by
  refine
    cgl_prefix_of_power_window (fun _ ↦ Finset.Subset.rfl) hη hη₁ hε (fun _ _ ↦ le_rfl)
      (fun _ _ ↦ by linarith only [hε₁]) ?_ hpower
  intro Q X σ hQ hσ hl hu _
  let α : ℝ := 5 / (3 + 5 * σ)
  have hden : 0 < 3 + 5 * σ := by linarith only [hσ.1]
  have hα₀ : 0 < α := div_pos (by norm_num only) hden
  have hα₁ : α ≤ 1 := (div_le_iff₀ hden).mpr (by linarith only [hσ.1])
  have hαₗ : (5 / 7 : ℝ) ≤ α := (le_div_iff₀ hden).mpr (by linarith only [hσ.2])
  have hXh : X ≤ Q ^ (3 * α / 4) :=
    hu.trans (Real.rpow_le_rpow_of_exponent_le hQ.le (by linarith only [hαₗ, hε₁]))
  obtain ⟨l, hl₀, hl₁, hll, hlu⟩ := exists_bounded_power_with_slack hQ hη hα₀ hα₁ hl hXh
  exact
    ⟨l, hl₀, hl₁, hll, hlu,
      hlu.trans (Real.rpow_le_rpow_of_exponent_le hQ.le (by linarith only [hα₁]))⟩

/-- The minimum powered-length exponent at which the height term of the
ordinary hybrid mean square fits the slope `w`. -/
noncomputable def cglMeanSquareCutoff (w σ : ℝ) : ℝ :=
  (1 - w * (1 - σ)) / (2 * σ - 1)

/-- Mean-square length cutoff on the upper band at slope 41/20. -/
noncomputable abbrev cglUpperMeanSquareCutoff (σ : ℝ) : ℝ :=
  cglMeanSquareCutoff (41 / 20) σ

/-- The mean-square cutoff is positive and at most one for the bands and
slopes used in the smooth density argument. -/
private theorem cgl_mean_square_cutoff_bounds {w σ : ℝ} (hw₀ : 2 ≤ w) (hw₁ : w ≤ 7 / 3)
    (hσ₀ : 7 / 10 ≤ σ) (hσ₁ : σ ≤ 1) :
    0 < cglMeanSquareCutoff w σ ∧ cglMeanSquareCutoff w σ ≤ 1 := by
  have hd : 0 < 2 * σ - 1 := by linarith only [hσ₀]
  have hs : 0 ≤ 1 - σ := sub_nonneg.mpr hσ₁
  have hl := mul_le_mul_of_nonneg_right hw₀ hs
  have hu := mul_le_mul_of_nonneg_right hw₁ hs
  exact ⟨div_pos (by linarith only [hu, hσ₀]) hd, (div_le_iff₀ hd).mpr (by linarith only [hl])⟩

/-- The short-prefix estimate still needed on the compact upper band. -/
abbrev CGLUpperShortPrefix (δ ε : ℝ) : Prop :=
  CGLPrefixWindow (4 / 5) (1 - δ) (41 / 20) ε (fun _ ↦ ε / 16)
    (fun σ ↦ cglUpperMeanSquareCutoff σ / 2)

/-- Above real part 4/5 the cutoff is at least 3/4, enough to dominate
the minimum length required by the normalization of powered prefixes. -/
private theorem cgl_upper_cutoff_ge {σ : ℝ} (hσ : 4 / 5 ≤ σ) :
    3 / 4 ≤ cglUpperMeanSquareCutoff σ := by
  refine (le_div_iff₀ (show 0 < 2 * σ - 1 by linarith only [hσ])).mpr ?_
  linarith only [hσ]

/-- The hybrid mean-square lower length exponent after charging an additional
density exponent `γ` to the term proportional to the conductor-height product. -/
noncomputable def cglRelaxedCutoff (w γ σ : ℝ) : ℝ :=
  (1 - w * (1 - σ) - γ) / (2 * σ - 1)

/-- The upper length exponent allowed by the length term in the hybrid
large sieve, capped at the maximum length used in the threshold estimate.
At `σ = 1` the length term is constant and only the cap applies. -/
noncomputable def cglRelaxedUpper (w γ σ : ℝ) : ℝ :=
  min (7 / 6) (if σ < 1 then w / 2 + γ / (2 - 2 * σ) else 7 / 6)

/-- On the mean-square length window the two hybrid large-sieve terms fit
the density exponent, uniformly in the coefficient energy. -/
private theorem cgl_energy_of_mean_square_window {ε lo hi w γ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ : γ ≤ ε / 64) (hlo₀ : 7 / 10 ≤ lo) (hhi₁ : hi ≤ 1) (hw₁ : w ≤ 7 / 3) :
    CGLPowerEnergyWindow lo hi w ε (cglRelaxedCutoff w γ) (cglRelaxedUpper w γ) := by
  intro B hB
  obtain ⟨C, hC, hcount⟩ := cgl_energy_of_length_terms (w := w) hε hB hγ
  refine ⟨C, hC, ?_⟩
  intro q M inst T σ hT hQ _ hlo hhi hl hu H hH hsep a _ hv
  let Q := (q : ℝ) * T
  let b := cglRelaxedCutoff w γ σ
  have hσ : σ ≤ 1 := hhi.trans hhi₁
  have hσ₀ := hlo₀.trans hlo
  have hden : 0 < 2 * σ - 1 := by linarith only [hσ₀]
  have hb : 0 ≤ b := by
    exact
      div_nonneg
        (by nlinarith only [hγ, hε₁, mul_le_mul_of_nonneg_right hw₁ (sub_nonneg.mpr hσ), hσ₀])
        hden.le
  have hM : 1 ≤ (M : ℝ) := (Real.one_le_rpow hQ.le hb).trans hl
  have hMu : (M : ℝ) ≤ Q ^ (7 / 6 : ℝ) :=
    hu.trans (Real.rpow_le_rpow_of_exponent_le hQ.le (min_le_left _ _))
  have hfirst : (M : ℝ) ^ (2 - 2 * σ) ≤ Q ^ (w * (1 - σ) + γ) := by
    rcases lt_or_eq_of_le hσ with hs | rfl
    · have hs' : 0 < 2 - 2 * σ := by linarith only [hs]
      have hule : cglRelaxedUpper w γ σ ≤ w / 2 + γ / (2 - 2 * σ) := by
        unfold cglRelaxedUpper
        rw [ite_eq_left hs]
        exact min_le_right _ _
      have h :=
        Real.rpow_le_rpow (Nat.cast_nonneg _)
          (hu.trans (Real.rpow_le_rpow_of_exponent_le hQ.le hule)) hs'.le
      rwa [← Real.rpow_mul (zero_lt_one.trans hQ).le, add_mul, div_mul_cancel₀ _ hs'.ne',
        show w / 2 * (2 - 2 * σ) = w * (1 - σ) by ring] at h
    · simp only [mul_one, sub_self, mul_zero, zero_add, Real.rpow_zero]
      exact Real.one_le_rpow hQ.le hγ₀
  have hsecond : Q * (M : ℝ) ^ (1 - 2 * σ) ≤ Q ^ (w * (1 - σ) + γ) := by
    have h :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (zero_lt_one.trans hQ) b) hl
        (show 1 - 2 * σ ≤ 0 by linarith only [hσ₀])
    refine (mul_le_mul_of_nonneg_left h (zero_lt_one.trans hQ).le).trans_eq ?_
    change Q * (Q ^ b) ^ (1 - 2 * σ) = _
    conv_lhs =>
      arg 1; rw [← Real.rpow_one Q]
    rw [← Real.rpow_mul (zero_lt_one.trans hQ).le, ← Real.rpow_add (zero_lt_one.trans hQ)]
    congr 1
    change 1 + cglRelaxedCutoff w γ σ * (1 - 2 * σ) = _
    unfold cglRelaxedCutoff
    rw [show 1 - 2 * σ = -(2 * σ - 1) by ring, mul_neg, div_mul_cancel₀ _ hden.ne']
    ring
  exact
    hcount hT hQ (Nat.one_le_cast.mp hM) hMu ((add_le_add hfirst hsecond).trans_eq (two_mul _).symm)
      H hH hsep a hv

/-- A bounded integer power places the detector length in the ordinary
hybrid mean-square window for slope `w`. -/
abbrev CGLMeanSquarePowerFits (w ε Q N σ : ℝ) : Prop :=
  ∃ k : ℕ,
    0 < k ∧ k ≤ max 2 ⌈1 / (ε / 16)⌉₊ ∧ Q ^ cglMeanSquareCutoff w σ ≤ N ^ k ∧ N ^ k ≤ Q ^ (w / 2)

/-- The upper-band mean-square window uses slope 41/20. -/
abbrev CGLUpperPowerFits (ε Q N σ : ℝ) : Prop :=
  CGLMeanSquarePowerFits (41 / 20) ε Q N σ

/-- Only lengths with no admissible integer amplification require another
large-value estimate on the compact upper band. -/
abbrev CGLUpperUncoveredPrefix (δ ε : ℝ) : Prop :=
  CGLPrefixWindow (4 / 5) (1 - δ) (41 / 20) ε (fun _ ↦ ε / 16) (fun _ ↦ 1 / 2 + ε / 32)
    (fun Q N σ ↦ ¬CGLUpperPowerFits ε Q N σ)

/-- A fixed-support count only at upper-band lengths with no mean-square power. -/
abbrev CGLUpperUncoveredFixed (δ ε : ℝ) : Prop :=
  CGLFixedWindow (4 / 5) (1 - δ) (41 / 20) ε (fun _ ↦ ε / 16) (fun _ ↦ 1 / 2 + ε / 32)
    (fun Q N σ ↦ ¬CGLUpperPowerFits ε Q N σ)

/-- The upper-band fixed count on the half-open dyadic interval
and to lengths without an applicable mean-square power. -/
abbrev CGLUpperDetectorFixed (δ ε : ℝ) : Prop :=
  CGLFixedWindow (4 / 5) (1 - δ) (41 / 20) ε (fun _ ↦ ε / 16) (fun _ ↦ 1 / 2 + ε / 32)
    (fun Q N σ ↦ ¬CGLUpperPowerFits ε Q N σ) (fun N ↦ Finset.Ioc (N / 2) N)

/-- For positive loss ε, the exponent ε / 16 used in both strip tests is positive
by division by a positive numeral. This lets the power lower bound exceed one. -/
private theorem cgl_loss_sixteenth_pos {ε : ℝ} (hε : 0 < ε) : 0 < ε / 16 := by
  exact div_pos hε (by norm_num only)

/-- The upper-band fixed-support estimate supplies all uncovered prefixes
by sign averaging on their dyadic partitions. -/
theorem cgl_upper_uncovered_of_fixed {δ ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hfixed : CGLUpperUncoveredFixed δ ε) : CGLUpperUncoveredPrefix δ ε := by
  exact
    cgl_prefix_of_fixed_window hε (fun _ ↦ Finset.Subset.rfl)
      (fun _ _ ↦ (cgl_loss_sixteenth_pos hε).le) (fun _ _ ↦ by linarith only [hε₁]) hfixed

/-- The square is an admissible amplification above the usual long-prefix cutoff. -/
private theorem cgl_upper_square_fits {Q X σ ε : ℝ} (hQ : 1 < Q) (hε₁ : ε ≤ 1 / 5)
    (hl : Q ^ (cglUpperMeanSquareCutoff σ / 2) ≤ X) (hu : X ≤ Q ^ (1 / 2 + ε / 32)) :
    CGLUpperPowerFits ε Q X σ := by
  have hX : 0 ≤ X := (Real.rpow_nonneg (zero_lt_one.trans hQ).le _).trans hl
  have hl' := pow_le_pow_left₀ (Real.rpow_nonneg (zero_lt_one.trans hQ).le _) hl 2
  have hu' := pow_le_pow_left₀ hX hu 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_lt_one.trans hQ).le, Nat.cast_ofNat,
    div_mul_cancel₀ _ (by norm_num only)] at hl'
  rw [← Real.rpow_natCast (Q ^ (1 / 2 + ε / 32)) 2, ← Real.rpow_mul (zero_lt_one.trans hQ).le,
    Nat.cast_ofNat, show (1 / 2 + ε / 32) * 2 = 1 + ε / 16 by ring] at hu'
  exact
    ⟨2, by decide, le_max_left _ _, hl',
      hu'.trans (Real.rpow_le_rpow_of_exponent_le hQ.le (by linarith only [hε₁]))⟩

/-- For an upper-band detector length the first integer power reaching the
lower endpoint is the ceiling of the logarithmic ratio. It is uniformly
bounded, so checking its upper endpoint decides whether any power fits. -/
private theorem cgl_mean_square_power_fits_iff {Q X σ ε w : ℝ} (hQ : 1 < Q) (hε : 0 < ε)
    (hw₀ : 2 ≤ w) (hw₁ : w ≤ 7 / 3) (hσ₀ : 7 / 10 ≤ σ) (hσ₁ : σ ≤ 1) (hl : Q ^ (ε / 16) ≤ X) :
    CGLMeanSquarePowerFits w ε Q X σ ↔
      X ^ ⌈cglMeanSquareCutoff w σ * Real.log Q / Real.log X⌉₊ ≤ Q ^ (w / 2) := by
  let b := cglMeanSquareCutoff w σ
  let η := ε / 16
  have hQ₀ := zero_lt_one.trans hQ
  have hη : 0 < η := by exact cgl_loss_sixteenth_pos hε
  have hX := (Real.one_lt_rpow hQ hη).trans_le hl
  have hX₀ := zero_lt_one.trans hX
  have hq := Real.log_pos hQ
  have hx := Real.log_pos hX
  obtain ⟨hb, hb₁⟩ := cgl_mean_square_cutoff_bounds hw₀ hw₁ hσ₀ hσ₁
  have hlogl := Real.log_le_log (Real.rpow_pos_of_pos hQ₀ η) hl
  rw [Real.log_rpow hQ₀] at hlogl
  let r := b * Real.log Q / Real.log X
  let k := ⌈r⌉₊
  have hr : 0 < r := div_pos (mul_pos hb hq) hx
  have hratio : r ≤ 1 / η := by
    apply (div_le_div_iff₀ hx hη).mpr
    rw [one_mul]
    exact
      (show b * Real.log Q * η = b * (η * Real.log Q) by ring).trans_le
        ((mul_le_of_le_one_left (mul_nonneg hη.le hq.le) hb₁).trans hlogl)
  have hk : b * Real.log Q ≤ k * Real.log X := (div_le_iff₀ hx).mp (Nat.le_ceil r)
  constructor
  · rintro ⟨j, _, _, hj, hju⟩
    have hlogj := Real.log_le_log (Real.rpow_pos_of_pos hQ₀ b) hj
    rw [← Real.rpow_natCast X j, Real.log_rpow hQ₀, Real.log_rpow hX₀] at hlogj
    have hkj : k ≤ j := Nat.ceil_le.mpr ((div_le_iff₀ hx).mpr hlogj)
    exact (pow_le_pow_right₀ hX.le hkj).trans hju
  · intro hku
    refine ⟨k, Nat.ceil_pos.mpr hr, (Nat.ceil_mono hratio).trans (le_max_right _ _), ?_, hku⟩
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hQ₀ _) (pow_pos hX₀ k)).mp
    simpa only [Real.log_rpow hQ₀, ← Real.rpow_natCast X k, Real.log_rpow hX₀] using hk

/-- The first integer power reaching the upper-band cutoff fits exactly
when its length is at most the upper endpoint of the mean-square window. -/
theorem cgl_upper_power_fits_iff {Q X σ ε : ℝ} (hQ : 1 < Q) (hε : 0 < ε) (hσ₀ : 4 / 5 ≤ σ)
    (hσ₁ : σ ≤ 1) (hl : Q ^ (ε / 16) ≤ X) :
    CGLUpperPowerFits ε Q X σ ↔
      X ^ ⌈cglUpperMeanSquareCutoff σ * Real.log Q / Real.log X⌉₊ ≤ Q ^ (41 / 40 : ℝ) := by
  simpa only [show (41 / 20 : ℝ) / 2 = 41 / 40 by norm_num only] using
    cgl_mean_square_power_fits_iff (w := 41 / 20) hQ hε (by norm_num only) (by norm_num only)
      ((by norm_num only : (7 : ℝ) / 10 ≤ 4 / 5).trans hσ₀) hσ₁ hl

/-- Consecutive powers below and above the window exclude all integer powers. -/
private theorem cgl_upper_no_power {Q X σ ε : ℝ} {k : ℕ} (hQ : 1 < Q) (hX : 1 < X)
    (hk : 41 / 40 < (k : ℝ) * (Real.log X / Real.log Q))
    (hk' : ((k : ℝ) - 1) * (Real.log X / Real.log Q) < cglUpperMeanSquareCutoff σ) :
    ¬CGLUpperPowerFits ε Q X σ := by
  let a := Real.log X / Real.log Q
  let b := cglUpperMeanSquareCutoff σ
  have hQ₀ := zero_lt_one.trans hQ
  have hX₀ := zero_lt_one.trans hX
  have hq := Real.log_pos hQ
  have hx := Real.log_pos hX
  have ha : 0 < a := div_pos hx hq
  have hpow (j : ℕ) (u : ℝ) : X ^ j ≤ Q ^ u ↔ (j : ℝ) * a ≤ u := by
    dsimp only [a]
    rw [← mul_div_assoc, div_le_iff₀ hq, ← Real.log_rpow hQ₀ u, ← Real.log_rpow hX₀ (j : ℝ),
      Real.rpow_natCast]
    exact (Real.log_le_log_iff (pow_pos hX₀ j) (Real.rpow_pos_of_pos hQ₀ u)).symm
  have hpow' (j : ℕ) (u : ℝ) : Q ^ u ≤ X ^ j ↔ u ≤ (j : ℝ) * a := by
    dsimp only [a]
    rw [← mul_div_assoc, le_div_iff₀ hq, ← Real.log_rpow hQ₀, ← Real.log_rpow hX₀,
      Real.rpow_natCast]
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hQ₀ u) (pow_pos hX₀ j)).symm
  rintro ⟨j, _, _, hjl, hju⟩
  change X ^ j ≤ Q ^ ((41 / 20 : ℝ) / 2) at hju
  rw [show (41 / 20 : ℝ) / 2 = 41 / 40 by norm_num only] at hju
  change Q ^ b ≤ X ^ j at hjl
  change 41 / 40 < (k : ℝ) * a at hk
  change ((k : ℝ) - 1) * a < b at hk'
  by_cases hj : k ≤ j
  · have hkj := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj : (k : ℝ) ≤ j) ha.le
    have h := (hpow j (41 / 40)).mp hju
    linarith only [hk, hkj, h]
  · have hjk : (j : ℝ) + 1 ≤ k := by
      simpa only [Nat.cast_succ] using
        (Nat.cast_le.mpr (Nat.succ_le_of_lt (lt_of_not_ge hj)) : (↑j.succ : ℝ) ≤ k)
    have hja := mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ (k : ℝ) - 1 by linarith only [hjk]) ha.le
    exact (not_lt_of_ge ((hpow' j b).mp hjl)) (hja.trans_lt hk')

/-- On the compact upper band the logarithmic length can miss the hybrid
mean-square window only between two consecutive powers, indexed from 3 through 40. -/
theorem cgl_upper_gap_iff {Q X σ ε : ℝ} (hQ : 1 < Q) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 5)
    (hσ₀ : 4 / 5 ≤ σ) (hσ₁ : σ ≤ 1) (hl : Q ^ (ε / 16) ≤ X) (hu : X ≤ Q ^ (1 / 2 + ε / 32)) :
    ¬CGLUpperPowerFits ε Q X σ ↔
      ∃ k : ℕ,
        3 ≤ k ∧
          k ≤ 40 ∧
          41 / 40 < (k : ℝ) * (Real.log X / Real.log Q) ∧
          ((k : ℝ) - 1) * (Real.log X / Real.log Q) < cglUpperMeanSquareCutoff σ := by
  let a := Real.log X / Real.log Q
  let b := cglUpperMeanSquareCutoff σ
  have hQ₀ := zero_lt_one.trans hQ
  have hX := (Real.one_lt_rpow hQ (cgl_loss_sixteenth_pos hε)).trans_le hl
  have hX₀ := zero_lt_one.trans hX
  have hq := Real.log_pos hQ
  have hx := Real.log_pos hX
  have ha : 0 < a := div_pos hx hq
  have hau : a ≤ 1 / 2 + ε / 32 := by
    apply (div_le_iff₀ hq).mpr
    exact (Real.log_le_log hX₀ hu).trans_eq (Real.log_rpow hQ₀ _)
  have hb : 0 < b := by
    change 0 < (1 - (41 / 20) * (1 - σ)) / (2 * σ - 1)
    exact div_pos (by linarith only [hσ₀]) (by linarith only [hσ₀])
  have hbu : b ≤ 1 := by
    change (1 - (41 / 20) * (1 - σ)) / (2 * σ - 1) ≤ 1
    apply (div_le_iff₀ (show 0 < 2 * σ - 1 by linarith only [hσ₀])).mpr
    linarith only [hσ₁]
  have hpow (j : ℕ) (u : ℝ) : X ^ j ≤ Q ^ u ↔ (j : ℝ) * a ≤ u := by
    dsimp only [a]
    rw [← mul_div_assoc, div_le_iff₀ hq, ← Real.log_rpow hQ₀ u, ← Real.log_rpow hX₀ (j : ℝ),
      Real.rpow_natCast]
    exact (Real.log_le_log_iff (pow_pos hX₀ j) (Real.rpow_pos_of_pos hQ₀ u)).symm
  constructor
  · intro hno
    let r := b * Real.log Q / Real.log X
    let k := ⌈r⌉₊
    have hr : 0 < r := div_pos (mul_pos hb hq) hx
    have he : r * a = b := by
      dsimp only [r, a]
      rw [← mul_div_assoc, div_mul_cancel₀ _ hx.ne', mul_div_cancel_right₀ _ hq.ne']
    have hk' : ((k : ℝ) - 1) * a < b := by
      rw [← he]
      exact mul_lt_mul_of_pos_right (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one hr.le)) ha
    have hk : 41 / 40 < (k : ℝ) * a := by
      exact
        lt_of_not_ge fun h ↦
          hno ((cgl_upper_power_fits_iff hQ hε hσ₀ hσ₁ hl).mpr ((hpow k (41 / 40)).mpr h))
    refine ⟨k, ?_, ?_, hk, hk'⟩
    · by_contra! h
      have hk₂ : k ≤ 2 := Nat.le_of_lt_succ h
      have hka := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk₂ : (k : ℝ) ≤ 2) ha.le
      norm_num only [Nat.cast_ofNat] at hka
      linarith only [hka, hk, hau, hε₁]
    · by_contra! h
      have hk₄₁ : (41 : ℝ) ≤ k := Nat.cast_le.mpr (Nat.succ_le_of_lt h)
      have ha' := mul_le_mul_of_nonneg_right (show 40 ≤ (k : ℝ) - 1 by linarith only [hk₄₁]) ha.le
      linarith only [ha', hk, hk', hbu]
  · rintro ⟨k, _, _, hk, hk'⟩
    exact cgl_upper_no_power hQ hX hk hk'

/-- The fixed detector count needed on the compact upper band is exactly the
count for supports whose normalized logarithmic lengths lie between consecutive
usable powers. The original half-open dyadic support and threshold are retained. -/
theorem cgl_upper_detector_fixed_iff {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 5) :
    CGLUpperDetectorFixed δ ε ↔
      CGLFixedWindow (4 / 5) (1 - δ) (41 / 20) ε (fun _ ↦ ε / 16) (fun _ ↦ 1 / 2 + ε / 32)
        (fun Q X σ ↦
          ∃ k : ℕ,
            3 ≤ k ∧
              k ≤ 40 ∧
              41 / 40 < (k : ℝ) * (Real.log X / Real.log Q) ∧
              ((k : ℝ) - 1) * (Real.log X / Real.log Q) < cglUpperMeanSquareCutoff σ)
        (fun N ↦ Finset.Ioc (N / 2) N) := by
  constructor <;> intro h A B hA hB <;> obtain ⟨C, hC, hc⟩ := h A B hA hB <;> refine ⟨C, hC, ?_⟩
  · intro q N inst I hI T σ hT hQ hs hσ₀ hσ₁ hl hu hgap
    exact
      hc I hI hT hQ hs hσ₀ hσ₁ hl hu
        ((cgl_upper_gap_iff hQ hε hε₁ hσ₀ (hσ₁.trans (sub_le_self _ hδ)) hl hu).mpr hgap)
  · intro q N inst I hI T σ hT hQ hs hσ₀ hσ₁ hl hu hno
    exact
      hc I hI hT hQ hs hσ₀ hσ₁ hl hu
        ((cgl_upper_gap_iff hQ hε hε₁ hσ₀ (hσ₁.trans (sub_le_self _ hδ)) hl hu).mp hno)

/-- When the logarithmic prefix length is at most the width of the
mean-square window, rounding up the logarithmic ratio stays in the window. -/
theorem cgl_upper_short_power_fits {Q X σ ε : ℝ} (hQ : 1 < Q) (hε : 0 < ε) (hσ₀ : 4 / 5 ≤ σ)
    (hσ₁ : σ ≤ 1) (hl : Q ^ (ε / 16) ≤ X) (hu : X ≤ Q ^ (41 / 40 - cglUpperMeanSquareCutoff σ)) :
    CGLUpperPowerFits ε Q X σ := by
  apply (cgl_upper_power_fits_iff hQ hε hσ₀ hσ₁ hl).mpr
  let b := cglUpperMeanSquareCutoff σ
  have hQ₀ := zero_lt_one.trans hQ
  have hX := (Real.one_lt_rpow hQ (cgl_loss_sixteenth_pos hε)).trans_le hl
  have hX₀ := zero_lt_one.trans hX
  have hx := Real.log_pos hX
  have hr : 0 ≤ b * Real.log Q / Real.log X :=
    div_nonneg
      (mul_nonneg ((by norm_num only : (0 : ℝ) ≤ 3 / 4).trans (cgl_upper_cutoff_ge hσ₀))
        (Real.log_pos hQ).le)
      hx.le
  have hlogu := Real.log_le_log hX₀ hu
  rw [Real.log_rpow hQ₀] at hlogu
  let r := b * Real.log Q / Real.log X
  let k := ⌈r⌉₊
  have hku : (k : ℝ) * Real.log X ≤ (41 / 40) * Real.log Q := by
    calc
      _ ≤ (r + 1) * Real.log X := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hr).le hx.le
      _ = b * Real.log Q + Real.log X := by
        rw [add_mul, one_mul, show r * Real.log X = b * Real.log Q from div_mul_cancel₀ _ hx.ne']
      _ ≤ _ := by linarith only [hlogu]
  apply (Real.log_le_log_iff (pow_pos hX₀ k) (Real.rpow_pos_of_pos hQ₀ _)).mp
  simpa only [Real.log_rpow hQ₀, ← Real.rpow_natCast X k, Real.log_rpow hX₀] using hku

/-- A bounded integer power fits the hybrid mean-square length window with
the additional density exponent `γ` in both length terms. -/
abbrev CGLRelaxedPowerFits (w ε γ Q N σ : ℝ) : Prop :=
  ∃ k : ℕ,
    0 < k ∧
      k ≤ max 2 ⌈1 / (ε / 16)⌉₊ ∧
      Q ^ cglRelaxedCutoff w γ σ ≤ N ^ k ∧ N ^ k ≤ Q ^ cglRelaxedUpper w γ σ

/-- Prefixes admitting any bounded power in the mean-square interval have
an unconditional count. This includes powers larger than two. -/
private theorem cgl_prefix_of_mean_square_power {lo hi w ε γ : ℝ} {prim : Prop}
    {support : ℕ → Finset ℕ} (hsupport : ∀ N, support N ⊆ Finset.Ioc 0 N) (hlo : 7 / 10 ≤ lo)
    (hhi : hi ≤ 1) (hw₁ : w ≤ 7 / 3) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hγ₀ : 0 ≤ γ) (hγ : γ ≤ ε / 64) :
    CGLPrefixWindow lo hi w ε (fun _ ↦ ε / 16) (fun _ ↦ 1 / 2 + ε / 32) (CGLRelaxedPowerFits w ε γ)
      support prim := by
  refine
    cgl_prefix_of_power_window (η := ε / 16) hsupport (cgl_loss_sixteenth_pos hε)
      (by linarith only [hε₁]) hε (fun _ _ ↦ le_rfl) (fun _ _ ↦ by linarith only [hε₁]) ?_
      (cgl_energy_of_mean_square_window hε hε₁ hγ₀ hγ hlo hhi hw₁)
  intro Q X σ hQ _ _ _ hfits
  obtain ⟨k, hk, hcap, hl, hu⟩ := hfits
  exact
    ⟨k, hk, hcap, hl, hu,
      hu.trans
        (Real.rpow_le_rpow_of_exponent_le hQ.le ((min_le_left _ _).trans (by norm_num only)))⟩

/-- The hybrid mean square and a count restricted to uncovered prefix
lengths together supply the full prefix count on the specified band. -/
private theorem cgl_prefix_of_relaxed_gap {lo hi w ε γ : ℝ} {prim : Prop} {support : ℕ → Finset ℕ}
    (hsupport : ∀ N, support N ⊆ Finset.Ioc 0 N) (hlo : 7 / 10 ≤ lo) (hhi : hi ≤ 1)
    (hw₁ : w ≤ 7 / 3) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hγ₀ : 0 ≤ γ) (hγ : γ ≤ ε / 64)
    (hshort :
      CGLPrefixWindow lo hi w ε (fun _ ↦ ε / 16) (fun _ ↦ 1 / 2 + ε / 32)
        (fun Q N σ ↦ ¬CGLRelaxedPowerFits w ε γ Q N σ) support prim) :
    CGLPrefixWindow lo hi w ε (fun _ ↦ ε / 16) (fun _ ↦ 1 / 2 + ε / 32) (fun _ _ _ ↦ True) support
      prim := by
  intro A hA
  obtain ⟨C, hC, hshort'⟩ := hshort A hA
  obtain ⟨D, hD, hlong⟩ := cgl_prefix_of_mean_square_power hsupport hlo hhi hw₁ hε hε₁ hγ₀ hγ A hA
  refine ⟨max C D, hC.trans (le_max_left _ _), ?_⟩
  intro q N inst I hI T σ hT hQ hs hlσ huσ hl hu _ H hprim hH hsep a ha f hf
  by_cases hb : CGLRelaxedPowerFits w ε γ ((q : ℝ) * T) N σ
  · exact
      (hlong I hI hT hQ hs hlσ huσ hl hu hb H hprim hH hsep a ha f hf).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg (zero_lt_one.trans hQ).le _))
  · exact
      (hshort' I hI hT hQ hs hlσ huσ hl hu hb H hprim hH hsep a ha f hf).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (zero_lt_one.trans hQ).le _))

/-- The hybrid mean square and a count restricted to uncovered prefix
lengths together supply the full prefix count on the specified band. -/
private theorem cgl_prefix_of_uncovered {lo hi w ε : ℝ} {support : ℕ → Finset ℕ}
    (hsupport : ∀ N, support N ⊆ Finset.Ioc 0 N) (hlo : 7 / 10 ≤ lo) (hhi : hi ≤ 1)
    (hw₁ : w ≤ 7 / 3) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hshort :
      CGLPrefixWindow lo hi w ε (fun _ ↦ ε / 16) (fun _ ↦ 1 / 2 + ε / 32)
        (fun Q N σ ↦ ¬CGLMeanSquarePowerFits w ε Q N σ) support) :
    CGLPrefixWindow lo hi w ε (fun _ ↦ ε / 16) (fun _ ↦ 1 / 2 + ε / 32) (fun _ _ _ ↦ True)
      support := by
  apply cgl_prefix_of_relaxed_gap hsupport hlo hhi hw₁ hε hε₁ le_rfl (by linarith only [hε])
  intro A hA
  obtain ⟨C, hC, hc⟩ := hshort A hA
  refine ⟨C, hC, ?_⟩
  intro q N inst I hI T σ hT hQ hs hσ₀ hσ₁ hl hu hno
  apply hc I hI hT hQ hs hσ₀ hσ₁ hl hu
  rintro ⟨k, hk, hcap, hkl, hku⟩
  apply hno
  refine ⟨k, hk, hcap, ?_, hku.trans (Real.rpow_le_rpow_of_exponent_le hQ.le ?_)⟩
  · simpa only [cglRelaxedCutoff, cglMeanSquareCutoff, sub_zero] using hkl
  · refine le_min (by linarith only [hw₁]) ?_
    by_cases hσ : σ < 1
    · rw [ite_eq_left hσ, zero_div, add_zero]
    · rw [ite_eq_right hσ]
      linarith only [hw₁]

/-- The two possible gaps between consecutive amplified mean-square windows
on the lower band, in terms of the logarithm of the unpowered length. -/
abbrev CGLLowerLengthGap (Q N σ : ℝ) : Prop :=
  let a := Real.log N / Real.log Q
  let b := cglMeanSquareCutoff (30 / 13) σ
  a ∈ Set.Ioo (5 / 13) (b / 2) ∨ a ∈ Set.Ioo (15 / 52) (b / 3)

/-- The lower-band prefix input only needs the gaps between powers two
and three and between powers three and four. -/
abbrev CGLLowerGapPrefix (ε : ℝ) : Prop :=
  CGLPrefixWindow (7 / 10) (4 / 5) (30 / 13) ε (fun _ ↦ ε / 16) (fun _ ↦ 1 / 2 + ε / 32)
    CGLLowerLengthGap

/-- A fixed-support count only in the two lower-band length gaps. -/
abbrev CGLLowerGapFixed (ε : ℝ) : Prop :=
  CGLFixedWindow (7 / 10) (4 / 5) (30 / 13) ε (fun _ ↦ ε / 16) (fun _ ↦ 1 / 2 + ε / 32)
    CGLLowerLengthGap

/-- The lower-band fixed count on the half-open dyadic interval
and to the two gaps between its mean-square windows. -/
abbrev CGLLowerDetectorFixed (ε : ℝ) : Prop :=
  CGLFixedWindow (7 / 10) (4 / 5) (30 / 13) ε (fun _ ↦ ε / 16) (fun _ ↦ 1 / 2 + ε / 32)
    CGLLowerLengthGap (fun N ↦ Finset.Ioc (N / 2) N)

/-- The fixed-support count in the two lower gaps supplies the corresponding
prefix estimate, with no coefficient energy hypothesis. -/
theorem cgl_lower_gap_prefix_of_fixed {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hfixed : CGLLowerGapFixed ε) : CGLLowerGapPrefix ε := by
  exact
    cgl_prefix_of_fixed_window hε (fun _ ↦ Finset.Subset.rfl)
      (fun _ _ ↦ (cgl_loss_sixteenth_pos hε).le) (fun _ _ ↦ by linarith only [hε₁]) hfixed

/-- On the lower detector band every length outside the two gaps admits
a bounded integer power in the ordinary hybrid mean-square interval. -/
theorem cgl_lower_gap_of_no_power {Q N σ ε : ℝ} (hQ : 1 < Q) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hσ₀ : 7 / 10 ≤ σ) (hσ₁ : σ ≤ 4 / 5) (hl : Q ^ (ε / 16) ≤ N) (hu : N ≤ Q ^ (1 / 2 + ε / 32))
    (hno : ¬CGLMeanSquarePowerFits (30 / 13) ε Q N σ) : CGLLowerLengthGap Q N σ := by
  let a := Real.log N / Real.log Q
  let b := cglMeanSquareCutoff (30 / 13) σ
  have hQ₀ := zero_lt_one.trans hQ
  have hlogQ := Real.log_pos hQ
  have hN := (Real.one_lt_rpow hQ (cgl_loss_sixteenth_pos hε)).trans_le hl
  have hN₀ := zero_lt_one.trans hN
  have hlogN := Real.log_pos hN
  have ha : 0 < a := div_pos hlogN hlogQ
  have hau : a ≤ 1 / 2 + ε / 32 := by
    apply (div_le_iff₀ hlogQ).mpr
    exact (Real.log_le_log hN₀ hu).trans_eq (Real.log_rpow hQ₀ _)
  have hb : 0 < b :=
    (cgl_mean_square_cutoff_bounds (by norm_num only) (by norm_num only) hσ₀
        (hσ₁.trans (by norm_num only))).1
  have hbu : b ≤ 35 / 39 := by
    refine (div_le_iff₀ (show 0 < 2 * σ - 1 by linarith only [hσ₀])).mpr ?_
    linarith only [hσ₁]
  let r := b * Real.log Q / Real.log N
  let k := ⌈r⌉₊
  have hr : 0 < r := div_pos (mul_pos hb hlogQ) hlogN
  have hk : (k : ℝ) * a < b + a := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hr.le) ha
    have he : r * a = b := by
      dsimp only [r, a]
      rw [← mul_div_assoc, div_mul_cancel₀ _ hlogN.ne', mul_div_cancel_right₀ _ hlogQ.ne']
    rwa [add_mul, one_mul, he] at h
  have hku : 15 / 13 < (k : ℝ) * a := by
    have hpow :=
      lt_of_not_ge
        (fun h ↦
          hno
            ((cgl_mean_square_power_fits_iff hQ hε (by norm_num only) (by norm_num only) hσ₀
                  (hσ₁.trans (by norm_num only)) hl).mpr
              h))
    rw [show (30 / 13 : ℝ) / 2 = 15 / 13 by norm_num only] at hpow
    have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hQ₀ (15 / 13)) hpow
    change Real.log (Q ^ (15 / 13 : ℝ)) < Real.log (N ^ k) at hlog
    rw [Real.log_rpow hQ₀, ← Real.rpow_natCast N k, Real.log_rpow hN₀] at hlog
    change 15 / 13 < (k : ℝ) * (Real.log N / Real.log Q)
    rw [← mul_div_assoc]
    exact (lt_div_iff₀ hlogQ).mpr hlog
  have hk₀ : 2 < k := by
    apply lt_of_not_ge
    intro hk₂
    have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk₂ : (k : ℝ) ≤ 2) ha.le
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h, hku, hau, hε₁]
  have hk₁ : k ≤ 4 := by
    apply le_of_not_gt
    intro hk₅
    have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk₅ : (5 : ℝ) ≤ k) ha.le
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h, hk, hku, hbu]
  have hcases : k = 3 ∨ k = 4 := by
    exact (Nat.eq_or_lt_of_le hk₀).imp Eq.symm (fun h ↦ Nat.le_antisymm hk₁ (Nat.succ_le_of_lt h))
  change a ∈ Set.Ioo (5 / 13) (b / 2) ∨ a ∈ Set.Ioo (15 / 52) (b / 3)
  rcases hcases with h | h
  · rw [h, Nat.cast_ofNat] at hk hku
    exact Or.inl ⟨by linarith only [hku], by linarith only [hk]⟩
  · rw [h, Nat.cast_ofNat] at hk hku
    exact Or.inr ⟨by linarith only [hku], by linarith only [hk]⟩

/-- Within the detector length range the two open gaps are exactly the
lengths for which no integer power fits the ordinary mean-square window. -/
theorem cgl_lower_gap_iff {Q N σ ε : ℝ} (hQ : 1 < Q) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hσ₀ : 7 / 10 ≤ σ)
    (hσ₁ : σ ≤ 4 / 5) (hl : Q ^ (ε / 16) ≤ N) (hu : N ≤ Q ^ (1 / 2 + ε / 32)) :
    ¬CGLMeanSquarePowerFits (30 / 13) ε Q N σ ↔ CGLLowerLengthGap Q N σ := by
  refine ⟨cgl_lower_gap_of_no_power hQ hε hε₁ hσ₀ hσ₁ hl hu, ?_⟩
  intro hgap hfits
  obtain ⟨k, _, _, hkl, hku⟩ := hfits
  let a := Real.log N / Real.log Q
  let b := cglMeanSquareCutoff (30 / 13) σ
  have hQ₀ := zero_lt_one.trans hQ
  have hlogQ := Real.log_pos hQ
  have hN := (Real.one_lt_rpow hQ (cgl_loss_sixteenth_pos hε)).trans_le hl
  have hN₀ := zero_lt_one.trans hN
  have ha : 0 ≤ a := div_nonneg (Real.log_nonneg hN.le) hlogQ.le
  have hlo : b ≤ (k : ℝ) * a := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hQ₀ b) hkl
    rw [← Real.rpow_natCast N k, Real.log_rpow hN₀, Real.log_rpow hQ₀] at h
    change b ≤ (k : ℝ) * (Real.log N / Real.log Q)
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hlogQ).mpr h
  have hhi : (k : ℝ) * a ≤ 15 / 13 := by
    have h := Real.log_le_log (pow_pos hN₀ k) hku
    rw [← Real.rpow_natCast N k, Real.log_rpow hN₀, Real.log_rpow hQ₀,
      show (30 / 13 : ℝ) / 2 = 15 / 13 by norm_num only] at h
    change (k : ℝ) * (Real.log N / Real.log Q) ≤ 15 / 13
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hlogQ).mpr h
  have skip (j : ℕ) (hj : (j : ℝ) * a < b) (hj' : 15 / 13 < ((j : ℝ) + 1) * a) : False := by
    by_cases hkj : k ≤ j
    · exact hj.not_ge (hlo.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkj) ha))
    · have hh : (j : ℝ) + 1 ≤ k := by
        rw [← Nat.cast_succ]
        exact Nat.cast_le.mpr (lt_of_not_ge hkj)
      exact hj'.not_ge ((mul_le_mul_of_nonneg_right hh ha).trans hhi)
  change a ∈ Set.Ioo (5 / 13) (b / 2) ∨ a ∈ Set.Ioo (15 / 52) (b / 3) at hgap
  rcases hgap with h | h
  · apply skip 2 <;> norm_num only [Nat.cast_ofNat] <;> linarith only [h.1, h.2]
  · apply skip 3 <;> norm_num only [Nat.cast_ofNat] <;> linarith only [h.1, h.2]

/-- For smooth moduli, a uniform bound for separated detecting prefixes
gives the class-I Möbius zero count. The normalization and both finite
selection losses fit the prescribed exponent margin. -/
private theorem cgl_smooth_mobius_on_band {η ε lo hi w : ℝ} {prim : Prop} (hη : 0 < η) (hη₁ : η ≤ 1)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hlo : 17 / 30 ≤ lo) (hhi : hi ≤ 1)
    (hprefix :
      CGLPrefixWindow lo hi w ε (fun _ ↦ η) (fun _ ↦ 1 / 2 + ε / 32) (fun _ _ _ ↦ True)
        cglDetectorSupport prim) :
    ∃ Q₀ C : ℝ,
      1 ≤ Q₀ ∧
        0 ≤ C ∧
        ∀ {q : ℕ} [NeZero q],
          1 < q →
            ∀ (S : Finset (DirichletCharacter ℂ q × ℂ × ℕ)) {T σ : ℝ},
              1 ≤ T →
                Q₀ ≤ (q : ℝ) * T →
                (∀ p ∈ q.primeFactors, (p : ℝ) ≤ T) →
                lo ≤ σ →
                σ ≤ hi →
                (prim → ∀ o ∈ S, o.1.IsPrimitive) →
                ∀ {X U : ℕ},
                  1 ≤ X →
                    X ≤ U →
                    ∀ {Y : ℝ},
                      6 ≤ Y →
                        8 * Y * Real.log Y ≤ U →
                        ((q : ℝ) * T) ^ η ≤ X →
                        (U : ℝ) ≤ ((q : ℝ) * T) ^ (1 / 2 + ε / 64) →
                        (∀ o ∈ S,
                          o.1 ≠ 1 ∧
                            σ ≤ o.2.1.re ∧
                            o.2.1.re ≤ 1 ∧
                            |o.2.1.im| + 1 / 2 ≤ T ∧
                            o.1.completedLFunction o.2.1 = 0 ∧
                            o.2.2 < analyticOrderNatAt o.1.completedLFunction o.2.1) →
                        (∀ o ∈ S, ‖∑' n, cglMobiusTerm o.1 X Y o.2.1 n‖ ≤ 1 / 4) →
                        (S.card : ℝ) ≤ C * ((q : ℝ) * T) ^ (w * (1 - σ) + ε) := by
  let β := η * ε / 128
  have hβ : 0 < β := div_pos (mul_pos hη hε) (by norm_num only)
  have hβε : β ≤ ε / 64 := by
    dsimp only [β]
    nlinarith only [mul_le_mul_of_nonneg_right hη₁ hε.le, hε.le]
  have hβη : β ≤ η / 2 := by
    dsimp only [β]
    nlinarith only [mul_le_mul_of_nonneg_left hε₁ hη.le, hη.le]
  let G : ℝ := (2 + 1 / Real.log 2) * (1 + 1 / (β / 2))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num only)
  have hlog : 0 ≤ 2 + 1 / Real.log 2 := add_nonneg zero_le_two (one_div_nonneg.mpr hlog2.le)
  have hG : 0 ≤ G := mul_nonneg hlog (add_nonneg zero_le_one (one_div_nonneg.mpr (half_pos hβ).le))
  let B := max 2 (18 * G)
  have hB : 1 ≤ B := one_le_two.trans (le_max_left _ _)
  let Q₀ := B ^ (1 / β)
  have hQ₀ : 1 ≤ Q₀ := Real.one_le_rpow hB (one_div_nonneg.mpr hβ.le)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / β)
  have hm₀ : 0 < m := Nat.cast_pos.mp ((one_div_pos.mpr hβ).trans hm)
  have hmβ : 1 / (m : ℝ) ≤ β :=
    (div_le_iff₀ (Nat.cast_pos.mpr hm₀)).mpr
      (by
        rw [mul_comm]; exact (div_le_iff₀ hβ).mp hm.le)
  let A := (NumberTheory.Heilbronn.divisorPowerBoundConstant m : ℝ) ^ (1 / (m : ℝ))
  have hA : 0 ≤ A := Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨C, hC, hcount⟩ := hprefix A hA
  obtain ⟨M, hM, hcap⟩ := ingham_bin_cap_power (ε / 4) (div_pos hε (by norm_num only))
  refine
    ⟨Q₀, 6 * M * G * C, hQ₀, mul_nonneg (mul_nonneg (mul_nonneg (by norm_num only) hM) hG) hC, ?_⟩
  intro q _ hq S T σ hT hQ hs hσ hσ' hprim X U hX hXU Y hY hU hl hu hS hsmall
  let Q := (q : ℝ) * T
  let R := Q ^ β
  have hQ₁ : 1 < Q :=
    (Nat.one_lt_cast.mpr hq).trans_le (le_mul_of_one_le_right (Nat.cast_nonneg _) hT)
  have hR : 0 < R := Real.rpow_pos_of_pos (zero_lt_one.trans hQ₁) _
  have hBR : B ≤ R := by
    have he : Q₀ ^ β = B := by
      dsimp only [Q₀]
      rw [← Real.rpow_mul (zero_le_one.trans hB), one_div_mul_cancel hβ.ne', Real.rpow_one]
    exact he ▸ Real.rpow_le_rpow (zero_le_one.trans hQ₀) hQ hβ.le
  have hR₁ : 1 ≤ R := hB.trans hBR
  have hUQ : (U : ℝ) ≤ Q :=
    hu.trans
      (by
        rw [← Real.rpow_one Q]
        exact Real.rpow_le_rpow_of_exponent_le hQ₁.le (by linarith only [hε₁]))
  have hlog : (Nat.log 2 U + 1 : ℕ) ≤ G * R := by
    have hU₀ : 0 < U := Nat.zero_lt_one.trans_le (hX.trans hXU)
    have hlog' := ingham_log_depth_le hU₀ (le_refl (U : ℝ))
    have hpow : (U : ℝ) ≤ Q ^ (2 : ℝ) :=
      hUQ.trans
        (by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le hQ₁.le (by norm_num only : (1 : ℝ) ≤ 2))
    have hL := log_sampling_loss_le (Nat.one_le_cast.mpr hU₀) hpow (half_pos hβ)
    rw [← Real.rpow_mul (zero_le_one.trans hQ₁.le), show (2 : ℝ) * (β / 2) = β by ring] at hL
    have he := mul_le_mul_of_nonneg_left hL hlog
    push_cast
    refine
      (by linarith only : (Nat.log 2 U : ℝ) + 1 ≤ (Nat.log 2 U : ℝ) + 2).trans
        (hlog'.trans
          (he.trans_eq
            (by
              dsimp only [G, R]; ring)))
  have hlen : 2 * (U : ℝ) ≤ Q ^ (1 / 2 + ε / 32) := by
    have h₂ :=
      (le_max_left (2 : ℝ) (18 * G)).trans (hBR.trans (Real.rpow_le_rpow_of_exponent_le hQ₁.le hβε))
    calc
      _ ≤ Q ^ (ε / 64) * Q ^ (1 / 2 + ε / 64) :=
        mul_le_mul h₂ hu (Nat.cast_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hQ₁.le) _)
      _ = _ := by
        rw [← Real.rpow_add (zero_lt_one.trans hQ₁)]; congr 1; ring
  have hcoeff (n : ℕ) (hn : n ∈ Finset.Ioc X U) :
    ‖cglMobiusCoeff X n * (Real.exp (-(n : ℝ) / Y) : ℂ)‖ ≤ A * R := by
    have hp := Finset.mem_Ioc.mp hn
    refine
      (cgl_mobius_coeff_smoothed_le X ((Nat.zero_lt_one.trans_le hX).trans hp.1) hp.2 hm₀
            (by linarith only [hY])).trans
        ?_
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact
      mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow (Nat.cast_nonneg _) hUQ (one_div_nonneg.mpr (Nat.cast_nonneg _))).trans
          (Real.rpow_le_rpow_of_exponent_le hQ₁.le hmβ))
        hA
  have hbudget (j : ℕ) (_hj : j ∈ Finset.range (Nat.log 2 U + 1)) (hj : X < 2 ^ (j + 1)) :
    ((2 ^ (j + 1) : ℕ) : ℝ) ^ (σ - ε / 16) ≤
      ((2 ^ j : ℕ) : ℝ) ^ σ / (9 * (Nat.log 2 U + 1 : ℕ) * R) := by
    have h₂ :=
      (le_max_left (2 : ℝ) (18 * G)).trans (hBR.trans (Real.rpow_le_rpow_of_exponent_le hQ₁.le hβη))
    apply ingham_mobius_prefix_budget hQ₁ (hσ'.trans hhi) hε hl hj h₂ hlog hR
    have hG' : 18 * G ≤ R ^ 2 :=
      ((le_max_right (2 : ℝ) (18 * G)).trans hBR).trans
        (by simpa only [pow_one] using pow_le_pow_right₀ hR₁ (by decide : 1 ≤ 2))
    calc
      _ = (18 * G) * (R * R) := by ring
      _ ≤ R ^ 2 * (R * R) := mul_le_mul_of_nonneg_right hG' (mul_nonneg hR.le hR.le)
      _ = _ := by
        dsimp only [R]
        rw [sq, ← Real.rpow_add (zero_lt_one.trans hQ₁), ← Real.rpow_add (zero_lt_one.trans hQ₁)]
        congr 1
        dsimp only [β]
        ring
  obtain ⟨J, F, hJ, hcard, hdet⟩ :=
    cgl_mobius_blocks S (show 0 ≤ σ by linarith only [hσ, hlo]) hX hXU hY hU hR hl hlen hcoeff
      hbudget (fun o ho ↦ (hS o ho).2.1) hsmall
  let K := ⌈3 * Real.log (18 * (q : ℝ) * T) / Real.log (30 / 29)⌉₊
  have hlocal (χ : DirichletCharacter ℂ q) (j : ℤ) :
    (by classical exact (S.filter (fun o ↦ o.1 = χ ∧ ⌊o.2.1.im⌋ = j)).card ≤ K) :=
    ingham_zero_bin_card hq S hT (hlo.trans hσ) (hσ'.trans hhi) hS χ j
  have hb :=
    cgl_count_by_block S J F Prod.fst (fun o ↦ o.2.1.im) hprim hJ (fun o ho ↦ (hS o ho).2.2.2.1) K
      hlocal hdet
      (fun I hi hl' hu' H hp ht hsep a ha f hf ↦
        hcount I hi hT hQ₁ hs hσ hσ' hl' hu' trivial H hp ht hsep a ha f hf)
  have hJ' : (J.card : ℝ) ≤ (3 * G) * Q ^ (ε / 4) := by
    have hJ₀ : (J.card : ℝ) ≤ (3 * G) * R :=
      (hcard.trans (mul_le_mul_of_nonneg_left hlog zero_le_three)).trans_eq (by ring)
    refine hJ₀.trans ?_
    exact
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hQ₁.le (by linarith only [hβε, hε]))
        (mul_nonneg zero_le_three hG)
  have hK : (K : ℝ) ≤ M * Q ^ (ε / 4) := hcap (Nat.one_le_cast.mpr hq.le) hT
  refine
    hb.trans
      ((mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hK zero_le_two) hJ' (Nat.cast_nonneg _)
              (mul_nonneg zero_le_two
                (mul_nonneg hM (Real.rpow_nonneg (zero_lt_one.trans hQ₁).le _))))
            (mul_nonneg hC (Real.rpow_nonneg (zero_lt_one.trans hQ₁).le _))).trans_eq
        ?_)
  calc
    _ = 6 * M * G * C * (Q ^ (ε / 4) * (Q ^ (ε / 4) * Q ^ (w * (1 - σ) + ε / 2))) := by ring
    _ = _ := by
      rw [← Real.rpow_add (zero_lt_one.trans hQ₁), ← Real.rpow_add (zero_lt_one.trans hQ₁)]
      congr 2
      ring

/-- For smooth moduli, a uniform bound for separated detecting prefixes
gives the class-I Möbius zero count. The normalization and both finite
selection losses fit the prescribed exponent margin. -/
theorem cgl_smooth_mobius_class_one {η ε : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hprefix : CGLSmoothPrefixBound η ε) :
    ∃ Q₀ C : ℝ,
      1 ≤ Q₀ ∧
        0 ≤ C ∧
        ∀ {q : ℕ} [NeZero q],
          1 < q →
            ∀ (S : Finset (DirichletCharacter ℂ q × ℂ × ℕ)) {T σ : ℝ},
              1 ≤ T →
                Q₀ ≤ (q : ℝ) * T →
                (∀ p ∈ q.primeFactors, (p : ℝ) ≤ T) →
                7 / 10 ≤ σ →
                σ ≤ 4 / 5 →
                ∀ {X U : ℕ},
                  1 ≤ X →
                    X ≤ U →
                    ∀ {Y : ℝ},
                      6 ≤ Y →
                        8 * Y * Real.log Y ≤ U →
                        ((q : ℝ) * T) ^ η ≤ X →
                        (U : ℝ) ≤ ((q : ℝ) * T) ^ (1 / 2 + ε / 64) →
                        (∀ o ∈ S,
                          o.1 ≠ 1 ∧
                            σ ≤ o.2.1.re ∧
                            o.2.1.re ≤ 1 ∧
                            |o.2.1.im| + 1 / 2 ≤ T ∧
                            o.1.completedLFunction o.2.1 = 0 ∧
                            o.2.2 < analyticOrderNatAt o.1.completedLFunction o.2.1) →
                        (∀ o ∈ S, ‖∑' n, cglMobiusTerm o.1 X Y o.2.1 n‖ ≤ 1 / 4) →
                        (S.card : ℝ) ≤ C * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε) := by
  obtain ⟨Q₀, C, hQ₀, hC, hcount⟩ :=
    cgl_smooth_mobius_on_band hη hη₁ hε hε₁ (by norm_num only) (by norm_num only)
      (cgl_prefix_restrict_support cglDetectorSupport_subset hprefix)
  refine ⟨Q₀, C, hQ₀, hC, ?_⟩
  intro q inst hq S T σ hT hQ hs hlo hhi
  exact hcount hq S hT hQ hs hlo hhi (fun h ↦ h.elim)

/-- The compact upper-band detector only uses coefficients in its dyadic support. -/
private theorem cgl_upper_class_one_of_full_prefix {δ ε : ℝ} {prim : Prop} (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hε₁ : ε ≤ 1 / 5)
    (hprefix :
      CGLPrefixWindow (4 / 5) (1 - δ) (41 / 20) ε (fun _ ↦ ε / 16) (fun _ ↦ 1 / 2 + ε / 32)
        (fun _ _ _ ↦ True) cglDetectorSupport prim) :
    ∃ Q₀ C : ℝ, 1 ≤ Q₀ ∧ 0 ≤ C ∧ CGLUpperClassOne δ ε Q₀ C := by
  have hη : 0 < ε / 16 := cgl_loss_sixteenth_pos hε
  obtain ⟨Q₀, C, hQ₀, hC, hcount⟩ :=
    cgl_smooth_mobius_on_band hη (by linarith only [hε₁]) hε (by linarith only [hε₁])
      (by norm_num only) (sub_le_self _ hδ) hprefix
  refine ⟨Q₀, C, hQ₀, hC, ?_⟩
  intro q inst hq S T σ hT hQ hs hlo hhi hp X U hX hXU Q Y hY hU hl _ hu hS hleft
  refine hcount hq S hT hQ hs hlo hhi (fun _ ↦ hp) hX hXU hY hU hl hu hS ?_
  intro o ho
  have hz := hS o ho
  exact
    cgl_mobius_small_of_critical_line hq o.1 hz.1 X (by linarith only [hY]) hz.2.2.2.2.1
      (by linarith only [hlo, hz.2.1]) hz.2.2.1 (hleft o ho)

/-- The compact upper-band detector only uses coefficients in its dyadic support. -/
private theorem cgl_upper_class_one_on_detector {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hε₁ : ε ≤ 1 / 5)
    (hshort :
      CGLPrefixWindow (4 / 5) (1 - δ) (41 / 20) ε (fun _ ↦ ε / 16) (fun _ ↦ 1 / 2 + ε / 32)
        (fun Q N σ ↦ ¬CGLUpperPowerFits ε Q N σ) cglDetectorSupport) :
    ∃ Q₀ C : ℝ, 1 ≤ Q₀ ∧ 0 ≤ C ∧ CGLUpperClassOne δ ε Q₀ C := by
  apply cgl_upper_class_one_of_full_prefix hδ hε hε₁
  exact
    cgl_prefix_of_uncovered cglDetectorSupport_subset (by norm_num only : (7 : ℝ) / 10 ≤ 4 / 5)
      (sub_le_self _ hδ) (by norm_num only) hε (by linarith only [hε₁]) hshort

/-- The upper-band count for primitive characters on the half-open dyadic support, restricted to
lengths for which no bounded power fits after spending the unused exponent
`ε / 64` on both length constraints of the mean-square window. -/
abbrev CGLUpperRelaxedFixed (δ ε : ℝ) : Prop :=
  CGLFixedWindow (4 / 5) (1 - δ) (41 / 20) ε (fun _ ↦ ε / 16) (fun _ ↦ 1 / 2 + ε / 32)
    (fun Q N σ ↦ ¬CGLRelaxedPowerFits (41 / 20) ε (ε / 64) Q N σ) (fun N ↦ Finset.Ioc (N / 2) N)
    True

/-- The widened mean-square window and the remaining fixed detector count
supply the upper class-I estimate used in the AGP divisor ledger. -/
theorem cgl_upper_class_one_of_relaxed_fixed {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 5)
    (hfixed : CGLUpperRelaxedFixed δ ε) :
    ∃ Q₀ C : ℝ, 1 ≤ Q₀ ∧ 0 ≤ C ∧ CGLUpperClassOne δ ε Q₀ C := by
  apply cgl_upper_class_one_of_full_prefix (prim := True) hδ hε hε₁
  apply
    cgl_prefix_of_relaxed_gap cglDetectorSupport_subset (by norm_num only : (7 : ℝ) / 10 ≤ 4 / 5)
      (sub_le_self _ hδ) (by norm_num only : (41 : ℝ) / 20 ≤ 7 / 3) hε (by linarith only [hε₁])
      (div_nonneg hε.le (by norm_num only)) le_rfl
  exact
    cgl_prefix_of_fixed_window hε cglDetectorSupport_subset
      (fun _ _ ↦ (cgl_loss_sixteenth_pos hε).le) (fun _ _ ↦ by linarith only [hε₁])
      (cgl_detector_fixed_of_half_open (by norm_num only) (sub_le_self _ hδ) (by norm_num only) hε
        (by linarith only [hε₁]) (cgl_loss_sixteenth_pos hε) hfixed)

/-- The upper-band class-I estimate only requires a prefix count where no
integer power can reach the mean-square window. -/
theorem cgl_upper_class_one_of_uncovered {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 5)
    (hshort : CGLUpperUncoveredPrefix δ ε) :
    ∃ Q₀ C : ℝ, 1 ≤ Q₀ ∧ 0 ≤ C ∧ CGLUpperClassOne δ ε Q₀ C := by
  exact
    cgl_upper_class_one_on_detector hδ hε hε₁
      (cgl_prefix_restrict_support cglDetectorSupport_subset hshort)

/-- Fixed polynomials on the actual upper detector supports suffice for
class I. Signed blocks supply the varying endpoints without enlarging
the support, and mean square supplies lengths outside the uncovered set. -/
theorem cgl_upper_class_one_of_detector_fixed {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 5)
    (hfixed : CGLUpperDetectorFixed δ ε) :
    ∃ Q₀ C : ℝ, 1 ≤ Q₀ ∧ 0 ≤ C ∧ CGLUpperClassOne δ ε Q₀ C := by
  apply cgl_upper_class_one_on_detector hδ hε hε₁
  exact
    cgl_prefix_of_fixed_window hε cglDetectorSupport_subset
      (fun _ _ ↦ (cgl_loss_sixteenth_pos hε).le) (fun _ _ ↦ by linarith only [hε₁])
      (cgl_detector_fixed_of_half_open (by norm_num only) (sub_le_self _ hδ) (by norm_num only) hε
        (by linarith only [hε₁]) (cgl_loss_sixteenth_pos hε) hfixed)

/-- A short-prefix estimate suffices because longer prefixes have an
admissible square in the mean-square window. -/
theorem cgl_upper_class_one_of_short_prefix {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 5)
    (hshort : CGLUpperShortPrefix δ ε) :
    ∃ Q₀ C : ℝ, 1 ≤ Q₀ ∧ 0 ≤ C ∧ CGLUpperClassOne δ ε Q₀ C := by
  apply cgl_upper_class_one_of_uncovered hδ hε hε₁
  intro A hA
  obtain ⟨C, hC, hcount⟩ := hshort A hA
  refine ⟨C, hC, ?_⟩
  intro q N inst I hI T σ hT hQ hs hlo hhi hl hu hno H hprim hH hsep a ha f hf
  have hb := lt_of_not_ge (fun h ↦ hno (cgl_upper_square_fits hQ hε₁ h hu))
  exact hcount I hI hT hQ hs hlo hhi hl hb.le trivial H hprim hH hsep a ha f hf

/-- The smooth lower-strip indexed count uses only the dyadic detector support. -/
private theorem cgl_smooth_strip_on_detector {ε : ℝ} {prim : Prop} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hprefix :
      CGLPrefixWindow (7 / 10) (4 / 5) (30 / 13) ε (fun _ ↦ ε / 16) (fun _ ↦ 1 / 2 + ε / 32)
        (fun _ _ _ ↦ True) cglDetectorSupport prim) :
    ∃ Q₀ C : ℝ,
      1 ≤ Q₀ ∧
        0 ≤ C ∧
        ∀ {q : ℕ} [NeZero q],
          1 < q →
            ∀ (S : Finset (DirichletCharacter ℂ q × ℂ × ℕ)) {T σ : ℝ},
              1 ≤ T →
                Q₀ ≤ (q : ℝ) * T →
                (∀ p ∈ q.primeFactors, (p : ℝ) ≤ T) →
                7 / 10 ≤ σ →
                σ ≤ 4 / 5 →
                (prim → ∀ o ∈ S, o.1.IsPrimitive) →
                (∀ o ∈ S,
                  o.1 ≠ 1 ∧
                    σ ≤ o.2.1.re ∧
                    o.2.1.re ≤ 1 ∧
                    |o.2.1.im| + 1 / 2 ≤ T ∧
                    o.1.completedLFunction o.2.1 = 0 ∧
                    o.2.2 < analyticOrderNatAt o.1.completedLFunction o.2.1) →
                (S.card : ℝ) ≤ C * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε) := by
  have hη : 0 < ε / 16 := by linarith only [hε]
  obtain ⟨Q₁, C₁, hQ₁, hC₁, hcount⟩ :=
    cgl_smooth_mobius_on_band hη (show ε / 16 ≤ 1 by linarith only [hε₁]) hε hε₁ (by norm_num only)
      (by norm_num only) hprefix
  refine
    cgl_smooth_band_of_class_one hε hε₁ (by norm_num only) (by norm_num only) (by norm_num only) hQ₁
      hC₁ ?_
  intro q inst hq S T σ hT hQ hs hlo hhi hp X U hX hXU Q Y hY hU hl _ hu hS hleft
  refine hcount hq S hT hQ hs hlo hhi hp hX hXU hY hU hl hu hS ?_
  intro o ho
  have hz := hS o ho
  exact
    cgl_mobius_small_of_critical_line hq o.1 hz.1 X (by linarith only [hY]) hz.2.2.2.2.1
      (by linarith only [hlo, hz.2.1]) hz.2.2.1 (hleft o ho)

/-- The smooth-strip indexed density follows from the separated-prefix
estimate. The contour shift and dyadic detector supply class I, while
the proven critical-line fourth moment supplies class II. -/
theorem cgl_smooth_strip_of_prefix_bound {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hprefix : CGLSmoothPrefixBound (ε / 16) ε) :
    ∃ Q₀ C : ℝ,
      1 ≤ Q₀ ∧
        0 ≤ C ∧
        ∀ {q : ℕ} [NeZero q],
          1 < q →
            ∀ (S : Finset (DirichletCharacter ℂ q × ℂ × ℕ)) {T σ : ℝ},
              1 ≤ T →
                Q₀ ≤ (q : ℝ) * T →
                (∀ p ∈ q.primeFactors, (p : ℝ) ≤ T) →
                7 / 10 ≤ σ →
                σ ≤ 4 / 5 →
                (∀ o ∈ S,
                  o.1 ≠ 1 ∧
                    σ ≤ o.2.1.re ∧
                    o.2.1.re ≤ 1 ∧
                    |o.2.1.im| + 1 / 2 ≤ T ∧
                    o.1.completedLFunction o.2.1 = 0 ∧
                    o.2.2 < analyticOrderNatAt o.1.completedLFunction o.2.1) →
                (S.card : ℝ) ≤ C * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε) := by
  obtain ⟨Q₀, C, hQ₀, hC, hcount⟩ :=
    cgl_smooth_strip_on_detector hε hε₁
      (cgl_prefix_restrict_support cglDetectorSupport_subset hprefix)
  refine ⟨Q₀, C, hQ₀, hC, ?_⟩
  intro q inst hq S T σ hT hQ hs hlo hhi
  exact hcount hq S hT hQ hs hlo hhi (fun h ↦ h.elim)

/-- Sum the smooth lower-band rectangle counts using only dyadic detector supports. -/
private theorem cgl_smooth_ledger_on_detector {ε : ℝ} {prim : Prop} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hprefix :
      CGLPrefixWindow (7 / 10) (4 / 5) (30 / 13) (ε / 2) (fun _ ↦ ε / 2 / 16)
        (fun _ ↦ 1 / 2 + ε / 2 / 32) (fun _ _ _ ↦ True) cglDetectorSupport prim) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {R q J : ℕ},
          0 < q →
            1 ≤ J →
            ∀ {σ : ℝ},
              (∀ p ∈ q.primeFactors, p ≤ J) →
                7 / 10 ≤ σ →
                σ ≤ 4 / 5 →
                (((occurrenceLedger R σ J).filter (fun o ↦ o.1.val + 1 ∣ q)).card : ℝ) ≤
                  C * ((q : ℝ) * J) ^ ((30 / 13) * (1 - σ) + ε) := by
  have hη : 0 < ε / 2 := by linarith only [hε]
  have hη₁ : ε / 2 ≤ 1 := by linarith only [hε₁]
  obtain ⟨Q₀, A, hQ₀, hA, hcount⟩ := cgl_smooth_strip_on_detector hη hη₁ hprefix
  obtain ⟨K, hK, hrect⟩ :=
    cgl_rectangle_of_indexed (smooth := True) (w := 30 / 13) hη₁ le_rfl hQ₀ hA
      (by norm_num only : (17 / 30 : ℝ) ≤ 7 / 10) (by norm_num only : (4 / 5 : ℝ) ≤ 1)
      (by
        intro q inst hq S T σ hT hQ hs hlo hhi hp hz
        exact hcount hq S hT hQ (hs trivial) hlo hhi (fun _ ↦ hp) hz)
  obtain ⟨C, hC, h⟩ :=
    cgl_divisor_ledger_of_rectangles (w := 30 / 13) hε (by norm_num only) hK
      (by norm_num only : (4 / 5 : ℝ) ≤ 1) hrect
  refine ⟨C, hC, ?_⟩
  intro R q J hq hJ σ hs hlo hhi
  exact h hq hJ (fun _ ↦ hs) hlo hhi

/-- For a height-smooth modulus, summing the primitive rectangle estimates
over its divisors transfers the single prefix input to the full AGP
divisor ledger on the band from 0.7 to 0.8. -/
theorem cgl_smooth_ledger_of_prefix_bound {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hprefix : CGLSmoothPrefixBound (ε / 2 / 16) (ε / 2)) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {R q J : ℕ},
          0 < q →
            1 ≤ J →
            ∀ {σ : ℝ},
              (∀ p ∈ q.primeFactors, p ≤ J) →
                7 / 10 ≤ σ →
                σ ≤ 4 / 5 →
                (((occurrenceLedger R σ J).filter (fun o ↦ o.1.val + 1 ∣ q)).card : ℝ) ≤
                  C * ((q : ℝ) * J) ^ ((30 / 13) * (1 - σ) + ε) := by
  exact
    cgl_smooth_ledger_on_detector hε hε₁
      (cgl_prefix_restrict_support cglDetectorSupport_subset hprefix)

/-- Supply the AGP lower residual from a prefix count on the detector support. -/
private theorem cgl_supply_agp_lower_on_detector {prim : Prop}
    (hprefix :
      CGLPrefixWindow (7 / 10) (4 / 5) (30 / 13) ((1 / 100000000 : ℝ) / 2)
        (fun _ ↦ (1 / 100000000 : ℝ) / 2 / 16) (fun _ ↦ 1 / 2 + (1 / 100000000 : ℝ) / 2 / 32)
        (fun _ _ _ ↦ True) cglDetectorSupport prim) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {q H : ℕ}, 1 < q → AGP.SmoothLowerDensityBeyond K H q := by
  let ε : ℝ := 1 / 100000000
  have hε : 0 < ε := by
    dsimp only [ε]; norm_num only
  have hε₁ : ε ≤ 1 := by
    dsimp only [ε]; norm_num only
  obtain ⟨A, hA, hlow⟩ := cgl_divisor_ledger_lower_density hε hε₁
  obtain ⟨B, _, hhigh⟩ := cgl_smooth_ledger_on_detector hε hε₁ hprefix
  refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
  intro q H hq J hJ hH hJp σ hlo hhi _
  have hJ₁ : 1 ≤ J := (by decide : 1 ≤ 2).trans hJ
  have hq₀ : 0 < q := Nat.zero_lt_one.trans hq
  refine
    (Nat.cast_le.mpr
          (Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))).trans
      ?_
  by_cases hσ : σ ≤ 7 / 10
  · exact
      (hlow (R := q) hq₀ hJ₁ (by linarith only [hlo]) hσ).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (cgl_product_rpow_nonneg _ _ _))
  · exact
      (hhigh (R := q) hq₀ hJ₁ hJp (le_of_not_ge hσ) hhi).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (cgl_product_rpow_nonneg _ _ _))

/-- The AGP lower-density residual needs only the uniform smooth-prefix
estimate. The already proved band through 0.7 joins the smooth band
without a separate real-part interval or a prime-log gap assumption. -/
theorem cgl_supply_agp_lower_of_prefix_bound
    (hprefix : CGLSmoothPrefixBound ((1 / 100000000 : ℝ) / 2 / 16) ((1 / 100000000 : ℝ) / 2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {q H : ℕ}, 1 < q → AGP.SmoothLowerDensityBeyond K H q := by
  exact
    cgl_supply_agp_lower_on_detector (cgl_prefix_restrict_support cglDetectorSupport_subset hprefix)

/-- Supply the lower detector gaps with coefficients supported in each dyadic block. -/
private theorem cgl_supply_agp_lower_of_detector_gaps
    (hgap :
      CGLPrefixWindow (7 / 10) (4 / 5) (30 / 13) ((1 / 100000000 : ℝ) / 2)
        (fun _ ↦ (1 / 100000000 : ℝ) / 2 / 16) (fun _ ↦ 1 / 2 + (1 / 100000000 : ℝ) / 2 / 32)
        CGLLowerLengthGap cglDetectorSupport) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {q H : ℕ}, 1 < q → AGP.SmoothLowerDensityBeyond K H q := by
  let ε : ℝ := (1 / 100000000 : ℝ) / 2
  have hε : 0 < ε := by norm_num only [ε]
  have hε₁ : ε ≤ 1 := by norm_num only [ε]
  apply cgl_supply_agp_lower_on_detector
  refine
    cgl_prefix_of_uncovered cglDetectorSupport_subset (le_refl (7 / 10 : ℝ))
      (by norm_num only : (4 : ℝ) / 5 ≤ 1) (by norm_num only) hε hε₁ ?_
  intro A hA
  obtain ⟨C, hC, hcount⟩ := hgap A hA
  refine ⟨C, hC, ?_⟩
  intro q N inst I hI T σ hT hQ hs hlo hhi hl hu hno
  exact hcount I hI hT hQ hs hlo hhi hl hu (cgl_lower_gap_of_no_power hQ hε hε₁ hlo hhi hl hu hno)

/-- The AGP lower-density input only requires a separate prefix estimate in
the two lower-band length gaps. All other lengths use a bounded integer power. -/
theorem cgl_supply_agp_lower_of_gaps (hgap : CGLLowerGapPrefix ((1 / 100000000 : ℝ) / 2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {q H : ℕ}, 1 < q → AGP.SmoothLowerDensityBeyond K H q := by
  exact
    cgl_supply_agp_lower_of_detector_gaps
      (cgl_prefix_restrict_support cglDetectorSupport_subset hgap)

/-- A fixed-support count on the dyadic detector polynomials in the two
lower length gaps supplies the full remaining lower-density input. -/
theorem cgl_supply_agp_lower_of_detector_fixed
    (hfixed : CGLLowerDetectorFixed ((1 / 100000000 : ℝ) / 2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {q H : ℕ}, 1 < q → AGP.SmoothLowerDensityBeyond K H q := by
  apply cgl_supply_agp_lower_of_detector_gaps
  exact
    cgl_prefix_of_fixed_window (by norm_num only) cglDetectorSupport_subset
      (fun _ _ ↦ by norm_num only) (fun _ _ ↦ by norm_num only)
      (cgl_detector_fixed_of_half_open le_rfl (by norm_num only) (by norm_num only)
        (by norm_num only) (by norm_num only) (by norm_num only) hfixed)

/-- The lower-band fixed count for primitive characters after applying the spare mean-square
exponent `ε / 64` to both amplified length constraints. -/
abbrev CGLLowerRelaxedFixed (ε : ℝ) : Prop :=
  CGLFixedWindow (7 / 10) (4 / 5) (30 / 13) ε (fun _ ↦ ε / 16) (fun _ ↦ 1 / 2 + ε / 32)
    (fun Q N σ ↦ ¬CGLRelaxedPowerFits (30 / 13) ε (ε / 64) Q N σ) (fun N ↦ Finset.Ioc (N / 2) N)
    True

/-- Supply the lower AGP residual from fixed detector counts where the widened
mean-square window still has no admissible power. -/
theorem cgl_supply_agp_lower_of_relaxed_fixed
    (hfixed : CGLLowerRelaxedFixed ((1 / 100000000 : ℝ) / 2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {q H : ℕ}, 1 < q → AGP.SmoothLowerDensityBeyond K H q := by
  apply cgl_supply_agp_lower_on_detector (prim := True)
  apply
    cgl_prefix_of_relaxed_gap cglDetectorSupport_subset (le_refl (7 / 10 : ℝ))
      (by norm_num only : (4 : ℝ) / 5 ≤ 1) (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only) le_rfl
  exact
    cgl_prefix_of_fixed_window (by norm_num only) cglDetectorSupport_subset
      (fun _ _ ↦ by norm_num only) (fun _ _ ↦ by norm_num only)
      (cgl_detector_fixed_of_half_open le_rfl (by norm_num only) (by norm_num only)
        (by norm_num only) (by norm_num only) (by norm_num only) hfixed)

/-- The AGP lower-density residual follows from the amplified
energy-normalized large-value estimate. The prefactor from the dyadic
maximal-prefix step is absorbed before the divisor summation. -/
theorem cgl_supply_agp_lower_of_power_energy
    (hpower : CGLSmoothPowerEnergyBound ((1 / 100000000 : ℝ) / 2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {q H : ℕ}, 1 < q → AGP.SmoothLowerDensityBeyond K H q := by
  apply cgl_supply_agp_lower_of_prefix_bound
  exact
    cgl_smooth_prefix_of_power_energy (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only) hpower

/-- The sole large-value input in the AGP lower strip is the
energy-normalized estimate below the amplified mean-square cutoff. -/
theorem cgl_supply_agp_lower_of_short_energy
    (hshort : CGLSmoothShortEnergyBound ((1 / 100000000 : ℝ) / 2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {q H : ℕ}, 1 < q → AGP.SmoothLowerDensityBeyond K H q := by
  exact
    cgl_supply_agp_lower_of_power_energy
      (cgl_smooth_power_energy_of_short (by norm_num only) hshort)

end PseudoPrime.AnalyticNumberTheory.LogFreeDensity
