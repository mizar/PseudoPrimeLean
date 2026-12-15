/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import PseudoPrime.Analysis.ComplexCpowDerivatives
import PseudoPrime.Analysis.MidpointQuadrature
import PseudoPrime.AnalyticNumberTheory.Arithmetic.PrimitiveCharacterLabels
public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.FixedLevelHybrid
public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.FixedLevelZeroDetection
import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.DivisorConductorDensity
public import PseudoPrime.NumberTheory.Heilbronn.DivisorPowerBounds

/-! # Divisor intervals for smooth moduli in zero-density estimates -/

public section

namespace PseudoPrime.AnalyticNumberTheory.LogFreeDensity

/-- If every prime factor of q is at most T, the intervals [d,dT] over its
divisors cover [1,qT]. A maximal divisor below the target can be enlarged by
a prime of the complementary factor unless it already equals q. -/
theorem smooth_divisor_cover {q T : ℕ} (hq : 0 < q) (hs : ∀ p ∈ q.primeFactors, p ≤ T) {x : ℝ}
    (hx : 1 ≤ x) (hmax : x ≤ (q : ℝ) * T) : ∃ d : ℕ, d ∣ q ∧ (d : ℝ) ≤ x ∧ x ≤ (d : ℝ) * T := by
  classical
  let S := q.divisors.filter (fun d : ℕ => (d : ℝ) ≤ x)
  have hone : 1 ∈ S :=
    Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨one_dvd _, hq.ne'⟩, by simpa only [Nat.cast_one] using hx⟩
  obtain ⟨d, hd, hgreat⟩ := S.exists_max_image id ⟨1, hone⟩
  obtain ⟨hdq, hdx⟩ := Finset.mem_filter.mp hd
  have hdiv := (Nat.mem_divisors.mp hdq).1
  refine ⟨d, hdiv, hdx, ?_⟩
  by_cases heq : d = q
  · exact heq ▸ hmax
  obtain ⟨k, hk⟩ := hdiv
  have hk₁ : k ≠ 1 := fun he => heq (by simpa only [he, mul_one] using hk.symm)
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk₁
  have hdp : d * p ∣ q := hk ▸ Nat.mul_dvd_mul_left d hpk
  have hpT := hs p (Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_left p d).trans hdp, hq.ne'⟩)
  by_contra! hbad
  have hmem : d * p ∈ S :=
    Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdp, hq.ne'⟩, by
        rw [Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hpT) (Nat.cast_nonneg d)).trans hbad.le⟩
  have hdpos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdq).1 hq
  exact
    (not_lt_of_ge (hgreat _ hmem))
      (by simpa only [id_eq, mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hdpos)

/-- A divisor near the target logarithm supplies the first three slopes of
CGL (12.6) when the largest prime-factor gap fits the available height margin.
The divisor is at least the square root of the modulus, as required by (12.6). -/
theorem cgl_smooth_divisor_log_cover {q T P : ℕ} (hq : 1 < q) (hT : 0 < T)
    (hs : ∀ p ∈ q.primeFactors, p ≤ P)
    (hgap : Real.log (P : ℝ) + Real.log ((q : ℝ) * T) / 39 ≤ Real.log (T : ℝ)) :
    ∃ d : ℕ,
      d ∣ q ∧
        Real.log (q : ℝ) / 2 ≤ Real.log (d : ℝ) ∧
        Real.log (d : ℝ) / Real.log ((q : ℝ) * T) ≤ 12 / 13 ∧
        37 / 39 ≤
          Real.log (d : ℝ) / Real.log ((q : ℝ) * T) +
            Real.log (T : ℝ) / Real.log ((q : ℝ) * T) := by
  let Q : ℝ := (q : ℝ) * T
  have hQ : 1 < Q :=
    lt_of_lt_of_le (Nat.one_lt_cast.mpr hq)
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr hT))
  have hlog := Real.log_pos hQ
  let x := Q ^ (12 / 13 : ℝ)
  have hx : 1 ≤ x := Real.one_le_rpow hQ.le (by norm_num only)
  have hxl : Real.log x = (12 / 13 : ℝ) * Real.log Q := Real.log_rpow (zero_lt_one.trans hQ) _
  have hqpos : 0 < (q : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans hq)
  have hTpos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hQlog : Real.log Q = Real.log (q : ℝ) + Real.log (T : ℝ) := Real.log_mul hqpos.ne' hTpos.ne'
  by_cases hqx : (q : ℝ) ≤ x
  · refine ⟨q, dvd_refl _, ?_, (div_le_iff₀ hlog).mpr ?_, ?_⟩
    · linarith only [Real.log_nonneg (Nat.one_le_cast.mpr (zero_lt_one.trans hq))]
    · exact (Real.log_le_log (Nat.cast_pos.mpr (zero_lt_one.trans hq)) hqx).trans_eq hxl
    · rw [← add_div, ←
        Real.log_mul (Nat.cast_ne_zero.mpr (zero_lt_one.trans hq).ne')
          (Nat.cast_ne_zero.mpr hT.ne'),
        div_self hlog.ne']
      norm_num only
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd (ne_of_gt hq)
  have hPnat : 0 < P :=
    hp.pos.trans_le (hs p (Nat.mem_primeFactors.mpr ⟨hp, hpq, (zero_lt_one.trans hq).ne'⟩))
  obtain ⟨d, hd, hdx, hxd⟩ :=
    smooth_divisor_cover (zero_lt_one.trans hq) hs hx
      ((lt_of_not_ge hqx).le.trans
        (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr hPnat)))
  have hdpos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hd (zero_lt_one.trans hq))
  have h₁ := Real.log_le_log hdpos hdx
  have h₂ := Real.log_le_log (zero_lt_one.trans_le hx) hxd
  have hP : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPnat.ne'
  rw [Real.log_mul hdpos.ne' hP, hxl] at h₂
  rw [hxl] at h₁
  have hqlog := Real.log_le_log (zero_lt_one.trans_le hx) (lt_of_not_ge hqx).le
  rw [hxl] at hqlog
  refine ⟨d, hd, by linarith only [h₂, hgap, hQlog, hqlog, hlog], (div_le_iff₀ hlog).mpr h₁, ?_⟩
  rw [← add_div, le_div_iff₀ hlog]
  linarith only [h₂, hgap]

/-- At a height with enough room for the prime-factor gap, a uniform
four-term CGL estimate for eligible divisors gives the target density power.
The analytic estimate is supplied by the caller with its uniform constant. -/
theorem cgl_smooth_density_sum_le {q T P : ℕ} (hq : 1 < q) (hT : 0 < T)
    (hs : ∀ p ∈ q.primeFactors, p ≤ P)
    (hgap : Real.log (P : ℝ) + Real.log ((q : ℝ) * T) / 39 ≤ Real.log (T : ℝ)) {σ ε C N : ℝ}
    (hσ : σ ≤ 1) (hC : 0 ≤ C)
    (hN :
      ∀ d : ℕ,
        d ∣ q →
          Real.log (q : ℝ) / 2 ≤ Real.log (d : ℝ) →
            let Q := (q : ℝ) * T
            let a := Real.log (d : ℝ) / Real.log Q
            let u := Real.log (T : ℝ) / Real.log Q
            N ≤
              C *
                (Q ^ ((2 + a / 3) * (1 - σ) + ε) + Q ^ ((3 - 3 * (a + u) / 4) * (1 - σ) + ε) +
                  Q ^
                    (((37 + 3 * (a + u) - Real.sqrt (9 * (a + u) ^ 2 + 222 * (a + u) - 71)) / 12) *
                        (1 - σ) +
                      ε) +
                  Q ^ ((30 / 13) * (1 - σ) + ε))) :
    N ≤ (4 * C) * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε) := by
  obtain ⟨d, hd, hsqrt, ha, hb⟩ := cgl_smooth_divisor_log_cover hq hT hs hgap
  have hQ : 1 ≤ (q : ℝ) * T :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (zero_lt_one.trans hq))
      (Nat.one_le_cast.mpr hT)
  exact cgl_density_sum_le hQ hσ hC ha hb (hN d hd hsqrt)

/-- For every length in the smooth-modulus range of CGL Lemma 12.1, there is
one divisor whose fifth-sixths interval contains that length, including both endpoints. -/
theorem smooth_divisor_length_cover {q T : ℕ} (hq : 0 < q) (hs : ∀ p ∈ q.primeFactors, p ≤ T)
    {L : ℝ} (hL : 1 ≤ L) (hmax : L ≤ ((q : ℝ) * T) ^ (5 / 6 : ℝ)) :
    ∃ d : ℕ, d ∣ q ∧ (d : ℝ) ^ (5 / 6 : ℝ) ≤ L ∧ L ≤ ((d : ℝ) * T) ^ (5 / 6 : ℝ) := by
  have hp : (0 : ℝ) < 5 / 6 := by norm_num only
  have hi : 0 ≤ (6 / 5 : ℝ) := by norm_num only
  have hc : ∀ y : ℝ, 0 ≤ y → (y ^ (5 / 6 : ℝ)) ^ (6 / 5 : ℝ) = y := by
    intro y hy
    rw [← Real.rpow_mul hy, show (5 / 6 : ℝ) * (6 / 5) = 1 by norm_num only, Real.rpow_one]
  obtain ⟨d, hd, hl, hu⟩ :=
    smooth_divisor_cover hq hs (Real.one_le_rpow hL hi)
      ((Real.rpow_le_rpow (zero_le_one.trans hL) hmax hi).trans_eq
        (hc _ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
  have he : (L ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) = L := by
    rw [← Real.rpow_mul (zero_le_one.trans hL), show (6 / 5 : ℝ) * (5 / 6) = 1 by norm_num only,
      Real.rpow_one]
  exact
    ⟨d, hd, (Real.rpow_le_rpow (Nat.cast_nonneg _) hl hp.le).trans_eq he,
      he.symm.trans_le (Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hL) _) hu hp.le)⟩

/-- In the short-length case of CGL Lemma 12.1 the smooth divisor cover turns
the local bound Q L^((12-20σ)/5) into Q^(15(1-σ)/(3+5σ)), where Q = qT.
A common multiplicative loss C is preserved. -/
theorem smooth_short_length_bound {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hs : ∀ p ∈ q.primeFactors, p ≤ T) {σ L C V : ℝ} (hσ : 7 / 10 ≤ σ) (hC : 0 ≤ C)
    (hl : ((q : ℝ) * T) ^ (5 / (3 + 5 * σ)) ≤ L) (hu : L ≤ ((q : ℝ) * T) ^ (5 / 6 : ℝ))
    (hlocal :
      ∀ d : ℕ,
        d ∣ q →
          (d : ℝ) ^ (5 / 6 : ℝ) ≤ L →
          L ≤ ((d : ℝ) * T) ^ (5 / 6 : ℝ) → V ≤ C * (((q : ℝ) * T) * L ^ ((12 - 20 * σ) / 5))) :
    V ≤ C * (((q : ℝ) * T) ^ (15 * (1 - σ) / (3 + 5 * σ))) := by
  let Q : ℝ := (q : ℝ) * T
  have hQ : 1 ≤ Q :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hq) (Nat.one_le_cast.mpr hT)
  have hpos := zero_lt_one.trans_le hQ
  have hd : 0 < 3 + 5 * σ := by linarith only [hσ]
  have hv := div_nonneg (by norm_num only : (0 : ℝ) ≤ 5) hd.le
  obtain ⟨d, hdq, h₁, h₂⟩ :=
    smooth_divisor_length_cover hq hs ((Real.one_le_rpow hQ hv).trans hl) hu
  refine (hlocal d hdq h₁ h₂).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have hpow :=
    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hpos _) hl
      (show (12 - 20 * σ) / 5 ≤ 0 by linarith only [hσ])
  refine (mul_le_mul_of_nonneg_left hpow hpos.le).trans_eq ?_
  rw [← Real.rpow_mul hpos.le]
  calc
    _ = Q ^ (1 + 5 / (3 + 5 * σ) * ((12 - 20 * σ) / 5)) := by rw [Real.rpow_add hpos, Real.rpow_one]
    _ = _ := by
      congr 1
      apply mul_right_cancel₀ hd.ne'
      rw [add_mul, mul_right_comm (5 / _), div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne']
      ring

/-- On a covering divisor's interval each of the four CGL large-value terms
is bounded by the last term. The first term uses the upper endpoint σ ≤ 4/5. -/
theorem smooth_four_terms_le {q T d L σ : ℝ} (hq : 0 < q) (hT : 0 < T) (hd : 0 < d) (hL : 1 ≤ L)
    (hσ : σ ≤ 4 / 5) (hl : d ^ (5 / 6 : ℝ) ≤ L) (hu : L ≤ (d * T) ^ (5 / 6 : ℝ))
    (hQ : L ≤ (q * T) ^ (5 / 6 : ℝ)) :
    L ^ (2 - 2 * σ) + q * d ^ (-1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ) +
        q * d ^ (1 / 3 : ℝ) * T * L ^ (2 - 4 * σ) +
        q * T * L ^ ((12 - 20 * σ) / 5) ≤
      4 * (q * T * L ^ ((12 - 20 * σ) / 5)) := by
  have hp := zero_lt_one.trans_le hL
  have h₁ := Real.log_le_log (Real.rpow_pos_of_pos hd _) hl
  have h₂ := Real.log_le_log hp hu
  have h₃ := Real.log_le_log hp hQ
  rw [Real.log_rpow hd] at h₁
  rw [Real.log_rpow (mul_pos hd hT), Real.log_mul hd.ne' hT.ne'] at h₂
  rw [Real.log_rpow (mul_pos hq hT), Real.log_mul hq.ne' hT.ne'] at h₃
  let M := q * T * L ^ ((12 - 20 * σ) / 5)
  have hM : 0 < M := mul_pos (mul_pos hq hT) (Real.rpow_pos_of_pos hp _)
  have hlog : Real.log M = Real.log q + Real.log T + ((12 - 20 * σ) / 5) * Real.log L := by
    dsimp only [M]
    rw [Real.log_mul (mul_pos hq hT).ne' (Real.rpow_pos_of_pos hp _).ne',
      Real.log_mul hq.ne' hT.ne', Real.log_rpow hp]
  have hA : L ^ (2 - 2 * σ) ≤ M := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hp _) hM).mp
    rw [Real.log_rpow hp, hlog]
    linarith only [h₃, mul_nonneg (sub_nonneg.mpr hσ) (Real.log_nonneg hL)]
  have hB : q * d ^ (-1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ) ≤ M := by
    have hqd := mul_pos hq (Real.rpow_pos_of_pos hd (-1 / 2))
    have hbase := mul_pos hqd (Real.rpow_pos_of_pos hT (1 / 2))
    apply (Real.log_le_log_iff (mul_pos hbase (Real.rpow_pos_of_pos hp _)) hM).mp
    simp only [Real.log_mul hbase.ne' (Real.rpow_pos_of_pos hp _).ne',
      Real.log_mul hqd.ne' (Real.rpow_pos_of_pos hT _).ne',
      Real.log_mul hq.ne' (Real.rpow_pos_of_pos hd _).ne', Real.log_rpow hp, Real.log_rpow hT,
      Real.log_rpow hd, hlog]
    linarith only [h₂]
  have hC : q * d ^ (1 / 3 : ℝ) * T * L ^ (2 - 4 * σ) ≤ M := by
    have hqd := mul_pos hq (Real.rpow_pos_of_pos hd (1 / 3))
    have hbase := mul_pos hqd hT
    apply (Real.log_le_log_iff (mul_pos hbase (Real.rpow_pos_of_pos hp _)) hM).mp
    simp only [Real.log_mul hbase.ne' (Real.rpow_pos_of_pos hp _).ne', Real.log_mul hqd.ne' hT.ne',
      Real.log_mul hq.ne' (Real.rpow_pos_of_pos hd _).ne', Real.log_rpow hd, Real.log_rpow hp, hlog]
    linarith only [h₁]
  change _ + M ≤ 4 * M
  linarith only [hA, hB, hC]

/-- The four-term estimate for smooth divisors implies the short-length bound
with a factor of four, uniformly on the full critical strip [7/10,4/5]. -/
theorem smooth_short_of_four_terms {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hs : ∀ p ∈ q.primeFactors, p ≤ T) {σ L C V : ℝ} (hlo : 7 / 10 ≤ σ) (hhi : σ ≤ 4 / 5)
    (hC : 0 ≤ C) (hl : ((q : ℝ) * T) ^ (5 / (3 + 5 * σ)) ≤ L) (hu : L ≤ ((q : ℝ) * T) ^ (5 / 6 : ℝ))
    (hfour :
      ∀ d : ℕ,
        d ∣ q →
          (d : ℝ) ^ (5 / 6 : ℝ) ≤ L →
          L ≤ ((d : ℝ) * T) ^ (5 / 6 : ℝ) →
          V ≤
            C *
              (L ^ (2 - 2 * σ) +
                q * (d : ℝ) ^ (-1 / 2 : ℝ) * (T : ℝ) ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ) +
                q * (d : ℝ) ^ (1 / 3 : ℝ) * T * L ^ (2 - 4 * σ) +
                q * T * L ^ ((12 - 20 * σ) / 5))) :
    V ≤ (4 * C) * (((q : ℝ) * T) ^ (15 * (1 - σ) / (3 + 5 * σ))) := by
  apply smooth_short_length_bound hq hT hs hlo (by linarith only [hC]) hl hu
  intro d hd hdL hLT
  have hQ :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast (α := ℝ).mpr hq)
      (Nat.one_le_cast (α := ℝ).mpr hT)
  have hL :=
    (Real.one_le_rpow hQ
          (div_nonneg (by norm_num only) (by linarith only [hlo] : 0 ≤ 3 + 5 * σ))).trans
      hl
  have h :=
    smooth_four_terms_le (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hT)
      (Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hd hq)) hL hhi hdL hLT hu
  exact (hfour d hd hdL hLT).trans ((mul_le_mul_of_nonneg_left h hC).trans_eq (by ring))

/-- The variable short-length exponent lies below the uniform lower-strip exponent. -/
theorem smooth_short_exponent_le {σ : ℝ} (hlo : 7 / 10 ≤ σ) (hhi : σ ≤ 4 / 5) :
    15 * (1 - σ) / (3 + 5 * σ) ≤ (30 / 13) * (1 - σ) := by
  have hd : 0 < 3 + 5 * σ := by linarith only [hlo]
  have hσ : 0 ≤ 1 - σ := by linarith only [hhi]
  have h : 15 / (3 + 5 * σ) ≤ (30 / 13 : ℝ) := by
    apply (div_le_iff₀ hd).2
    linarith only [hlo]
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right h hσ

/-- On the short-length strip, the variable power is bounded by the constant
density exponent `30 / 13` for every conductor-height product at least one. -/
theorem smooth_short_power_le {Q σ : ℝ} (hQ : 1 ≤ Q) (hlo : 7 / 10 ≤ σ) (hhi : σ ≤ 4 / 5) :
    Q ^ (15 * (1 - σ) / (3 + 5 * σ)) ≤ Q ^ ((30 / 13) * (1 - σ)) :=
  Real.rpow_le_rpow_of_exponent_le hQ (smooth_short_exponent_le hlo hhi)

/-- The four-term estimate in the short-length range yields the uniform
`30 / 13` exponent throughout the lower strip. -/
theorem smooth_short_of_four_terms_30_13 {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hs : ∀ p ∈ q.primeFactors, p ≤ T) {σ L C V : ℝ} (hlo : 7 / 10 ≤ σ) (hhi : σ ≤ 4 / 5)
    (hC : 0 ≤ C) (hl : ((q : ℝ) * T) ^ (5 / (3 + 5 * σ)) ≤ L) (hu : L ≤ ((q : ℝ) * T) ^ (5 / 6 : ℝ))
    (hfour :
      ∀ d : ℕ,
        d ∣ q →
          (d : ℝ) ^ (5 / 6 : ℝ) ≤ L →
          L ≤ ((d : ℝ) * T) ^ (5 / 6 : ℝ) →
          V ≤
            C *
              (L ^ (2 - 2 * σ) +
                q * (d : ℝ) ^ (-1 / 2 : ℝ) * (T : ℝ) ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ) +
                q * (d : ℝ) ^ (1 / 3 : ℝ) * T * L ^ (2 - 4 * σ) +
                q * T * L ^ ((12 - 20 * σ) / 5))) :
    V ≤ (4 * C) * (((q : ℝ) * T) ^ ((30 / 13) * (1 - σ))) := by
  have hQ : 1 ≤ (q : ℝ) * T :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hq) (Nat.one_le_cast.mpr hT)
  exact
    (smooth_short_of_four_terms hq hT hs hlo hhi hC hl hu hfour).trans
      (mul_le_mul_of_nonneg_left (smooth_short_power_le hQ hlo hhi)
        (mul_nonneg (by norm_num only) hC))

/-- In the middle powered-length range, the two terms of the large-value estimate
with divisor `q` are at most `L ^ ((18 - 20 * σ) / 5)` each. -/
theorem middle_length_terms_le {Q L σ : ℝ} (hQ : 1 ≤ Q) (hσ : σ ≤ 4 / 5)
    (hL : Q ^ (5 / 6 : ℝ) ≤ L) :
    Q ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ) + L ^ (2 - 2 * σ) ≤ 2 * L ^ ((18 - 20 * σ) / 5) := by
  have hL₁ := (Real.one_le_rpow hQ (by norm_num only : (0 : ℝ) ≤ 5 / 6)).trans hL
  have hQ₀ := zero_lt_one.trans_le hQ
  have hL₀ := zero_lt_one.trans_le hL₁
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hQ₀ _) hL
  rw [Real.log_rpow hQ₀] at hlog
  have hfirst : Q ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ) ≤ L ^ ((18 - 20 * σ) / 5) := by
    have hq := Real.rpow_pos_of_pos hQ₀ (1 / 2 : ℝ)
    have hl := Real.rpow_pos_of_pos hL₀ (3 - 4 * σ)
    apply (Real.log_le_log_iff (mul_pos hq hl) (Real.rpow_pos_of_pos hL₀ _)).mp
    rw [Real.log_mul hq.ne' hl.ne', Real.log_rpow hQ₀, Real.log_rpow hL₀, Real.log_rpow hL₀]
    linarith only [hlog]
  have hsecond :=
    Real.rpow_le_rpow_of_exponent_le hL₁ (show 2 - 2 * σ ≤ (18 - 20 * σ) / 5 by linarith only [hσ])
  linarith only [hfirst, hsecond]

/-- The middle-length two-term estimate gives the lower-strip density power
when its powered length lies below the CGL cutoff. -/
theorem middle_length_bound_30_13 {Q L σ C V : ℝ} (hQ : 1 ≤ Q) (hlo : 7 / 10 ≤ σ) (hhi : σ ≤ 4 / 5)
    (hC : 0 ≤ C) (hl : Q ^ (5 / 6 : ℝ) ≤ L)
    (hu : L ≤ Q ^ (75 * (1 - σ) / ((3 + 5 * σ) * (18 - 20 * σ))))
    (hV : V ≤ C * (Q ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ) + L ^ (2 - 2 * σ))) :
    V ≤ (2 * C) * Q ^ ((30 / 13) * (1 - σ)) := by
  have he : 0 < 18 - 20 * σ := by linarith only [hhi]
  have hd : 0 < 3 + 5 * σ := by linarith only [hlo]
  have hL := (Real.one_le_rpow hQ (by norm_num only : (0 : ℝ) ≤ 5 / 6)).trans hl
  have he₀ : 0 ≤ (18 - 20 * σ) / 5 := div_nonneg he.le (by norm_num only)
  have hp := Real.rpow_le_rpow (zero_le_one.trans hL) hu he₀
  rw [← Real.rpow_mul (zero_le_one.trans hQ)] at hp
  have hex :
    75 * (1 - σ) / ((3 + 5 * σ) * (18 - 20 * σ)) * ((18 - 20 * σ) / 5) =
      15 * (1 - σ) / (3 + 5 * σ) := by
    rw [div_mul_div_comm]
    apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero hd.ne' he.ne') (by norm_num only)) hd.ne').2
    ring
  rw [hex] at hp
  calc
    V ≤ C * (2 * L ^ ((18 - 20 * σ) / 5)) :=
      hV.trans (mul_le_mul_of_nonneg_left (middle_length_terms_le hQ hhi hl) hC)
    _ = (2 * C) * L ^ ((18 - 20 * σ) / 5) := by ring
    _ ≤ (2 * C) * Q ^ ((30 / 13) * (1 - σ)) :=
      mul_le_mul_of_nonneg_left (hp.trans (smooth_short_power_le hQ hlo hhi))
        (mul_nonneg (by norm_num only) hC)

/-- The lower cutoff for the long-length mean-value estimate is compatible
with the upper cutoff for the middle-length large-value estimate. -/
theorem mean_value_cutoff_le {σ : ℝ} (hlo : 7 / 10 ≤ σ) (hhi : σ ≤ 4 / 5) :
    (1 - 15 * (1 - σ) / (3 + 5 * σ)) / (2 * σ - 1) ≤
      min 1 (75 * (1 - σ) / ((3 + 5 * σ) * (18 - 20 * σ))) := by
  have hA : 0 < 3 + 5 * σ := by linarith only [hlo]
  have hB : 0 < 2 * σ - 1 := by linarith only [hlo]
  have hD : 0 < (3 + 5 * σ) * (18 - 20 * σ) := mul_pos hA (by linarith only [hhi])
  apply le_min
  · apply (div_le_iff₀ hB).2
    rw [one_mul, sub_le_comm]
    apply (le_div_iff₀ hA).2
    nlinarith only [mul_nonneg (show 0 ≤ 1 - σ by linarith only [hhi])
        (show 0 ≤ 9 - 10 * σ by linarith only [hhi])]
  · have hrewrite :
      (1 - 15 * (1 - σ) / (3 + 5 * σ)) / (2 * σ - 1) =
        (20 * σ - 12) / ((3 + 5 * σ) * (2 * σ - 1)) := by
      calc
        _ = ((3 + 5 * σ - 15 * (1 - σ)) / (3 + 5 * σ)) / (2 * σ - 1) := by
          congr 1
          rw [sub_div, div_self hA.ne']
        _ = _ := by
          rw [div_div]
          congr 1
          ring
    rw [hrewrite]
    apply (div_le_div_iff₀ (mul_pos hA hB) hD).2
    have h : (20 * σ - 12) * (18 - 20 * σ) ≤ 75 * (1 - σ) * (2 * σ - 1) := by
      nlinarith only [sq_nonneg (σ - 3 / 4)]
    calc
      _ = (3 + 5 * σ) * ((20 * σ - 12) * (18 - 20 * σ)) := by ring
      _ ≤ (3 + 5 * σ) * (75 * (1 - σ) * (2 * σ - 1)) := mul_le_mul_of_nonneg_left h hA.le
      _ = _ := by ring

/-- In the long powered-length range the mean-square estimate yields the
same uniform lower-strip exponent as the middle and short ranges. -/
theorem long_length_bound_30_13 {Q L σ C V : ℝ} (hQ : 1 ≤ Q) (hL : 0 < L) (hlo : 7 / 10 ≤ σ)
    (hhi : σ ≤ 4 / 5) (hC : 0 ≤ C) (hl : Q ^ ((1 - 15 * (1 - σ) / (3 + 5 * σ)) / (2 * σ - 1)) ≤ L)
    (hu : L ≤ Q ^ (15 / (2 * (3 + 5 * σ)))) (hV : V ≤ C * (L ^ (2 - 2 * σ) + Q * L ^ (1 - 2 * σ))) :
    V ≤ (2 * C) * Q ^ ((30 / 13) * (1 - σ)) := by
  have hA : 0 < 3 + 5 * σ := by linarith only [hlo]
  have hB : 0 < 2 * σ - 1 := by linarith only [hlo]
  have hQ₀ := zero_lt_one.trans_le hQ
  have hfirst := Real.rpow_le_rpow hL.le hu (show 0 ≤ 2 - 2 * σ by linarith only [hhi])
  rw [← Real.rpow_mul hQ₀.le] at hfirst
  have hex : 15 / (2 * (3 + 5 * σ)) * (2 - 2 * σ) = 15 * (1 - σ) / (3 + 5 * σ) := by
    rw [div_mul_eq_mul_div]
    apply (div_eq_div_iff (mul_ne_zero (by norm_num only) hA.ne') hA.ne').2
    ring
  rw [hex] at hfirst
  have hsecond :=
    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hQ₀ _) hl
      (show 1 - 2 * σ ≤ 0 by linarith only [hB])
  rw [← Real.rpow_mul hQ₀.le, show 1 - 2 * σ = -(2 * σ - 1) by ring, mul_neg,
    div_mul_cancel₀ _ hB.ne'] at hsecond
  have hproduct := mul_le_mul_of_nonneg_left hsecond hQ₀.le
  nth_rewrite 2 [← Real.rpow_one Q] at hproduct
  rw [← Real.rpow_add hQ₀] at hproduct
  rw [show 1 + -(1 - 15 * (1 - σ) / (3 + 5 * σ)) = 15 * (1 - σ) / (3 + 5 * σ) by ring,
    neg_sub] at hproduct
  have hpow := smooth_short_power_le hQ hlo hhi
  refine hV.trans ?_
  calc
    _ ≤ C * (Q ^ ((30 / 13) * (1 - σ)) + Q ^ ((30 / 13) * (1 - σ))) :=
      mul_le_mul_of_nonneg_left (add_le_add (hfirst.trans hpow) (hproduct.trans hpow)) hC
    _ = _ := by ring

/-- Assemble the short, middle and long estimates for a powered length in the
CGL amplification interval. The short estimate may cost twice as much as either
of the other two, so the uniform bound preserves the factor four. -/
theorem powered_length_bound_30_13 {Q L σ C V : ℝ} (hQ : 1 ≤ Q) (hL : 0 < L) (hlo : 7 / 10 ≤ σ)
    (hhi : σ ≤ 4 / 5) (hC : 0 ≤ C) (hu : L ≤ Q ^ (15 / (2 * (3 + 5 * σ))))
    (hshort : L ≤ Q ^ (5 / 6 : ℝ) → V ≤ (4 * C) * Q ^ ((30 / 13) * (1 - σ)))
    (hmiddle : Q ^ (5 / 6 : ℝ) ≤ L → V ≤ C * (Q ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ) + L ^ (2 - 2 * σ)))
    (hlong :
      Q ^ (min 1 (75 * (1 - σ) / ((3 + 5 * σ) * (18 - 20 * σ)))) ≤ L →
        V ≤ C * (L ^ (2 - 2 * σ) + Q * L ^ (1 - 2 * σ))) :
    V ≤ (4 * C) * Q ^ ((30 / 13) * (1 - σ)) := by
  by_cases hs : L ≤ Q ^ (5 / 6 : ℝ)
  · exact hshort hs
  have hfactor :=
    mul_le_mul_of_nonneg_right (show 2 * C ≤ 4 * C by linarith only [hC])
      (Real.rpow_nonneg (zero_le_one.trans hQ) ((30 / 13) * (1 - σ)))
  by_cases hl : Q ^ (min 1 (75 * (1 - σ) / ((3 + 5 * σ) * (18 - 20 * σ)))) ≤ L
  · have hcut := Real.rpow_le_rpow_of_exponent_le hQ (mean_value_cutoff_le hlo hhi)
    exact (long_length_bound_30_13 hQ hL hlo hhi hC (hcut.trans hl) hu (hlong hl)).trans hfactor
  have hcut :=
    Real.rpow_le_rpow_of_exponent_le hQ
      (min_le_right 1 (75 * (1 - σ) / ((3 + 5 * σ) * (18 - 20 * σ))))
  exact
    (middle_length_bound_30_13 hQ hlo hhi hC (le_of_not_ge hs) ((le_of_not_ge hl).trans hcut)
          (hmiddle (le_of_not_ge hs))).trans
      hfactor

/-- The amplified length selection permits a base exponent up to three
quarters of the target exponent. This is the exact allowance used by
the branch that squares the base length. -/
theorem exists_amplified_length_with_slack {Q N a : ℝ} (hQ : 1 < Q) (hN : 1 < N) (ha : 0 < a)
    (hu : N ≤ Q ^ (3 * a / 4)) :
    ∃ k : ℕ,
      0 < k ∧
        k ≤ max 2 ⌈a * Real.log Q / Real.log N⌉₊ ∧ Q ^ a ≤ N ^ k ∧ N ^ k ≤ Q ^ (3 * a / 2) := by
  have hQ₀ := zero_lt_one.trans hQ
  have hN₀ := zero_lt_one.trans hN
  have hq := Real.log_pos hQ
  have hn := Real.log_pos hN
  have hlog := Real.log_le_log hN₀ hu
  rw [Real.log_rpow hQ₀] at hlog
  have htransfer (k : ℕ) (hk : a * Real.log Q ≤ k * Real.log N)
    (hku : (k : ℝ) * Real.log N ≤ (3 * a / 2) * Real.log Q) :
    Q ^ a ≤ N ^ k ∧ N ^ k ≤ Q ^ (3 * a / 2) := by
    rw [← Real.rpow_natCast]
    refine
      ⟨(Real.log_le_log_iff (Real.rpow_pos_of_pos hQ₀ _) (Real.rpow_pos_of_pos hN₀ _)).mp ?_,
        (Real.log_le_log_iff (Real.rpow_pos_of_pos hN₀ _) (Real.rpow_pos_of_pos hQ₀ _)).mp ?_⟩
    · simpa only [Real.log_rpow hQ₀, Real.log_rpow hN₀] using hk
    · simpa only [Real.log_rpow hQ₀, Real.log_rpow hN₀] using hku
  by_cases h : a * Real.log Q ≤ 2 * Real.log N
  · refine ⟨2, by decide, le_max_left _ _, htransfer 2 ?_ ?_⟩
    · simpa only [Nat.cast_ofNat] using h
    · rw [Nat.cast_ofNat]
      linarith only [hlog]
  let k := ⌈a * Real.log Q / Real.log N⌉₊
  have hk := Nat.le_ceil (a * Real.log Q / Real.log N)
  have hk₀ : 0 < k := Nat.ceil_pos.mpr (div_pos (mul_pos (by linarith only [ha]) hq) hn)
  have hku := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by linarith only [ha]) hq.le) hn.le)
  refine ⟨k, hk₀, le_max_right _ _, htransfer k ((div_le_iff₀ hn).mp hk) ?_⟩
  calc
    _ ≤ (a * Real.log Q / Real.log N + 1) * Real.log N := mul_le_mul_of_nonneg_right hku.le hn.le
    _ = a * Real.log Q + Real.log N := by rw [add_mul, div_mul_cancel₀ _ hn.ne', one_mul]
    _ ≤ _ := by linarith only [le_of_not_ge h]

/-- For a base length at most the square root of `Q`, a positive integer
power places it between `Q ^ a` and `Q ^ (3 * a / 2)` when `a ≥ 2 / 3`.
The exponent is at most two or the ceiling of the logarithmic ratio. -/
theorem exists_amplified_length {Q N a : ℝ} (hQ : 1 < Q) (hN : 1 < N) (ha : 2 / 3 ≤ a)
    (hu : N ≤ Q ^ (1 / 2 : ℝ)) :
    ∃ k : ℕ,
      0 < k ∧
        k ≤ max 2 ⌈a * Real.log Q / Real.log N⌉₊ ∧ Q ^ a ≤ N ^ k ∧ N ^ k ≤ Q ^ (3 * a / 2) := by
  have ha₀ : 0 < a := by linarith only [ha]
  exact
    exists_amplified_length_with_slack hQ hN ha₀
      (hu.trans (Real.rpow_le_rpow_of_exponent_le hQ.le (by linarith only [ha])))

/-- Select an integer power of the base length and apply the corresponding
short, middle or long estimate with a common loss factor. -/
theorem amplified_length_bound_30_13 {Q N σ C V : ℝ} (hQ : 1 < Q) (hN : 1 < N)
    (hNQ : N ≤ Q ^ (1 / 2 : ℝ)) (hlo : 7 / 10 ≤ σ) (hhi : σ ≤ 4 / 5) (hC : 0 ≤ C)
    (hshort :
      ∀ k : ℕ,
        0 < k →
          Q ^ (5 / (3 + 5 * σ)) ≤ N ^ k →
          N ^ k ≤ Q ^ (5 / 6 : ℝ) → V ≤ (4 * C) * Q ^ ((30 / 13) * (1 - σ)))
    (hmiddle :
      ∀ k : ℕ,
        0 < k →
          Q ^ (5 / 6 : ℝ) ≤ N ^ k →
          V ≤ C * (Q ^ (1 / 2 : ℝ) * (N ^ k) ^ (3 - 4 * σ) + (N ^ k) ^ (2 - 2 * σ)))
    (hlong :
      ∀ k : ℕ,
        0 < k →
          Q ^ (min 1 (75 * (1 - σ) / ((3 + 5 * σ) * (18 - 20 * σ)))) ≤ N ^ k →
          V ≤ C * ((N ^ k) ^ (2 - 2 * σ) + Q * (N ^ k) ^ (1 - 2 * σ))) :
    V ≤ (4 * C) * Q ^ ((30 / 13) * (1 - σ)) := by
  have ha : (2 / 3 : ℝ) ≤ 5 / (3 + 5 * σ) := by
    apply (le_div_iff₀ (show 0 < 3 + 5 * σ by linarith only [hlo])).2
    linarith only [hhi]
  obtain ⟨k, hk, _, hkl, hku⟩ := exists_amplified_length hQ hN ha hNQ
  rw [show 3 * (5 / (3 + 5 * σ)) / 2 = 15 / (2 * (3 + 5 * σ))
      by
      rw [mul_div_assoc, div_div]
      ring_nf] at hku
  exact
    powered_length_bound_30_13 hQ.le (pow_pos (zero_lt_one.trans hN) k) hlo hhi hC hku
      (hshort k hk hkl) (hmiddle k hk) (hlong k hk)

/-- A positive lower power of the base length bounds the amplification
order, with the same base-length allowance as in the slack selector. -/
theorem exists_bounded_power_with_slack {Q N a ε : ℝ} (hQ : 1 < Q) (hε : 0 < ε) (ha : 0 < a)
    (ha₁ : a ≤ 1) (hl : Q ^ ε ≤ N) (hu : N ≤ Q ^ (3 * a / 4)) :
    ∃ k : ℕ, 0 < k ∧ k ≤ max 2 ⌈1 / ε⌉₊ ∧ Q ^ a ≤ N ^ k ∧ N ^ k ≤ Q ^ (3 * a / 2) := by
  have hN := (Real.one_lt_rpow hQ hε).trans_le hl
  obtain ⟨k, hk, hkmax, hkl, hku⟩ := exists_amplified_length_with_slack hQ hN ha hu
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hQ) ε) hl
  rw [Real.log_rpow (zero_lt_one.trans hQ)] at hlog
  have hratio : a * Real.log Q / Real.log N ≤ 1 / ε := by
    apply (div_le_div_iff₀ (Real.log_pos hN) hε).2
    rw [one_mul]
    exact
      (by
        calc
          _ = a * (ε * Real.log Q) := by ring
          _ ≤ 1 * (ε * Real.log Q) :=
            mul_le_mul_of_nonneg_right ha₁ (mul_nonneg hε.le (Real.log_pos hQ).le)
          _ = _ := one_mul _
          _ ≤ _ := hlog)
  exact ⟨k, hk, hkmax.trans (max_le_max le_rfl (Nat.ceil_mono hratio)), hkl, hku⟩

/-- A lower length threshold `Q ^ ε` makes the amplification exponent
uniformly bounded in the conductor-height product `Q`. -/
theorem exists_bounded_amplified_length {Q N a ε : ℝ} (hQ : 1 < Q) (hε : 0 < ε) (ha : 2 / 3 ≤ a)
    (ha₁ : a ≤ 1) (hl : Q ^ ε ≤ N) (hu : N ≤ Q ^ (1 / 2 : ℝ)) :
    ∃ k : ℕ, 0 < k ∧ k ≤ max 2 ⌈1 / ε⌉₊ ∧ Q ^ a ≤ N ^ k ∧ N ^ k ≤ Q ^ (3 * a / 2) := by
  have ha₀ : 0 < a := by linarith only [ha]
  exact
    exists_bounded_power_with_slack hQ hε ha₀ ha₁ hl
      (hu.trans (Real.rpow_le_rpow_of_exponent_le hQ.le (by linarith only [ha])))

/-- Apply the three length estimates with a common loss that only needs to
hold for amplification exponents up to `max 2 ⌈1 / ε⌉₊`. -/
theorem bounded_amplified_bound_30_13 {Q N σ C V ε : ℝ} (hQ : 1 < Q) (hε : 0 < ε) (hN : Q ^ ε ≤ N)
    (hNQ : N ≤ Q ^ (1 / 2 : ℝ)) (hlo : 7 / 10 ≤ σ) (hhi : σ ≤ 4 / 5) (hC : 0 ≤ C)
    (hshort :
      ∀ k : ℕ,
        0 < k →
          k ≤ max 2 ⌈1 / ε⌉₊ →
          Q ^ (5 / (3 + 5 * σ)) ≤ N ^ k →
          N ^ k ≤ Q ^ (5 / 6 : ℝ) → V ≤ (4 * C) * Q ^ ((30 / 13) * (1 - σ)))
    (hmiddle :
      ∀ k : ℕ,
        0 < k →
          k ≤ max 2 ⌈1 / ε⌉₊ →
          Q ^ (5 / 6 : ℝ) ≤ N ^ k →
          V ≤ C * (Q ^ (1 / 2 : ℝ) * (N ^ k) ^ (3 - 4 * σ) + (N ^ k) ^ (2 - 2 * σ)))
    (hlong :
      ∀ k : ℕ,
        0 < k →
          k ≤ max 2 ⌈1 / ε⌉₊ →
          Q ^ (min 1 (75 * (1 - σ) / ((3 + 5 * σ) * (18 - 20 * σ)))) ≤ N ^ k →
          V ≤ C * ((N ^ k) ^ (2 - 2 * σ) + Q * (N ^ k) ^ (1 - 2 * σ))) :
    V ≤ (4 * C) * Q ^ ((30 / 13) * (1 - σ)) := by
  have hd : 0 < 3 + 5 * σ := by linarith only [hlo]
  have ha : (2 / 3 : ℝ) ≤ 5 / (3 + 5 * σ) := (le_div_iff₀ hd).2 (by linarith only [hhi])
  have ha₁ : (5 : ℝ) / (3 + 5 * σ) ≤ 1 := (div_le_iff₀ hd).2 (by linarith only [hlo])
  obtain ⟨k, hk, hkmax, hkl, hku⟩ := exists_bounded_amplified_length hQ hε ha ha₁ hN hNQ
  rw [show 3 * (5 / (3 + 5 * σ)) / 2 = 15 / (2 * (3 + 5 * σ))
      by
      rw [mul_div_assoc, div_div]
      ring_nf] at hku
  have hpos := pow_pos (lt_trans zero_lt_one ((Real.one_lt_rpow hQ hε).trans_le hN)) k
  exact
    powered_length_bound_30_13 hQ.le hpos hlo hhi hC hku (hshort k hk hkmax hkl)
      (hmiddle k hk hkmax) (hlong k hk hkmax)

/-- Count samples whose values have magnitude at least `L ^ σ` using a
second-moment bound with conductor-height product `Q` and length `L`.
The lower bound for each sample supplies the divisor `L ^ (2 * σ)`. -/
theorem large_samples_of_second_moment {ι : Type*} (W : Finset ι) (D : ι → ℂ) {Q L σ C : ℝ}
    (hL : 0 < L) (hlarge : ∀ w ∈ W, L ^ σ ≤ ‖D w‖)
    (hmoment : ∑ w ∈ W, ‖D w‖ ^ 2 ≤ C * ((L + Q) * L)) :
    (W.card : ℝ) ≤ C * (L ^ (2 - 2 * σ) + Q * L ^ (1 - 2 * σ)) := by
  classical
  have hlower : (W.card : ℝ) * L ^ (2 * σ) ≤ ∑ w ∈ W, ‖D w‖ ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, mul_comm (2 : ℝ) σ, Real.rpow_mul hL.le, Real.rpow_two]
    exact Finset.sum_le_sum fun w hw ↦ pow_le_pow_left₀ (Real.rpow_nonneg hL.le _) (hlarge w hw) 2
  have hcount := (le_div_iff₀ (Real.rpow_pos_of_pos hL (2 * σ))).mpr (hlower.trans hmoment)
  refine hcount.trans_eq ?_
  have htwo : L * L = L ^ (2 : ℝ) := by rw [Real.rpow_two, pow_two]
  have hone : L / L ^ (2 * σ) = L ^ (1 - 2 * σ) := by rw [Real.rpow_sub hL, Real.rpow_one]
  rw [mul_div_assoc, add_mul, add_div, htwo, ← Real.rpow_sub hL, mul_div_assoc, hone]

/-- On the long amplified interval, a second-moment estimate for the sampled
polynomial implies the uniform lower-strip bound on the number of samples. -/
theorem long_samples_bound_30_13 {ι : Type*} (W : Finset ι) (D : ι → ℂ) {Q L σ C : ℝ} (hQ : 1 ≤ Q)
    (hL : 0 < L) (hlo : 7 / 10 ≤ σ) (hhi : σ ≤ 4 / 5) (hC : 0 ≤ C)
    (hl : Q ^ ((1 - 15 * (1 - σ) / (3 + 5 * σ)) / (2 * σ - 1)) ≤ L)
    (hu : L ≤ Q ^ (15 / (2 * (3 + 5 * σ)))) (hlarge : ∀ w ∈ W, L ^ σ ≤ ‖D w‖)
    (hmoment : ∑ w ∈ W, ‖D w‖ ^ 2 ≤ C * ((L + Q) * L)) :
    (W.card : ℝ) ≤ (2 * C) * Q ^ ((30 / 13) * (1 - σ)) :=
  long_length_bound_30_13 hQ hL hlo hhi hC hl hu
    (large_samples_of_second_moment W D hL hlarge hmoment)

/-- Nonnegative coefficient and derivative energies give a nonnegative
combined mass for any real sampling radius. The derivative term carries
twice the squared radius in the separated second moment. -/
private theorem smooth_interval_nonneg {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (r : ℝ) :
    0 ≤ A + 2 * r ^ 2 * B := by
  exact add_nonneg hA (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hB)

/-- The fixed-modulus hybrid estimate supplies a discrete second moment
with scale `(X + q*T)*X` for separated samples. The coefficient and derivative
energies per unit length are bounded by `A` and `B`, respectively. -/
theorem separated_second_moment {q X : ℕ} [NeZero q] (S : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 X)
    {T r A B : ℝ} (hT : 1 ≤ T) (hr : 0 < r) (H : DirichletCharacter ℂ q → Finset ℝ)
    (hH : ∀ χ, ∀ t ∈ H χ, |t| + r ≤ T) (hsep : ∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 2 * r ≤ |s - t|)
    (a : ℕ → ℂ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∑ n ∈ S, ‖a n‖ ^ 2 ≤ A * X)
    (hb : ∑ n ∈ S, ‖-Complex.I * Real.log n * a n‖ ^ 2 ≤ B * X) :
    (∑ χ, ∑ t ∈ H χ, ‖hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ 2) ≤
      (96 * Real.pi * (A + 2 * r ^ 2 * B) / r) * (((X : ℝ) + q * T) * X) := by
  have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hT₀ := zero_le_one.trans hT
  let K : ℝ := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
  have hK : 0 ≤ K := by
    exact
      mul_nonneg (mul_nonneg (by norm_num only) Real.pi_pos.le)
        (add_nonneg (mul_nonneg (by norm_num only) hX)
          (mul_nonneg (mul_nonneg zero_le_four (add_nonneg zero_le_two (Nat.cast_nonneg _))) hT₀))
  have hK' : K ≤ 96 * Real.pi * ((X : ℝ) + q * T) := by
    dsimp only [K]
    nlinarith only [mul_nonneg Real.pi_pos.le hX,
      mul_nonneg Real.pi_pos.le (mul_nonneg (sub_nonneg.mpr hq) hT₀)]
  have he := fixed_level_separated_le S hS T r hT hr H hH hsep a
  change
    _ ≤
      K * (∑ n ∈ S, ‖a n‖ ^ 2) +
        2 * r ^ 2 * (K * ∑ n ∈ S, ‖-Complex.I * Real.log n * a n‖ ^ 2) at he
  have hmass : 0 ≤ A + 2 * r ^ 2 * B := smooth_interval_nonneg hA hB r
  have henergy :=
    add_le_add (mul_le_mul_of_nonneg_left ha hK)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hK)
        (mul_nonneg zero_le_two (sq_nonneg r)))
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hr).2
  rw [mul_comm _ r]
  exact
    he.trans
      (henergy.trans
        (calc
          _ = K * ((A + 2 * r ^ 2 * B) * X) := by ring
          _ ≤ _ := by
            convert mul_le_mul_of_nonneg_right hK' (mul_nonneg hmass hX) using 1
            ring))

/-- Differentiating the polynomial in height increases its squared coefficient
energy by at most `(log X)^2` on the support `1 ≤ n ≤ X`. -/
theorem deriv_coeff_energy_le {X : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 X) (a : ℕ → ℂ) :
    (∑ n ∈ S, ‖-Complex.I * Real.log n * a n‖ ^ 2) ≤ Real.log X ^ 2 * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨hn₀, hnX⟩ := Finset.mem_Ioc.mp (hS hn)
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn₀
  have hlog := Real.log_le_log (zero_lt_one.trans_le hn₁) (Nat.cast_le.mpr hnX)
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg hn₁), mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.log_nonneg hn₁) hlog 2) (sq_nonneg _)

/-- The separated second moment is controlled by the coefficient energy
alone. The derivative loss is explicit in the support cutoff and window radius. -/
theorem separated_moment_of_coeff_energy {q X : ℕ} [NeZero q] (S : Finset ℕ)
    (hS : S ⊆ Finset.Ioc 0 X) {T r A : ℝ} (hT : 1 ≤ T) (hr : 0 < r)
    (H : DirichletCharacter ℂ q → Finset ℝ) (hH : ∀ χ, ∀ t ∈ H χ, |t| + r ≤ T)
    (hsep : ∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 2 * r ≤ |s - t|) (a : ℕ → ℂ) (hA : 0 ≤ A)
    (ha : ∑ n ∈ S, ‖a n‖ ^ 2 ≤ A * X) :
    (∑ χ, ∑ t ∈ H χ, ‖hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ 2) ≤
      (96 * Real.pi * (A + 2 * r ^ 2 * (Real.log X ^ 2 * A)) / r) * (((X : ℝ) + q * T) * X) := by
  refine separated_second_moment S hS hT hr H hH hsep a hA (mul_nonneg (sq_nonneg _) hA) ha ?_
  exact
    (deriv_coeff_energy_le S hS a).trans
      ((mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans_eq (mul_assoc _ _ _).symm)

/-- Count separated large samples in the long interval using only the
coefficient energy bound. Here the support cutoff is the length parameter. -/
theorem long_separated_count_30_13 {q X : ℕ} [NeZero q] (S : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 X)
    {T r A σ : ℝ} (hT : 1 ≤ T) (hr : 0 < r) (hX : 0 < X) (hlo : 7 / 10 ≤ σ) (hhi : σ ≤ 4 / 5)
    (hl : ((q : ℝ) * T) ^ ((1 - 15 * (1 - σ) / (3 + 5 * σ)) / (2 * σ - 1)) ≤ X)
    (hu : (X : ℝ) ≤ ((q : ℝ) * T) ^ (15 / (2 * (3 + 5 * σ))))
    (H : DirichletCharacter ℂ q → Finset ℝ) (hH : ∀ χ, ∀ t ∈ H χ, |t| + r ≤ T)
    (hsep : ∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 2 * r ≤ |s - t|) (a : ℕ → ℂ) (hA : 0 ≤ A)
    (ha : ∑ n ∈ S, ‖a n‖ ^ 2 ≤ A * X)
    (hlarge :
      ∀ χ, ∀ t ∈ H χ, (X : ℝ) ^ σ ≤ ‖hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) t‖) :
    (∑ χ, (H χ).card : ℕ) ≤
      (2 * (96 * Real.pi * (A + 2 * r ^ 2 * (Real.log X ^ 2 * A)) / r)) *
        ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ)) := by
  classical
  let W := Finset.univ.sigma H
  let D (w : Σ _ : DirichletCharacter ℂ q, ℝ) :=
    hybridDirichletPoly S (fun n ↦ a n * w.1 (n : ZMod q)) w.2
  have hQ : 1 ≤ (q : ℝ) * T :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne q))) hT
  have hm := separated_moment_of_coeff_energy S hS hT hr H hH hsep a hA ha
  rw [← Finset.card_sigma]
  refine
    long_samples_bound_30_13 W D hQ (Nat.cast_pos.mpr hX) hlo hhi
      (div_nonneg
        (mul_nonneg (mul_nonneg (by norm_num only) Real.pi_pos.le)
          (smooth_interval_nonneg hA (mul_nonneg (sq_nonneg _) hA) r))
        hr.le)
      hl hu ?_ ?_
  · exact fun w hw ↦ hlarge w.1 w.2 (Finset.mem_sigma.mp hw).2
  · simpa only [W, D, Finset.sum_sigma] using hm

/-- A unit-separated family permits a radius inversely proportional to the
logarithm of the cutoff. With this radius the loss in the long count is linear
in `1 + log X`. -/
theorem long_unit_separated_count {q X : ℕ} [NeZero q] (S : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 X)
    {T A σ : ℝ} (hT : 1 ≤ T) (hX : 0 < X) (hlo : 7 / 10 ≤ σ) (hhi : σ ≤ 4 / 5)
    (hl : ((q : ℝ) * T) ^ ((1 - 15 * (1 - σ) / (3 + 5 * σ)) / (2 * σ - 1)) ≤ X)
    (hu : (X : ℝ) ≤ ((q : ℝ) * T) ^ (15 / (2 * (3 + 5 * σ))))
    (H : DirichletCharacter ℂ q → Finset ℝ) (hH : ∀ χ, ∀ t ∈ H χ, |t| + 1 / 2 ≤ T)
    (hsep : ∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 1 ≤ |s - t|) (a : ℕ → ℂ) (hA : 0 ≤ A)
    (ha : ∑ n ∈ S, ‖a n‖ ^ 2 ≤ A * X)
    (hlarge :
      ∀ χ, ∀ t ∈ H χ, (X : ℝ) ^ σ ≤ ‖hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) t‖) :
    (∑ χ, (H χ).card : ℕ) ≤
      (576 * Real.pi * A * (1 + Real.log X)) * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ)) := by
  have hlog := Real.log_nonneg (Nat.one_le_cast.mpr hX)
  let r : ℝ := 1 / (2 * (1 + Real.log X))
  have hd : 0 < 2 * (1 + Real.log X) := by linarith only [hlog]
  have hr : 0 < r := one_div_pos.mpr hd
  have hr₂ : r ≤ 1 / 2 := by
    apply (div_le_iff₀ hd).2
    linarith only [hlog]
  have hp : r * Real.log X ≤ 1 / 2 := by
    dsimp only [r]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hd).2
    linarith only
  have he := pow_le_pow_left₀ (mul_nonneg hr.le hlog) hp 2
  have hmass : A + 2 * r ^ 2 * (Real.log X ^ 2 * A) ≤ 3 / 2 * A := by
    rw [mul_pow] at he
    nlinarith only [mul_le_mul_of_nonneg_right he hA]
  have hC :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmass
        (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 96) Real.pi_pos.le))
      hr.le
  have hcount :=
    long_separated_count_30_13 S hS hT hr hX hlo hhi hl hu H
      (fun χ t ht ↦ (add_le_add_right hr₂ _).trans (hH χ t ht))
      (fun χ s hs t ht hst ↦ (show 2 * r ≤ 1 by linarith only [hr₂]).trans (hsep χ s hs t ht hst)) a
      hA ha hlarge
  refine
    hcount.trans
      (mul_le_mul_of_nonneg_right ?_
        (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg q) (zero_le_one.trans hT)) _))
  refine (mul_le_mul_of_nonneg_left hC (by norm_num only : (0 : ℝ) ≤ 2)).trans_eq ?_
  dsimp only [r]
  rw [div_div_eq_mul_div, div_one]
  ring

/-- Group pairs of indices from the two supports by their product to obtain
the coefficient at `n` of the product polynomial. -/
noncomputable def productCoeff (S U : Finset ℕ) (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ ij ∈ S ×ˢ U with ij.1 * ij.2 = n, a ij.1 * b ij.2

/-- Multiplication of character-twisted polynomials uses the same product
coefficients for every character and height. -/
theorem poly_product_eq {q X Y : ℕ} (S U : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 X)
    (hU : U ⊆ Finset.Ioc 0 Y) (a b : ℕ → ℂ) :
    ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
      hybridDirichletPoly (Finset.Ioc 0 (X * Y)) (fun n ↦ productCoeff S U a b n * χ (n : ZMod q))
          t =
        hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) t *
          hybridDirichletPoly U (fun n ↦ b n * χ (n : ZMod q)) t := by
  let P := S ×ˢ U
  let g (ij : ℕ × ℕ) := ij.1 * ij.2
  intro χ t
  let F (n : ℕ) := χ (n : ZMod q) * Complex.exp ((-(t * Real.log n) : ℝ) * Complex.I)
  have hmap : ∀ ij ∈ P, g ij ∈ Finset.Ioc 0 (X * Y) := by
    intro ij hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    obtain ⟨hi₀, hiX⟩ := Finset.mem_Ioc.mp (hS hi)
    obtain ⟨hj₀, hjY⟩ := Finset.mem_Ioc.mp (hU hj)
    exact Finset.mem_Ioc.mpr ⟨Nat.mul_pos hi₀ hj₀, Nat.mul_le_mul hiX hjY⟩
  have hgroup (n : ℕ) :
    (∑ ij ∈ P with g ij = n, a ij.1 * b ij.2) * F n =
      ∑ ij ∈ P with g ij = n, (a ij.1 * b ij.2) * F (g ij) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ij hij ↦ by rw [(Finset.mem_filter.mp hij).2]
  simp only [hybridDirichletPoly, mul_assoc]
  change
    (∑ n ∈ Finset.Ioc 0 (X * Y), (∑ ij ∈ P with g ij = n, a ij.1 * b ij.2) * F n) =
      (∑ i ∈ S, a i * F i) * ∑ j ∈ U, b j * F j
  simp only [hgroup]
  rw [Finset.sum_fiberwise_of_maps_to hmap, Finset.sum_mul, Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hi₀ : (0 : ℝ) < i := Nat.cast_pos.mpr (Finset.mem_Ioc.mp (hS hi)).1
  have hj₀ : (0 : ℝ) < j := Nat.cast_pos.mpr (Finset.mem_Ioc.mp (hU hj)).1
  dsimp only [F, g]
  rw [Nat.cast_mul, Nat.cast_mul, map_mul, Real.log_mul hi₀.ne' hj₀.ne', mul_add, neg_add,
    Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

/-- The absolute sum of the product coefficients is at most the product of
the two absolute coefficient sums. Group the factor pairs by their product. -/
theorem product_coeff_norm_sum_le {S U : Finset ℕ} {X Y : ℕ} (hS : S ⊆ Finset.Ioc 0 X)
    (hU : U ⊆ Finset.Ioc 0 Y) (a b : ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc 0 (X * Y), ‖productCoeff S U a b n‖) ≤ (∑ i ∈ S, ‖a i‖) * ∑ j ∈ U, ‖b j‖ := by
  let f (ij : ℕ × ℕ) := ij.1 * ij.2
  have hf : ∀ ij ∈ S ×ˢ U, f ij ∈ Finset.Ioc 0 (X * Y) := by
    intro ij hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    obtain ⟨hi₀, hiX⟩ := Finset.mem_Ioc.mp (hS hi)
    obtain ⟨hj₀, hjY⟩ := Finset.mem_Ioc.mp (hU hj)
    exact Finset.mem_Ioc.mpr ⟨Nat.mul_pos hi₀ hj₀, Nat.mul_le_mul hiX hjY⟩
  calc
    _ ≤
        ∑ n ∈ Finset.Ioc 0 (X * Y),
          ∑ ij ∈ (S ×ˢ U).filter (fun ij ↦ f ij = n), ‖a ij.1‖ * ‖b ij.2‖ :=
      by
      apply Finset.sum_le_sum
      intro n _
      simpa only [productCoeff, norm_mul, f] using
        (norm_sum_le ((S ×ˢ U).filter fun ij ↦ f ij = n) (fun ij ↦ a ij.1 * b ij.2))
    _ = _ := by
      rw [Finset.sum_fiberwise_of_maps_to hf, Finset.sum_product, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum U (fun j ↦ ‖b j‖) ‖a i‖).symm

/-- The product has a coefficient representation independent of the character and height. -/
theorem exists_poly_product {q X Y : ℕ} (S U : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 X)
    (hU : U ⊆ Finset.Ioc 0 Y) (a b : ℕ → ℂ) :
    ∃ c : ℕ → ℂ,
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
        hybridDirichletPoly (Finset.Ioc 0 (X * Y)) (fun n ↦ c n * χ (n : ZMod q)) t =
          hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) t *
            hybridDirichletPoly U (fun n ↦ b n * χ (n : ZMod q)) t :=
  ⟨productCoeff S U a b, poly_product_eq S U hS hU a b⟩

/-- A natural power of a character-twisted polynomial is represented on
positive indices through `X ^ k`, with coefficients uniform in character
and height. The zeroth power is supported at index one. -/
theorem exists_poly_power {q X : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 X) (a : ℕ → ℂ) (k : ℕ) :
    ∃ U : Finset ℕ,
      U ⊆ Finset.Ioc 0 (X ^ k) ∧
        ∃ b : ℕ → ℂ,
          ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
            hybridDirichletPoly U (fun n ↦ b n * χ (n : ZMod q)) t =
              hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) t ^ k := by
  induction k with
  | zero =>
    refine ⟨{1}, ?_, fun _ ↦ 1, ?_⟩
    · intro n hn
      rw [Finset.mem_singleton.mp hn, pow_zero]
      exact Finset.mem_Ioc.mpr ⟨Nat.zero_lt_one, le_rfl⟩
    · intro χ t
      simp only [hybridDirichletPoly, Finset.sum_singleton, Nat.cast_one, map_one, Real.log_one,
        mul_zero, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, pow_zero]
  | succ k ih =>
    obtain ⟨U, hU, b, hb⟩ := ih
    obtain ⟨c, hc⟩ := exists_poly_product U S hU hS b a
    refine ⟨Finset.Ioc 0 (X ^ k * X), ?_, c, ?_⟩
    · rw [pow_succ]
    · intro χ t
      rw [hc, hb, pow_succ]

/-- For positive product index `n`, the first component injects the
factor pairs into the divisors of `n`. -/
theorem product_fiber_card_le {S U : Finset ℕ} {n : ℕ} (hn : 0 < n) :
    ((S ×ˢ U).filter (fun ij ↦ ij.1 * ij.2 = n)).card ≤ n.divisors.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro ij hij
    exact Nat.mem_divisors.mpr ⟨⟨ij.2, (Finset.mem_filter.mp hij).2.symm⟩, hn.ne'⟩
  · intro ij hij kl hkl he
    have h₁ := (Finset.mem_filter.mp hij).2
    have h₂ := (Finset.mem_filter.mp hkl).2
    have hp : 0 < ij.1 :=
      Nat.pos_of_ne_zero fun h ↦ hn.ne' (by simpa only [h, zero_mul] using h₁.symm)
    exact Prod.ext he (Nat.eq_of_mul_eq_mul_left hp (h₁.trans (he ▸ h₂.symm)))

/-- Uniform bounds on two sets of coefficients give a bound on their product
coefficient with a single divisor-count factor. -/
theorem norm_productCoeff_le {S U : Finset ℕ} {a b : ℕ → ℂ} {n : ℕ} {A B : ℝ} (hn : 0 < n)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ i ∈ S, ‖a i‖ ≤ A) (hb : ∀ j ∈ U, ‖b j‖ ≤ B) :
    ‖productCoeff S U a b n‖ ≤ (n.divisors.card : ℝ) * (A * B) := by
  let P := (S ×ˢ U).filter (fun ij ↦ ij.1 * ij.2 = n)
  calc
    _ ≤ ∑ ij ∈ P, ‖a ij.1 * b ij.2‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ P, A * B :=
      Finset.sum_le_sum fun ij hij ↦ by
        obtain ⟨hi, hj⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hij).1
        rw [norm_mul]
        exact mul_le_mul (ha _ hi) (hb _ hj) (norm_nonneg _) hA
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (product_fiber_card_le hn)) (mul_nonneg hA hB)

/-- With a uniform divisor-count bound `D` through the amplified cutoff,
the powered polynomial has coefficients bounded by `(D * A) ^ k`. -/
theorem exists_poly_power_coeff_le {q X : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 X) (hX : 1 ≤ X)
    (a : ℕ → ℂ) {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (ha : ∀ i ∈ S, ‖a i‖ ≤ A) (k : ℕ)
    (hd : ∀ n ∈ Finset.Ioc 0 (X ^ k), (n.divisors.card : ℝ) ≤ D) :
    ∃ U : Finset ℕ,
      U ⊆ Finset.Ioc 0 (X ^ k) ∧
        ∃ b : ℕ → ℂ,
          (∀ n ∈ U, ‖b n‖ ≤ (D * A) ^ k) ∧
            ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
              hybridDirichletPoly U (fun n ↦ b n * χ (n : ZMod q)) t =
                hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) t ^ k := by
  induction k with
  | zero =>
    refine ⟨{1}, ?_, fun _ ↦ 1, ?_, ?_⟩
    · intro n hn
      rw [Finset.mem_singleton.mp hn, pow_zero]
      exact Finset.mem_Ioc.mpr ⟨Nat.zero_lt_one, le_rfl⟩
    · exact fun _ _ ↦ by rw [norm_one, pow_zero]
    · intro χ t
      simp only [hybridDirichletPoly, Finset.sum_singleton, Nat.cast_one, map_one, Real.log_one,
        mul_zero, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, pow_zero]
  | succ k ih =>
    have hcut : X ^ k ≤ X ^ (k + 1) := pow_le_pow_right₀ hX (Nat.le_succ k)
    obtain ⟨U, hU, b, hb, he⟩ :=
      ih fun n hn ↦
        hd n (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hn).1, (Finset.mem_Ioc.mp hn).2.trans hcut⟩)
    rw [pow_succ] at hd ⊢
    refine ⟨Finset.Ioc 0 (X ^ k * X), Finset.Subset.rfl, productCoeff U S b a, ?_, ?_⟩
    · intro n hn
      have hB := pow_nonneg (mul_nonneg hD hA) k
      exact
        (norm_productCoeff_le (Finset.mem_Ioc.mp hn).1 hB hA hb ha).trans
          ((mul_le_mul_of_nonneg_right (hd n hn) (mul_nonneg hB hA)).trans_eq (by ring))
    · intro χ t
      rw [poly_product_eq U S hU hS, he, pow_succ]

/-- A uniform coefficient bound on a positive support through `X` supplies
the second-moment input with energy per unit length at most `B ^ 2`. -/
theorem coeff_energy_of_norm_le {U : Finset ℕ} {X : ℕ} (hU : U ⊆ Finset.Ioc 0 X) {b : ℕ → ℂ} {B : ℝ}
    (hb : ∀ n ∈ U, ‖b n‖ ≤ B) : (∑ n ∈ U, ‖b n‖ ^ 2) ≤ B ^ 2 * X := by
  have hc := Finset.card_le_card hU
  rw [Nat.card_Ioc, Nat.sub_zero] at hc
  calc
    _ ≤ ∑ _ ∈ U, B ^ 2 := Finset.sum_le_sum fun n hn ↦ pow_le_pow_left₀ (norm_nonneg _) (hb n hn) 2
    _ = B ^ 2 * U.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (sq_nonneg _)

/-- Taking the positive integer root of the explicit divisor-power bound
gives a uniform divisor-count bound through a given cutoff. -/
theorem divisors_card_le_at_cutoff {n X r : ℕ} (hn : 0 < n) (hnX : n ≤ X) (hr : 0 < r) :
    (n.divisors.card : ℝ) ≤
      ((NumberTheory.Heilbronn.divisorPowerBoundConstant r : ℝ) * X) ^ (1 / (r : ℝ)) := by
  have hp : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have h :=
    (NumberTheory.Heilbronn.divisors_card_pow_le_explicit hn.ne' r).trans
      (Nat.mul_le_mul_left _ hnX)
  have hc :
    (n.divisors.card : ℝ) ^ r ≤ (NumberTheory.Heilbronn.divisorPowerBoundConstant r : ℝ) * X := by
    exact_mod_cast h
  have hh := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) _) hc (one_div_nonneg.mpr hp.le)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hp.ne',
    Real.rpow_one] at hh
  exact hh

/-- In the long amplified interval, count large samples of the original
polynomial using the explicit divisor bound for the coefficients of its power. -/
theorem long_poly_power_count {q X k m : ℕ} [NeZero q] (S : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 X)
    (hX : 0 < X) (hm : 0 < m) {T A σ : ℝ} (hT : 1 ≤ T) (hlo : 7 / 10 ≤ σ) (hhi : σ ≤ 4 / 5)
    (hl : ((q : ℝ) * T) ^ ((1 - 15 * (1 - σ) / (3 + 5 * σ)) / (2 * σ - 1)) ≤ (X ^ k : ℕ))
    (hu : ((X ^ k : ℕ) : ℝ) ≤ ((q : ℝ) * T) ^ (15 / (2 * (3 + 5 * σ))))
    (H : DirichletCharacter ℂ q → Finset ℝ) (hH : ∀ χ, ∀ t ∈ H χ, |t| + 1 / 2 ≤ T)
    (hsep : ∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 1 ≤ |s - t|) (a : ℕ → ℂ) (hA : 0 ≤ A)
    (ha : ∀ n ∈ S, ‖a n‖ ≤ A)
    (hlarge :
      ∀ χ, ∀ t ∈ H χ, (X : ℝ) ^ σ ≤ ‖hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) t‖) :
    let D :=
      ((NumberTheory.Heilbronn.divisorPowerBoundConstant m : ℝ) * (X ^ k : ℕ)) ^ (1 / (m : ℝ))
    (∑ χ, (H χ).card : ℕ) ≤
      (576 * Real.pi * ((D * A) ^ k) ^ 2 * (1 + Real.log (X ^ k : ℕ))) *
        ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ)) := by
  intro D
  have hD : 0 ≤ D := Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
  obtain ⟨U, hU, b, hb, he⟩ :=
    exists_poly_power_coeff_le (q := q) S hS hX a hA hD ha k
      (fun n hn ↦ divisors_card_le_at_cutoff (Finset.mem_Ioc.mp hn).1 (Finset.mem_Ioc.mp hn).2 hm)
  refine
    long_unit_separated_count U hU hT (pow_pos hX k) hlo hhi hl hu H hH hsep b (sq_nonneg _)
      (coeff_energy_of_norm_le hU hb) ?_
  intro χ t ht
  rw [he, norm_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    mul_comm (k : ℝ), Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hlarge χ t ht) k

/-- The logarithmic sampling loss is bounded by a power of the
conductor-height product with any positive exponent. -/
theorem log_sampling_loss_le {L Q δ : ℝ} (hL : 1 ≤ L) (hLQ : L ≤ Q) (hδ : 0 < δ) :
    1 + Real.log L ≤ (1 + 1 / δ) * Q ^ δ := by
  have hQ := hL.trans hLQ
  have hQ₀ := zero_lt_one.trans_le hQ
  have he := Real.add_one_le_exp (δ * Real.log Q)
  rw [mul_comm δ, ← Real.rpow_def_of_pos hQ₀] at he
  have hl : Real.log Q ≤ Q ^ δ / δ := by
    apply (le_div_iff₀ hδ).2
    linarith only [he]
  have hpow := Real.one_le_rpow hQ hδ.le
  rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
  exact add_le_add hpow ((Real.log_le_log (zero_lt_one.trans_le hL) hLQ).trans hl)

/-- Raise the divisor factor to the power required by the squared
coefficient energy. Its length-dependent exponent is at most `δ`. -/
theorem powered_divisor_loss_le {L Q B A δ : ℝ} {k m : ℕ} (hL : 1 ≤ L) (hLQ : L ≤ Q) (hB : 0 ≤ B)
    (hk : (2 * k : ℝ) / m ≤ δ) :
    ((((B * L) ^ (1 / (m : ℝ)) * A) ^ k) ^ 2) ≤ (((B ^ (1 / (m : ℝ)) * A) ^ k) ^ 2) * Q ^ δ := by
  have he : 0 ≤ (2 * k : ℝ) / m :=
    div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hpow : L ^ ((2 * k : ℝ) / m) ≤ Q ^ δ :=
    (Real.rpow_le_rpow (zero_le_one.trans hL) hLQ he).trans
      (Real.rpow_le_rpow_of_exponent_le (hL.trans hLQ) hk)
  rw [Real.mul_rpow hB (zero_le_one.trans hL)]
  calc
    _ = (((B ^ (1 / (m : ℝ)) * A) ^ k) ^ 2) * L ^ ((2 * k : ℝ) / m) := by
      rw [← mul_right_comm, mul_pow, mul_pow, ← pow_mul (L ^ (1 / (m : ℝ))), ←
        Real.rpow_mul_natCast (zero_le_one.trans hL)]
      have hex : (1 / (m : ℝ)) * ((k * 2 : ℕ) : ℝ) = (2 * k : ℝ) / m := by
        simp only [Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [hex]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (sq_nonneg _)

/-- Absorb the length dependence in the long amplified count into a power
loss `4 * δ` when `m` is large enough relative to the amplification exponent. -/
theorem long_poly_count_with_loss {q X k m : ℕ} [NeZero q] (S : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 X)
    (hX : 0 < X) (hm : 0 < m) {T A σ δ : ℝ} (hT : 1 ≤ T) (hlo : 7 / 10 ≤ σ) (hhi : σ ≤ 4 / 5)
    (hδ : 0 < δ) (hk : (2 * k : ℝ) / m ≤ δ)
    (hl : ((q : ℝ) * T) ^ ((1 - 15 * (1 - σ) / (3 + 5 * σ)) / (2 * σ - 1)) ≤ (X ^ k : ℕ))
    (hu : ((X ^ k : ℕ) : ℝ) ≤ ((q : ℝ) * T) ^ (15 / (2 * (3 + 5 * σ))))
    (H : DirichletCharacter ℂ q → Finset ℝ) (hH : ∀ χ, ∀ t ∈ H χ, |t| + 1 / 2 ≤ T)
    (hsep : ∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 1 ≤ |s - t|) (a : ℕ → ℂ) (hA : 0 ≤ A)
    (ha : ∀ n ∈ S, ‖a n‖ ≤ A)
    (hlarge :
      ∀ χ, ∀ t ∈ H χ, (X : ℝ) ^ σ ≤ ‖hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) t‖) :
    let B : ℝ := NumberTheory.Heilbronn.divisorPowerBoundConstant m
    (∑ χ, (H χ).card : ℕ) ≤
      (576 * Real.pi * ((B ^ (1 / (m : ℝ)) * A) ^ k) ^ 2 * (1 + 1 / δ)) *
        ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + 4 * δ) := by
  intro B
  let Q : ℝ := (q : ℝ) * T
  let L : ℝ := (X ^ k : ℕ)
  have hQ : 1 ≤ Q :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne q))) hT
  have hL : 1 ≤ L := Nat.one_le_cast.mpr (pow_pos hX k)
  have hex : 15 / (2 * (3 + 5 * σ)) ≤ (2 : ℝ) := by
    apply (div_le_iff₀ (show 0 < 2 * (3 + 5 * σ) by linarith only [hlo])).2
    linarith only [hlo, hhi]
  have hLQ : L ≤ Q ^ (2 : ℝ) := hu.trans (Real.rpow_le_rpow_of_exponent_le hQ hex)
  have hd :=
    powered_divisor_loss_le (k := k) (A := A) hL hLQ
      (Nat.cast_nonneg (NumberTheory.Heilbronn.divisorPowerBoundConstant m)) hk
  have hlog := log_sampling_loss_le hL hLQ hδ
  have hc :=
    mul_le_mul hd hlog (add_nonneg zero_le_one (Real.log_nonneg hL))
      (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Real.rpow_nonneg (zero_le_one.trans hQ) _) _))
  have hc' :=
    mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 576) Real.pi_pos.le)
  have hcount := long_poly_power_count S hS hX hm hT hlo hhi hl hu H hH hsep a hA ha hlarge
  refine hcount.trans ?_
  have h :=
    mul_le_mul_of_nonneg_right hc' (Real.rpow_nonneg (zero_le_one.trans hQ) ((30 / 13) * (1 - σ)))
  convert h using 1
  · ring
  · rw [← Real.rpow_mul (zero_le_one.trans hQ),
      show (30 / 13) * (1 - σ) + 4 * δ = 2 * δ + 2 * δ + (30 / 13) * (1 - σ) by ring,
      Real.rpow_add (zero_lt_one.trans_le hQ), Real.rpow_add (zero_lt_one.trans_le hQ)]
    ring

/-- For bounded amplification orders the long-interval sample count has a
single constant independent of the modulus, height and chosen order. -/
theorem exists_uniform_long_poly_count (K : ℕ) {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {q X k : ℕ} [NeZero q] (S : Finset ℕ) (_hS : S ⊆ Finset.Ioc 0 X) (_hX : 0 < X)
          (_hk : k ≤ K) {T σ : ℝ} (_hT : 1 ≤ T) (_hlo : 7 / 10 ≤ σ) (_hhi : σ ≤ 4 / 5)
          (_hl : ((q : ℝ) * T) ^ ((1 - 15 * (1 - σ) / (3 + 5 * σ)) / (2 * σ - 1)) ≤ (X ^ k : ℕ))
          (_hu : ((X ^ k : ℕ) : ℝ) ≤ ((q : ℝ) * T) ^ (15 / (2 * (3 + 5 * σ))))
          (H : DirichletCharacter ℂ q → Finset ℝ) (_hH : ∀ χ, ∀ t ∈ H χ, |t| + 1 / 2 ≤ T)
          (_hsep : ∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 1 ≤ |s - t|) (a : ℕ → ℂ)
          (_ha : ∀ n ∈ S, ‖a n‖ ≤ A)
          (_hlarge :
            ∀ χ, ∀ t ∈ H χ, (X : ℝ) ^ σ ≤ ‖hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) t‖),
          (∑ χ, (H χ).card : ℕ) ≤ C * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε) := by
  let δ := ε / 4
  have hδ : 0 < δ := by
    dsimp only [δ]; exact div_pos hε zero_lt_four
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * K : ℝ) / δ)
  have hm₀ : 0 < m :=
    Nat.cast_pos.mp
      (lt_of_le_of_lt (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hδ.le) hm)
  let B : ℝ := NumberTheory.Heilbronn.divisorPowerBoundConstant m
  let b := B ^ (1 / (m : ℝ)) * A
  let M := max 1 b
  have hb : 0 ≤ b := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hA
  have hM : 1 ≤ M := le_max_left _ _
  have hc := mul_nonneg (by norm_num only : (0 : ℝ) ≤ 576) Real.pi_pos.le
  have hd := add_nonneg zero_le_one (div_nonneg zero_le_one hδ.le)
  refine
    ⟨576 * Real.pi * (M ^ K) ^ 2 * (1 + 1 / δ), mul_nonneg (mul_nonneg hc (sq_nonneg _)) hd, ?_⟩
  intro q X k _ S hS hX hk T σ hT hlo hhi hl hu H hH hsep a ha hlarge
  have hmk : (2 * k : ℝ) / m ≤ δ := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hm₀)).2
    have hKm := (div_le_iff₀ hδ).1 hm.le
    exact
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (by norm_num only)).trans
        (hKm.trans_eq (mul_comm _ _))
  have hcount :=
    long_poly_count_with_loss S hS hX hm₀ hT hlo hhi hδ hmk hl hu H hH hsep a hA ha hlarge
  have he : 4 * δ = ε := by
    dsimp only [δ]; ring
  rw [he] at hcount
  have hp : b ^ k ≤ M ^ K :=
    (pow_le_pow_left₀ hb (le_max_right _ _) k).trans (pow_le_pow_right₀ hM hk)
  refine
    hcount.trans
      (mul_le_mul_of_nonneg_right ?_
        (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg q) (zero_le_one.trans hT)) _))
  exact
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hb _) hp 2) hc) hd

/-- The large-value count over the amplification interval needs external
estimates only in the short and middle ranges. The long range follows from
the fixed-level mean-square estimate with a uniform constant. -/
theorem exists_amplified_poly_count {A η ε : ℝ} (hA : 0 ≤ A) (hη : 0 < η) (hε : 0 < ε) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {q X : ℕ} [NeZero q] (S : Finset ℕ) (_hS : S ⊆ Finset.Ioc 0 X) {T σ : ℝ} (_hT : 1 ≤ T)
          (_hQ : 1 < (q : ℝ) * T) (_hlo : 7 / 10 ≤ σ) (_hhi : σ ≤ 4 / 5)
          (_hXlow : ((q : ℝ) * T) ^ η ≤ X) (_hXhigh : (X : ℝ) ≤ ((q : ℝ) * T) ^ (1 / 2 : ℝ))
          (H : DirichletCharacter ℂ q → Finset ℝ) (_hH : ∀ χ, ∀ t ∈ H χ, |t| + 1 / 2 ≤ T)
          (_hsep : ∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 1 ≤ |s - t|) (a : ℕ → ℂ)
          (_ha : ∀ n ∈ S, ‖a n‖ ≤ A)
          (_hlarge :
            ∀ χ, ∀ t ∈ H χ, (X : ℝ) ^ σ ≤ ‖hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) t‖)
          {B : ℝ}
          (_hsmall :
            ∀ k : ℕ,
              0 < k →
                k ≤ max 2 ⌈1 / η⌉₊ →
                ((q : ℝ) * T) ^ (5 / (3 + 5 * σ)) ≤ (X : ℝ) ^ k →
                (X : ℝ) ^ k ≤
                  ((q : ℝ) * T) ^ (min 1 (75 * (1 - σ) / ((3 + 5 * σ) * (18 - 20 * σ)))) →
                (∑ χ, (H χ).card : ℕ) ≤ B * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε)),
          (∑ χ, (H χ).card : ℕ) ≤ max B C * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε) := by
  obtain ⟨C, hC, hlong⟩ := exists_uniform_long_poly_count (max 2 ⌈1 / η⌉₊) hA hε
  refine ⟨C, hC, ?_⟩
  intro q X _ S hS T σ hT hQ hlo hhi hXlow hXhigh H hH hsep a ha hlarge B hsmall
  have hd : 0 < 3 + 5 * σ := by linarith only [hlo]
  have ha₀ : (2 / 3 : ℝ) ≤ 5 / (3 + 5 * σ) := (le_div_iff₀ hd).2 (by linarith only [hhi])
  have ha₁ : (5 : ℝ) / (3 + 5 * σ) ≤ 1 := (div_le_iff₀ hd).2 (by linarith only [hlo])
  obtain ⟨k, hk, hkmax, hkl, hku⟩ := exists_bounded_amplified_length hQ hη ha₀ ha₁ hXlow hXhigh
  have hpow := Real.rpow_nonneg (zero_lt_one.trans hQ).le ((30 / 13) * (1 - σ) + ε)
  by_cases hcut :
    (X : ℝ) ^ k ≤ ((q : ℝ) * T) ^ (min 1 (75 * (1 - σ) / ((3 + 5 * σ) * (18 - 20 * σ))))
  · exact (hsmall k hk hkmax hkl hcut).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)
  have hcut' :=
    (Real.rpow_le_rpow_of_exponent_le hQ.le (mean_value_cutoff_le hlo hhi)).trans
      (le_of_not_ge hcut)
  rw [show 3 * (5 / (3 + 5 * σ)) / 2 = 15 / (2 * (3 + 5 * σ))
      by
      rw [mul_div_assoc, div_div]
      ring_nf] at hku
  have hX : 0 < X :=
    Nat.cast_pos.mp ((Real.rpow_pos_of_pos (zero_lt_one.trans hQ) η).trans_le hXlow)
  rw [← Nat.cast_pow] at hcut' hku
  exact
    (hlong S hS hX hkmax hT hlo hhi hcut' hku H hH hsep a ha hlarge).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow)

/-- For the full modulus divisor, the third and fourth large-value terms
are bounded by the second once the powered length reaches `(q*T)^(5/6)`. -/
theorem full_divisor_terms_le {q T L σ : ℝ} (hq : 0 < q) (hT : 1 ≤ T) (hQ : 1 ≤ q * T)
    (hl : (q * T) ^ (5 / 6 : ℝ) ≤ L) :
    L ^ (2 - 2 * σ) + q * q ^ (-1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ) +
        q * q ^ (1 / 3 : ℝ) * T * L ^ (2 - 4 * σ) +
        q * T * L ^ ((12 - 20 * σ) / 5) ≤
      3 * ((q * T) ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ) + L ^ (2 - 2 * σ)) := by
  have hT₀ := zero_lt_one.trans_le hT
  have hL₁ := (Real.one_le_rpow hQ (by norm_num only : (0 : ℝ) ≤ 5 / 6)).trans hl
  have hL := zero_lt_one.trans_le hL₁
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (mul_pos hq hT₀) _) hl
  rw [Real.log_rpow (mul_pos hq hT₀), Real.log_mul hq.ne' hT₀.ne'] at hlog
  have hsecond : q * q ^ (-1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = (q * T) ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow hq.le hT₀.le]
    nth_rewrite 1 [← Real.rpow_one q]
    rw [← Real.rpow_add hq]
    norm_num only
  let M := (q * T) ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ)
  have hprod := mul_pos hq hT₀
  have hM : 0 < M := mul_pos (Real.rpow_pos_of_pos hprod _) (Real.rpow_pos_of_pos hL _)
  have hlogM : Real.log M = (1 / 2) * (Real.log q + Real.log T) + (3 - 4 * σ) * Real.log L := by
    dsimp only [M]
    rw [Real.log_mul (Real.rpow_pos_of_pos hprod _).ne' (Real.rpow_pos_of_pos hL _).ne',
      Real.log_rpow hprod, Real.log_mul hq.ne' hT₀.ne', Real.log_rpow hL]
  have hthird : q * q ^ (1 / 3 : ℝ) * T * L ^ (2 - 4 * σ) ≤ M := by
    have hc := Real.rpow_pos_of_pos hq (1 / 3)
    have hb := mul_pos hq hc
    have ht := mul_pos hb hT₀
    apply (Real.log_le_log_iff (mul_pos ht (Real.rpow_pos_of_pos hL _)) hM).mp
    rw [Real.log_mul ht.ne' (Real.rpow_pos_of_pos hL _).ne', Real.log_mul hb.ne' hT₀.ne',
      Real.log_mul hq.ne' hc.ne', Real.log_rpow hq, Real.log_rpow hL, hlogM]
    linarith only [hlog, Real.log_nonneg hT]
  have hfourth : q * T * L ^ ((12 - 20 * σ) / 5) ≤ M := by
    apply (Real.log_le_log_iff (mul_pos hprod (Real.rpow_pos_of_pos hL _)) hM).mp
    rw [Real.log_mul hprod.ne' (Real.rpow_pos_of_pos hL _).ne', Real.log_mul hq.ne' hT₀.ne',
      Real.log_rpow hL, hlogM]
    linarith only [hlog]
  rw [hsecond]
  change _ + M + _ + _ ≤ 3 * (M + _)
  linarith only [hthird, hfourth, Real.rpow_nonneg hL.le (2 - 2 * σ)]

/-- In the middle interval the four-term estimate at the full modulus
implies the uniform lower-strip exponent with an explicit factor six. -/
theorem middle_of_four_terms_30_13 {q T L σ C V : ℝ} (hq : 1 ≤ q) (hT : 1 ≤ T) (hlo : 7 / 10 ≤ σ)
    (hhi : σ ≤ 4 / 5) (hC : 0 ≤ C) (hl : (q * T) ^ (5 / 6 : ℝ) ≤ L)
    (hu : L ≤ (q * T) ^ (75 * (1 - σ) / ((3 + 5 * σ) * (18 - 20 * σ))))
    (hV :
      V ≤
        C *
          (L ^ (2 - 2 * σ) + q * q ^ (-1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ) +
            q * q ^ (1 / 3 : ℝ) * T * L ^ (2 - 4 * σ) +
            q * T * L ^ ((12 - 20 * σ) / 5))) :
    V ≤ (6 * C) * (q * T) ^ ((30 / 13) * (1 - σ)) := by
  have hQ := one_le_mul_of_one_le_of_one_le hq hT
  have hs := full_divisor_terms_le (σ := σ) (zero_lt_one.trans_le hq) hT hQ hl
  have hm :=
    middle_length_bound_30_13 hQ hlo hhi (show 0 ≤ 3 * C from mul_nonneg (by norm_num only) hC) hl
      hu (hV.trans ((mul_le_mul_of_nonneg_left hs hC).trans_eq (by ring)))
  simpa only [← mul_assoc, show (2 : ℝ) * 3 = 6 by norm_num only] using hm

/-- A single divisor-indexed four-term estimate suffices below the long
cutoff. In the short range use a covering divisor and in the middle range
use the full modulus. The common loss factor is at most six. -/
theorem below_long_cutoff_of_four_terms {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hs : ∀ p ∈ q.primeFactors, p ≤ T) {L σ C V : ℝ} (hlo : 7 / 10 ≤ σ) (hhi : σ ≤ 4 / 5)
    (hC : 0 ≤ C) (hl : ((q : ℝ) * T) ^ (5 / (3 + 5 * σ)) ≤ L)
    (hu : L ≤ ((q : ℝ) * T) ^ (min 1 (75 * (1 - σ) / ((3 + 5 * σ) * (18 - 20 * σ)))))
    (hfour :
      ∀ d : ℕ,
        d ∣ q →
          V ≤
            C *
              (L ^ (2 - 2 * σ) +
                q * (d : ℝ) ^ (-1 / 2 : ℝ) * (T : ℝ) ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ) +
                q * (d : ℝ) ^ (1 / 3 : ℝ) * T * L ^ (2 - 4 * σ) +
                q * T * L ^ ((12 - 20 * σ) / 5))) :
    V ≤ (6 * C) * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ)) := by
  have hq₁ : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hT₁ : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
  have hQ := one_le_mul_of_one_le_of_one_le hq₁ hT₁
  by_cases h : L ≤ ((q : ℝ) * T) ^ (5 / 6 : ℝ)
  · refine
      (smooth_short_of_four_terms_30_13 hq hT hs hlo hhi hC hl h (fun d hd _ _ ↦ hfour d hd)).trans
        ?_
    exact
      mul_le_mul_of_nonneg_right (by linarith only [hC]) (Real.rpow_nonneg (zero_le_one.trans hQ) _)
  exact
    middle_of_four_terms_30_13 hq₁ hT₁ hlo hhi hC (le_of_not_ge h)
      (hu.trans (Real.rpow_le_rpow_of_exponent_le hQ (min_le_right _ _))) (hfour q dvd_rfl)

/-- For smooth moduli with integer height, the amplified count follows from
the divisor-indexed four-term estimate below the long cutoff. -/
theorem exists_smooth_poly_count {A η ε : ℝ} (hA : 0 ≤ A) (hη : 0 < η) (hε : 0 < ε) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {q T X : ℕ} [NeZero q] (S : Finset ℕ) (_hS : S ⊆ Finset.Ioc 0 X) (_hT : 0 < T)
          (_hs : ∀ p ∈ q.primeFactors, p ≤ T) (_hQ : 1 < (q : ℝ) * T) {σ : ℝ} (_hlo : 7 / 10 ≤ σ)
          (_hhi : σ ≤ 4 / 5) (_hXlow : ((q : ℝ) * T) ^ η ≤ X)
          (_hXhigh : (X : ℝ) ≤ ((q : ℝ) * T) ^ (1 / 2 : ℝ)) (H : DirichletCharacter ℂ q → Finset ℝ)
          (_hH : ∀ χ, ∀ t ∈ H χ, |t| + 1 / 2 ≤ T)
          (_hsep : ∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 1 ≤ |s - t|) (a : ℕ → ℂ)
          (_ha : ∀ n ∈ S, ‖a n‖ ≤ A)
          (_hlarge :
            ∀ χ, ∀ t ∈ H χ, (X : ℝ) ^ σ ≤ ‖hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) t‖)
          {B : ℝ} (_hB : 0 ≤ B)
          (_hfour :
            ∀ k : ℕ,
              0 < k →
                k ≤ max 2 ⌈1 / η⌉₊ →
                ((q : ℝ) * T) ^ (5 / (3 + 5 * σ)) ≤ (X : ℝ) ^ k →
                (X : ℝ) ^ k ≤
                  ((q : ℝ) * T) ^ (min 1 (75 * (1 - σ) / ((3 + 5 * σ) * (18 - 20 * σ)))) →
                ∀ d : ℕ,
                  d ∣ q →
                    (∑ χ, (H χ).card : ℕ) ≤
                      B * ((q : ℝ) * T) ^ ε *
                        (((X : ℝ) ^ k) ^ (2 - 2 * σ) +
                          q * (d : ℝ) ^ (-1 / 2 : ℝ) * (T : ℝ) ^ (1 / 2 : ℝ) *
                            ((X : ℝ) ^ k) ^ (3 - 4 * σ) +
                          q * (d : ℝ) ^ (1 / 3 : ℝ) * T * ((X : ℝ) ^ k) ^ (2 - 4 * σ) +
                          q * T * ((X : ℝ) ^ k) ^ ((12 - 20 * σ) / 5))),
          (∑ χ, (H χ).card : ℕ) ≤ max (6 * B) C * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ) + ε) := by
  obtain ⟨C, hC, hcount⟩ := exists_amplified_poly_count hA hη hε
  refine ⟨C, hC, ?_⟩
  intro q T X _ S hS hT hs hQ σ hlo hhi hXlow hXhigh H hH hsep a ha hlarge B hB hfour
  refine hcount S hS (Nat.one_le_cast.mpr hT) hQ hlo hhi hXlow hXhigh H hH hsep a ha hlarge ?_
  intro k hk hkmax hl hu
  have hQ₀ := zero_lt_one.trans hQ
  have he :=
    below_long_cutoff_of_four_terms (Nat.pos_of_ne_zero (NeZero.ne q)) hT hs hlo hhi
      (mul_nonneg hB (Real.rpow_nonneg hQ₀.le ε)) hl hu (hfour k hk hkmax hl hu)
  refine he.trans_eq ?_
  rw [Real.rpow_add hQ₀]
  ring

/-- At the balanced subdivision scale `P = L^(6/5)`, the three local
large-value terms, multiplied by the subdivision factor `Q/P`, are
bounded by three times the short-range term in CGL equation (3.1). -/
theorem balanced_subdivision_terms_le {L Q σ : ℝ} (hL : 1 ≤ L) (hQ : 0 ≤ Q) (hσ : σ ≤ 4 / 5) :
    let P := L ^ (6 / 5 : ℝ)
    Q / P *
        (L ^ (2 - 2 * σ) + P ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ) + P ^ (4 / 3 : ℝ) * L ^ (2 - 4 * σ)) ≤
      3 * (Q * L ^ ((12 - 20 * σ) / 5)) := by
  intro P
  have hp := zero_lt_one.trans_le hL
  have h₁ :=
    Real.rpow_le_rpow_of_exponent_le hL (show 2 - 2 * σ ≤ (18 - 20 * σ) / 5 by linarith only [hσ])
  have h₂ : P ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ) = L ^ ((18 - 20 * σ) / 5) := by
    dsimp only [P]
    rw [← Real.rpow_mul hp.le, ← Real.rpow_add hp]
    congr 1
    ring
  have h₃ : P ^ (4 / 3 : ℝ) * L ^ (2 - 4 * σ) = L ^ ((18 - 20 * σ) / 5) := by
    dsimp only [P]
    rw [← Real.rpow_mul hp.le, ← Real.rpow_add hp]
    congr 1
    ring
  have hsum :
    L ^ (2 - 2 * σ) + P ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ) + P ^ (4 / 3 : ℝ) * L ^ (2 - 4 * σ) ≤
      3 * L ^ ((18 - 20 * σ) / 5) := by
    rw [h₂, h₃]
    linarith only [h₁]
  refine (mul_le_mul_of_nonneg_left hsum (div_nonneg hQ (Real.rpow_nonneg hp.le _))).trans_eq ?_
  change Q / L ^ (6 / 5 : ℝ) * (3 * L ^ ((18 - 20 * σ) / 5)) = _
  calc
    _ = 3 * (Q * (L ^ ((18 - 20 * σ) / 5) / L ^ (6 / 5 : ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_sub hp, show (18 - 20 * σ) / 5 - 6 / 5 = (12 - 20 * σ) / 5 by ring]

/-- A subdivided three-term count at the balanced scale yields the short
smooth-modulus bound. It suffices to establish the local estimate for a
divisor whose interval contains the powered length. -/
theorem smooth_short_of_subdivision {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hs : ∀ p ∈ q.primeFactors, p ≤ T) {σ L C V : ℝ} (hlo : 7 / 10 ≤ σ) (hhi : σ ≤ 4 / 5)
    (hC : 0 ≤ C) (hl : ((q : ℝ) * T) ^ (5 / (3 + 5 * σ)) ≤ L) (hu : L ≤ ((q : ℝ) * T) ^ (5 / 6 : ℝ))
    (hlocal :
      ∀ d : ℕ,
        d ∣ q →
          (d : ℝ) ^ (5 / 6 : ℝ) ≤ L →
            L ≤ ((d : ℝ) * T) ^ (5 / 6 : ℝ) →
              let P := L ^ (6 / 5 : ℝ)
              V ≤
                C *
                  (((q : ℝ) * T) / P *
                    (L ^ (2 - 2 * σ) + P ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ) +
                      P ^ (4 / 3 : ℝ) * L ^ (2 - 4 * σ)))) :
    V ≤ (3 * C) * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ)) := by
  have hQ : 1 ≤ (q : ℝ) * T :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hq) (Nat.one_le_cast.mpr hT)
  have he : 0 ≤ 5 / (3 + 5 * σ) := div_nonneg (by norm_num only) (by linarith only [hlo])
  have hL := (Real.one_le_rpow hQ he).trans hl
  have h :=
    smooth_short_length_bound hq hT hs hlo (show 0 ≤ 3 * C from mul_nonneg (by norm_num only) hC) hl
      hu
      (fun d hd hdL hLT ↦
        (hlocal d hd hdL hLT).trans
          ((mul_le_mul_of_nonneg_left (balanced_subdivision_terms_le hL (zero_le_one.trans hQ) hhi)
                hC).trans_eq
            (by ring)))
  exact
    h.trans
      (mul_le_mul_of_nonneg_left (smooth_short_power_le hQ hlo hhi)
        (mul_nonneg (by norm_num only) hC))

/-- Cover sample heights in `[-T,T]` by half-open windows of width `u`.
A bound uniform in the window's left endpoint incurs at most `1 + 2*T/u`
windows, including a possible singleton at the upper endpoint. -/
theorem height_subdivision_count {ι : Type*} (W : Finset ι) (t : ι → ℝ) {T u B : ℝ} (hT : 0 ≤ T)
    (hu : 0 < u) (hB : 0 ≤ B) (ht : ∀ i ∈ W, |t i| ≤ T)
    (hcount : ∀ x : ℝ, ((W.filter (fun i ↦ x ≤ t i ∧ t i < x + u)).card : ℝ) ≤ B) :
    (W.card : ℝ) ≤ (1 + 2 * T / u) * B := by
  classical
  let g (i : ι) := ⌊(t i + T) / u⌋₊
  let J := Finset.range (⌊2 * T / u⌋₊ + 1)
  have hmap : ∀ i ∈ W, g i ∈ J := by
    intro i hi
    apply Finset.mem_range.mpr
    exact
      Nat.lt_succ_of_le
        (Nat.floor_mono
          (div_le_div_of_nonneg_right (by linarith only [(abs_le.mp (ht i hi)).2]) hu.le))
  have hfiber (j : ℕ) :
    (W.filter (fun i ↦ g i = j)).card ≤
      (W.filter (fun i ↦ j * u - T ≤ t i ∧ t i < j * u - T + u)).card := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hiW, hij⟩ := Finset.mem_filter.mp hi
    have hs : 0 ≤ (t i + T) / u := div_nonneg (by linarith only [(abs_le.mp (ht i hiW)).1]) hu.le
    have ha := Nat.floor_le hs
    have hb := Nat.lt_floor_add_one ((t i + T) / u)
    change ⌊(t i + T) / u⌋₊ = j at hij
    rw [hij] at ha hb
    refine Finset.mem_filter.mpr ⟨hiW, ?_, ?_⟩
    · have h := (le_div_iff₀ hu).mp ha
      linarith only [h]
    · have h := (div_lt_iff₀ hu).mp hb
      linarith only [h]
  have he := Finset.sum_fiberwise_of_maps_to hmap (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at he
  rw [← he]
  calc
    _ ≤ ∑ _ ∈ J, B :=
      Finset.sum_le_sum fun j _ ↦ (Nat.cast_le.mpr (hfiber j)).trans (hcount (j * u - T))
    _ = (J.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hB
      dsimp only [J]
      rw [Finset.card_range, Nat.cast_add, Nat.cast_one, add_comm 1]
      exact
        add_le_add_left
          (Nat.floor_le (div_nonneg (show 0 ≤ 2 * T from mul_nonneg zero_le_two hT) hu.le)) 1

/-- Translate a height window to the origin by multiplying each coefficient
by a unit-modulus exponential. This preserves every coefficient norm. -/
theorem hybrid_poly_time_shift (S : Finset ℕ) (a : ℕ → ℂ) (x t : ℝ) :
    hybridDirichletPoly S a (x + t) =
      hybridDirichletPoly S (fun n ↦ a n * Complex.exp ((-(x * Real.log n) : ℝ) * Complex.I))
        t := by
  simp only [hybridDirichletPoly]
  apply Finset.sum_congr rfl
  intro n _
  rw [add_mul, neg_add, Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc]

/-- The coefficient twist for a translated height window is isometric. -/
theorem norm_time_shift_coeff (a : ℂ) (n : ℕ) (x : ℝ) :
    ‖a * Complex.exp ((-(x * Real.log n) : ℝ) * Complex.I)‖ = ‖a‖ := by
  rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, Real.exp_zero, mul_one]

/-- The quotient by characters lifted from a divisor has index given by the
ratio of the two totients. The injection of the lift identifies its range
with the character group at the divisor. -/
theorem lifted_character_quotient_card {d q : ℕ} [NeZero d] [NeZero q] (hd : d ∣ q) :
    Nat.card ((DirichletCharacter ℂ q) ⧸ (DirichletCharacter.changeLevel (R := ℂ) hd).range) *
        d.totient =
      q.totient := by
  let f := DirichletCharacter.changeLevel (R := ℂ) hd
  have he : Nat.card f.range = Nat.card (DirichletCharacter ℂ d) :=
    (Nat.card_congr (Equiv.ofInjective f (DirichletCharacter.changeLevel_injective hd))).symm
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup f.range
  rw [he, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at h
  exact h.symm

/-- For a squarefree modulus the number of character cosets used in
subdivision is the totient of the complementary factor. -/
theorem lifted_character_quotient_squarefree {d q : ℕ} [NeZero d] [NeZero q] (hd : d ∣ q)
    (hs : Squarefree q) :
    Nat.card ((DirichletCharacter ℂ q) ⧸ (DirichletCharacter.changeLevel (R := ℂ) hd).range) =
      (q / d).totient := by
  have hq := Nat.mul_div_cancel' hd
  have hc := Nat.coprime_of_squarefree_mul (show Squarefree (d * (q / d)) by rwa [hq])
  have he := lifted_character_quotient_card hd
  have ht : q.totient = d.totient * (q / d).totient :=
    (congrArg Nat.totient hq).symm.trans (Nat.totient_mul hc)
  have hpos := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  exact Nat.eq_of_mul_eq_mul_right hpos (he.trans (ht.trans (mul_comm _ _)))

/-- For squarefree moduli, combining character cosets and height windows
costs at most `(q/d) * (1 + 2*T/u)` local counts. -/
theorem character_height_subdivision_count {ι : Type*} {d q : ℕ} [NeZero d] [NeZero q] (hd : d ∣ q)
    (hs : Squarefree q) (W : Finset ι) (χ : ι → DirichletCharacter ℂ q) (t : ι → ℝ) {T u B : ℝ}
    (hT : 0 ≤ T) (hu : 0 < u) (hB : 0 ≤ B) (ht : ∀ i ∈ W, |t i| ≤ T)
    (hcount :
      ∀ (j : (DirichletCharacter ℂ q) ⧸ (DirichletCharacter.changeLevel (R := ℂ) hd).range) (x : ℝ)
        (U : Finset ι),
        (∀ i ∈ U, i ∈ W ∧ QuotientGroup.mk (χ i) = j ∧ x ≤ t i ∧ t i < x + u) → (U.card : ℝ) ≤ B) :
    (W.card : ℝ) ≤ ((q / d : ℕ) : ℝ) * ((1 + 2 * T / u) * B) := by
  classical
  let G := (DirichletCharacter ℂ q) ⧸ (DirichletCharacter.changeLevel (R := ℂ) hd).range
  let _ : Fintype G := Fintype.ofFinite G
  let g (i : ι) : G := QuotientGroup.mk (χ i)
  have he :=
    Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ)
      (fun i (_ : i ∈ W) ↦ Finset.mem_univ (g i)) (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at he
  rw [← he]
  calc
    _ ≤ ∑ _ : G, (1 + 2 * T / u) * B :=
      Finset.sum_le_sum fun j _ ↦
        height_subdivision_count (W.filter (fun i ↦ g i = j)) t hT hu hB
          (fun i hi ↦ ht i (Finset.mem_filter.mp hi).1)
          (fun x ↦
            hcount j x _
              (by
                intro i hi
                obtain ⟨hj, hx⟩ := Finset.mem_filter.mp hi
                exact ⟨(Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2, hx⟩))
    _ = (Nat.card G : ℝ) * ((1 + 2 * T / u) * B) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card]
    _ ≤ _ := by
      rw [lifted_character_quotient_squarefree hd hs]
      exact
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le _))
          (mul_nonneg (add_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_two hT) hu.le)) hB)

/-- A character in the coset of `χ₀` factors uniquely as `χ₀` times a
character lifted from the divisor. -/
theorem exists_coset_character {d q : ℕ} [NeZero q] (hd : d ∣ q) {χ χ₀ : DirichletCharacter ℂ q}
    (h :
      (QuotientGroup.mk χ :
          (DirichletCharacter ℂ q) ⧸ (DirichletCharacter.changeLevel (R := ℂ) hd).range) =
        QuotientGroup.mk χ₀) :
    ∃! ψ : DirichletCharacter ℂ d, χ = χ₀ * DirichletCharacter.changeLevel hd ψ := by
  obtain ⟨ψ, hψ⟩ := QuotientGroup.eq_iff_div_mem.mp h
  refine ⟨ψ, ?_, ?_⟩
  · change χ = χ₀ * DirichletCharacter.changeLevel hd ψ
    rw [hψ, mul_comm χ₀, div_eq_mul_inv, mul_assoc, inv_mul_cancel, mul_one]
  · intro φ hφ
    apply DirichletCharacter.changeLevel_injective hd
    rw [hψ, hφ, mul_comm χ₀, div_eq_mul_inv, mul_assoc, mul_inv_cancel, mul_one]

/-- Moving from a character coset to the divisor replaces its representative
by a factor in the coefficients. Nonunits at the original level still vanish. -/
theorem hybrid_poly_lifted_character {d q : ℕ} (hd : d ∣ q) (S : Finset ℕ) (a : ℕ → ℂ)
    (χ₀ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ d) (t : ℝ) :
    hybridDirichletPoly S (fun n ↦ a n * (χ₀ * DirichletCharacter.changeLevel hd ψ) (n : ZMod q))
        t =
      hybridDirichletPoly S (fun n ↦ (a n * χ₀ (n : ZMod q)) * ψ (n : ZMod d)) t := by
  simp only [hybridDirichletPoly, MulChar.mul_apply]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : IsUnit (n : ZMod q)
  · have hc : Nat.Coprime n q := (ZMod.isUnit_iff_coprime _ _).mp hn
    have he := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd hc.isCoprime
    push_cast at he
    simp only [he, mul_assoc]
  · simp only [MulChar.map_nonunit χ₀ hn, zero_mul, mul_zero]

/-- A translated character coset uses one coefficient sequence for all
characters in the coset. The translation and representative do not
increase any coefficient norm. -/
theorem exists_coset_window_coeff {d q : ℕ} [NeZero q] (hd : d ∣ q) (S : Finset ℕ) (a : ℕ → ℂ)
    (χ₀ : DirichletCharacter ℂ q) (x : ℝ) :
    ∃ b : ℕ → ℂ,
      (∀ n, ‖b n‖ ≤ ‖a n‖) ∧
        ∀ (ψ : DirichletCharacter ℂ d) (t : ℝ),
          hybridDirichletPoly S
              (fun n ↦ a n * (χ₀ * DirichletCharacter.changeLevel hd ψ) (n : ZMod q)) (x + t) =
            hybridDirichletPoly S (fun n ↦ b n * ψ (n : ZMod d)) t := by
  refine
    ⟨fun n ↦ (a n * χ₀ (n : ZMod q)) * Complex.exp ((-(x * Real.log n) : ℝ) * Complex.I), ?_, ?_⟩
  · intro n
    rw [norm_time_shift_coeff, norm_mul]
    exact (mul_le_mul_of_nonneg_left (χ₀.norm_le_one _) (norm_nonneg _)).trans_eq (mul_one _)
  · intro ψ t
    rw [hybrid_poly_lifted_character, hybrid_poly_time_shift]
    apply congrArg (fun c ↦ hybridDirichletPoly S c t)
    funext n
    ring

/-- Apply a local large-value estimate at a divisor to each character coset
and height window. The transported samples have the same count, separation
and lower bound on polynomial values. -/
theorem count_of_divisor_window_bound {d q : ℕ} [NeZero d] [NeZero q] (hd : d ∣ q)
    (hs : Squarefree q) (S : Finset ℕ) (a : ℕ → ℂ) (W : Finset (DirichletCharacter ℂ q × ℝ))
    {T u B A V r : ℝ} (hT : 0 ≤ T) (hu : 0 < u) (hB : 0 ≤ B) (ha : ∀ n ∈ S, ‖a n‖ ≤ A)
    (ht : ∀ w ∈ W, |w.2| ≤ T) (hsep : ∀ w ∈ W, ∀ z ∈ W, w.1 = z.1 → w ≠ z → r ≤ |w.2 - z.2|)
    (hlarge : ∀ w ∈ W, V ≤ ‖hybridDirichletPoly S (fun n ↦ a n * w.1 (n : ZMod q)) w.2‖)
    (hlocal :
      ∀ (b : ℕ → ℂ) (U : Finset (DirichletCharacter ℂ d × ℝ)),
        (∀ n ∈ S, ‖b n‖ ≤ A) →
          (∀ w ∈ U, 0 ≤ w.2 ∧ w.2 < u) →
          (∀ w ∈ U, ∀ z ∈ U, w.1 = z.1 → w ≠ z → r ≤ |w.2 - z.2|) →
          (∀ w ∈ U, V ≤ ‖hybridDirichletPoly S (fun n ↦ b n * w.1 (n : ZMod d)) w.2‖) →
          (U.card : ℝ) ≤ B) :
    (W.card : ℝ) ≤ ((q / d : ℕ) : ℝ) * ((1 + 2 * T / u) * B) := by
  classical
  refine character_height_subdivision_count hd hs W Prod.fst Prod.snd hT hu hB ht ?_
  intro j x U hU
  obtain ⟨χ₀, hχ₀⟩ := QuotientGroup.mk_surjective j
  have he (w : U) :
    ∃ ψ : DirichletCharacter ℂ d, w.val.1 = χ₀ * DirichletCharacter.changeLevel hd ψ :=
    (exists_coset_character hd ((hU _ w.property).2.1.trans hχ₀.symm)).exists
  let f (w : U) : DirichletCharacter ℂ d × ℝ := ((he w).choose, w.val.2 - x)
  have hf (w : U) : w.val.1 = χ₀ * DirichletCharacter.changeLevel hd (f w).1 := (he w).choose_spec
  have hinj : Function.Injective f := by
    intro w z h
    apply Subtype.ext
    exact
      Prod.ext
        ((hf w).trans
          ((congrArg (fun v ↦ χ₀ * DirichletCharacter.changeLevel hd v.1) h).trans (hf z).symm))
        (sub_left_injective (congrArg Prod.snd h))
  obtain ⟨b, hb, hpoly⟩ := exists_coset_window_coeff hd S a χ₀ x
  have hc := hlocal b (U.attach.map ⟨f, hinj⟩) (fun n hn ↦ (hb n).trans (ha n hn)) ?_ ?_ ?_
  · simpa only [Finset.card_map, Finset.card_attach] using hc
  · intro w hw
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨_, _, h₁, h₂⟩ := hU _ v.property
    exact ⟨sub_nonneg.mpr h₁, (sub_lt_iff_lt_add).2 (h₂.trans_eq (add_comm x u))⟩
  · intro w hw z hz hsame hne
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hz
    change (f v).1 = (f y).1 at hsame
    have hχ : v.val.1 = y.val.1 := by rw [hf v, hf y, hsame]
    have hvy : v.val ≠ y.val := fun h ↦ hne (congrArg f (Subtype.ext h))
    change r ≤ |(v.val.2 - x) - (y.val.2 - x)|
    simpa only [sub_sub_sub_cancel_right] using
      hsep _ (hU _ v.property).1 _ (hU _ y.property).1 hχ hvy
  · intro w hw
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hw
    have h := hlarge _ (hU _ v.property).1
    rw [hf v] at h
    have hp := hpoly (f v).1 (f v).2
    rw [show x + (f v).2 = v.val.2 by
        dsimp only [f]; ring] at hp
    exact hp ▸ h

/-- At width `P/d ≤ T`, the character and height subdivision costs at most
three times the ratio of the original scale `q*T` to the local scale `P`. -/
theorem subdivision_factor_le {q d : ℕ} (hd : d ∣ q) (hd₀ : 0 < d) {T P : ℝ} (hP : 0 < P)
    (hPT : P ≤ d * T) : ((q / d : ℕ) : ℝ) * (1 + 2 * T / (P / d)) ≤ 3 * ((q : ℝ) * T / P) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd₀
  have hq : (d : ℝ) * ((q / d : ℕ) : ℝ) = q := by rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
  have hwin : P / d ≤ T := (div_le_iff₀ hdR).2 (hPT.trans_eq (mul_comm _ _))
  have hu : 0 < P / d := div_pos hP hdR
  have he : 1 + 2 * T / (P / d) ≤ 3 * T / (P / d) := by
    calc
      _ = (P / d + 2 * T) / (P / d) := by rw [add_div, div_self hu.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hwin]) hu.le
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_eq ?_
  rw [div_div_eq_mul_div]
  calc
    _ = 3 * (((d : ℝ) * ((q / d : ℕ) : ℝ)) * T / P) := by ring
    _ = _ := by rw [hq]

/-- For a smooth squarefree modulus, a local three-term bound at each
covering divisor implies the short-range large-value count. The factor nine
accounts for height windows and the three local terms. -/
theorem smooth_short_sample_count {q T : ℕ} [NeZero q] (hT : 0 < T) (hs : Squarefree q)
    (hsmooth : ∀ p ∈ q.primeFactors, p ≤ T) (S : Finset ℕ) (a : ℕ → ℂ)
    (W : Finset (DirichletCharacter ℂ q × ℝ)) {L σ C A V r : ℝ} (hlo : 7 / 10 ≤ σ) (hhi : σ ≤ 4 / 5)
    (hC : 0 ≤ C) (hl : ((q : ℝ) * T) ^ (5 / (3 + 5 * σ)) ≤ L) (hu : L ≤ ((q : ℝ) * T) ^ (5 / 6 : ℝ))
    (ha : ∀ n ∈ S, ‖a n‖ ≤ A) (ht : ∀ w ∈ W, |w.2| ≤ T)
    (hsep : ∀ w ∈ W, ∀ z ∈ W, w.1 = z.1 → w ≠ z → r ≤ |w.2 - z.2|)
    (hlarge : ∀ w ∈ W, V ≤ ‖hybridDirichletPoly S (fun n ↦ a n * w.1 (n : ZMod q)) w.2‖)
    (hlocal :
      ∀ (d : ℕ) [NeZero d],
        d ∣ q →
          (d : ℝ) ^ (5 / 6 : ℝ) ≤ L →
          L ≤ ((d : ℝ) * T) ^ (5 / 6 : ℝ) →
          ∀ (b : ℕ → ℂ) (U : Finset (DirichletCharacter ℂ d × ℝ)),
            (∀ n ∈ S, ‖b n‖ ≤ A) →
              (∀ w ∈ U, 0 ≤ w.2 ∧ w.2 < L ^ (6 / 5 : ℝ) / d) →
              (∀ w ∈ U, ∀ z ∈ U, w.1 = z.1 → w ≠ z → r ≤ |w.2 - z.2|) →
              (∀ w ∈ U, V ≤ ‖hybridDirichletPoly S (fun n ↦ b n * w.1 (n : ZMod d)) w.2‖) →
              (U.card : ℝ) ≤
                C *
                  (L ^ (2 - 2 * σ) + (L ^ (6 / 5 : ℝ)) ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ) +
                    (L ^ (6 / 5 : ℝ)) ^ (4 / 3 : ℝ) * L ^ (2 - 4 * σ))) :
    (W.card : ℝ) ≤ (9 * C) * ((q : ℝ) * T) ^ ((30 / 13) * (1 - σ)) := by
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have hQ :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast (α := ℝ).mpr hq) (Nat.one_le_cast.mpr hT)
  have hL : 1 ≤ L :=
    (Real.one_le_rpow hQ
          (div_nonneg (by norm_num only) (show 0 ≤ 3 + 5 * σ by linarith only [hlo]))).trans
      hl
  have hL₀ := zero_lt_one.trans_le hL
  let P := L ^ (6 / 5 : ℝ)
  have hP : 0 < P := Real.rpow_pos_of_pos hL₀ _
  have h :=
    smooth_short_of_subdivision hq hT hsmooth hlo hhi
      (show 0 ≤ 3 * C from mul_nonneg (by norm_num only) hC) hl hu (V := (W.card : ℝ))
      (fun d hd hdL hLT ↦ by
        have hd₀ := Nat.pos_of_dvd_of_pos hd hq
        let _ : NeZero d := ⟨hd₀.ne'⟩
        have hPT : P ≤ (d : ℝ) * T := by
          dsimp only [P]
          refine (Real.rpow_le_rpow hL₀.le hLT (by norm_num only)).trans_eq ?_
          rw [← Real.rpow_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
            show (5 / 6 : ℝ) * (6 / 5) = 1 by norm_num only, Real.rpow_one]
        let B :=
          C *
            (L ^ (2 - 2 * σ) + P ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ) +
              P ^ (4 / 3 : ℝ) * L ^ (2 - 4 * σ))
        have hB : 0 ≤ B := by
          exact
            mul_nonneg hC
              (add_nonneg
                (add_nonneg (Real.rpow_nonneg hL₀.le _)
                  (mul_nonneg (Real.rpow_nonneg hP.le _) (Real.rpow_nonneg hL₀.le _)))
                (mul_nonneg (Real.rpow_nonneg hP.le _) (Real.rpow_nonneg hL₀.le _)))
        have hw :=
          count_of_divisor_window_bound hd hs S a W (Nat.cast_nonneg T)
            (div_pos hP (Nat.cast_pos.mpr hd₀)) hB ha ht hsep hlarge (hlocal d hd hdL hLT)
        rw [← mul_assoc] at hw
        have hf := mul_le_mul_of_nonneg_right (subdivision_factor_le hd hd₀ hP hPT) hB
        refine hw.trans (hf.trans_eq ?_)
        dsimp only [B]
        ring)
  simpa only [← mul_assoc, show (3 : ℝ) * 3 = 9 by norm_num only] using h

/-- A fixed conductor fiber can be represented by primitive characters at
that conductor. The original modulus only contributes the principal-character
mask to the common coefficient sequence. -/
theorem count_conductor_fiber {d e : ℕ} [NeZero d] (hed : e ∣ d) (S : Finset ℕ) (a : ℕ → ℂ)
    (W : Finset (DirichletCharacter ℂ d × ℝ)) {u r A V B : ℝ} (he : ∀ w ∈ W, w.1.conductor = e)
    (ha : ∀ n ∈ S, ‖a n‖ ≤ A) (ht : ∀ w ∈ W, 0 ≤ w.2 ∧ w.2 < u)
    (hsep : ∀ w ∈ W, ∀ z ∈ W, w.1 = z.1 → w ≠ z → r ≤ |w.2 - z.2|)
    (hlarge : ∀ w ∈ W, V ≤ ‖hybridDirichletPoly S (fun n ↦ a n * w.1 (n : ZMod d)) w.2‖)
    (hlocal :
      ∀ (b : ℕ → ℂ) (U : Finset (DirichletCharacter ℂ e × ℝ)),
        (∀ n ∈ S, ‖b n‖ ≤ A) →
          (∀ w ∈ U, w.1.IsPrimitive) →
          (∀ w ∈ U, 0 ≤ w.2 ∧ w.2 < u) →
          (∀ w ∈ U, ∀ z ∈ U, w.1 = z.1 → w ≠ z → r ≤ |w.2 - z.2|) →
          (∀ w ∈ U, V ≤ ‖hybridDirichletPoly S (fun n ↦ b n * w.1 (n : ZMod e)) w.2‖) →
          (U.card : ℝ) ≤ B) :
    (W.card : ℝ) ≤ B := by
  classical
  have hprim (w : W) :
    ∃ ψ : DirichletCharacter ℂ e,
      ψ.IsPrimitive ∧ DirichletCharacter.changeLevel hed ψ = w.val.1 := by
    have hw := he _ w.property
    subst e
    exact
      ⟨w.val.1.primitiveCharacter, w.val.1.primitiveCharacter_isPrimitive,
        w.val.1.changeLevel_primitiveCharacter⟩
  let f (w : W) : DirichletCharacter ℂ e × ℝ := ((hprim w).choose, w.val.2)
  have hf (w : W) : DirichletCharacter.changeLevel hed (f w).1 = w.val.1 := (hprim w).choose_spec.2
  have hinj : Function.Injective f := by
    intro w z h
    apply Subtype.ext
    exact
      Prod.ext
        ((hf w).symm.trans
          ((congrArg (fun v ↦ DirichletCharacter.changeLevel hed v.1) h).trans (hf z)))
        (show (f w).2 = (f z).2 from congrArg Prod.snd h)
  let F : W ↪ DirichletCharacter ℂ e × ℝ := ⟨f, hinj⟩
  let b (n : ℕ) := a n * (1 : DirichletCharacter ℂ d) (n : ZMod d)
  have hb (n : ℕ) (hn : n ∈ S) : ‖b n‖ ≤ A := by
    dsimp only [b]
    rw [norm_mul]
    exact
      ((mul_le_mul_of_nonneg_left ((1 : DirichletCharacter ℂ d).norm_le_one _)
                (norm_nonneg _)).trans_eq
            (mul_one _)).trans
        (ha n hn)
  have hc := hlocal b (W.attach.map F) hb ?_ ?_ ?_ ?_
  · simpa only [Finset.card_map, Finset.card_attach] using hc
  · intro w hw
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hw
    exact (hprim v).choose_spec.1
  · intro w hw
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hw
    exact ht _ v.property
  · intro w hw z hz hsame hne
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hz
    change (f v).1 = (f y).1 at hsame
    have hχ : v.val.1 = y.val.1 := by rw [← hf v, ← hf y, hsame]
    exact hsep _ v.property _ y.property hχ (fun h ↦ hne (congrArg f (Subtype.ext h)))
  · intro w hw
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hw
    have hp := hybrid_poly_lifted_character hed S a 1 (f v).1 v.val.2
    rw [one_mul, hf v] at hp
    exact hp ▸ hlarge _ v.property

/-- Sum local primitive counts over the conductor divisors of the original modulus. -/
theorem count_of_primitive_window_bounds {d : ℕ} [NeZero d] (S : Finset ℕ) (a : ℕ → ℂ)
    (W : Finset (DirichletCharacter ℂ d × ℝ)) {u r A V : ℝ} (B : ℕ → ℝ) (ha : ∀ n ∈ S, ‖a n‖ ≤ A)
    (ht : ∀ w ∈ W, 0 ≤ w.2 ∧ w.2 < u) (hsep : ∀ w ∈ W, ∀ z ∈ W, w.1 = z.1 → w ≠ z → r ≤ |w.2 - z.2|)
    (hlarge : ∀ w ∈ W, V ≤ ‖hybridDirichletPoly S (fun n ↦ a n * w.1 (n : ZMod d)) w.2‖)
    (hlocal :
      ∀ e ∈ d.divisors,
        ∀ (b : ℕ → ℂ) (U : Finset (DirichletCharacter ℂ e × ℝ)),
          (∀ n ∈ S, ‖b n‖ ≤ A) →
            (∀ w ∈ U, w.1.IsPrimitive) →
            (∀ w ∈ U, 0 ≤ w.2 ∧ w.2 < u) →
            (∀ w ∈ U, ∀ z ∈ U, w.1 = z.1 → w ≠ z → r ≤ |w.2 - z.2|) →
            (∀ w ∈ U, V ≤ ‖hybridDirichletPoly S (fun n ↦ b n * w.1 (n : ZMod e)) w.2‖) →
            (U.card : ℝ) ≤ B e) :
    (W.card : ℝ) ≤ ∑ e ∈ d.divisors, B e := by
  classical
  let c (w : DirichletCharacter ℂ d × ℝ) := w.1.conductor
  have hmap (w : DirichletCharacter ℂ d × ℝ) (_ : w ∈ W) : c w ∈ d.divisors :=
    Nat.mem_divisors.mpr ⟨w.1.conductor_dvd_level, NeZero.ne d⟩
  have he := Finset.sum_fiberwise_of_maps_to (s := W) (g := c) hmap (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at he
  rw [← he]
  exact
    Finset.sum_le_sum fun e he ↦
      count_conductor_fiber (Nat.mem_divisors.mp he).1 S a (W.filter (fun w ↦ c w = e))
        (fun w hw ↦ (Finset.mem_filter.mp hw).2) ha (fun w hw ↦ ht w (Finset.mem_filter.mp hw).1)
        (fun w hw z hz ↦ hsep w (Finset.mem_filter.mp hw).1 z (Finset.mem_filter.mp hz).1)
        (fun w hw ↦ hlarge w (Finset.mem_filter.mp hw).1) (hlocal e he)

/-- A Hermitian matrix power has real trace equal to the sum of the
corresponding powers of its eigenvalues. -/
theorem hermitian_trace_pow_re {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ}
    (hG : G.IsHermitian) (k : ℕ) : (Matrix.trace (G ^ k)).re = ∑ i, hG.eigenvalues i ^ k := by
  calc
    _ =
        (Matrix.trace
            (Unitary.conjStarAlgAut ℂ _ hG.eigenvectorUnitary
              ((Matrix.diagonal (RCLike.ofReal ∘ hG.eigenvalues)) ^ k))).re :=
      by rw [map_pow, ← hG.spectral_theorem]
    _ = _ := by
      rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
        Matrix.diagonal_pow, Matrix.trace_diagonal]
      simp only [Complex.re_sum, Pi.pow_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Every eigenvalue of a positive semidefinite matrix has cube bounded
by the real trace of the cube. Applied to a Gram matrix, this gives the
spectral step in the cubic-moment large-value method. -/
theorem eigenvalue_cube_le_trace {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ}
    (hG : G.IsHermitian) (hn : ∀ i, 0 ≤ hG.eigenvalues i) (i : ι) :
    hG.eigenvalues i ^ 3 ≤ (Matrix.trace (G ^ 3)).re := by
  rw [hermitian_trace_pow_re hG]
  exact Finset.single_le_sum (fun j _ ↦ pow_nonneg (hn j) 3) (Finset.mem_univ i)

/-- For a rectangular sample matrix the cube of any row-Gram eigenvalue
is bounded by the real cubic trace of the column Gram matrix. -/
theorem gram_eigenvalue_cube_le_trace {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (M : Matrix ι κ ℂ) (i : ι) :
    (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues i ^ 3 ≤
      (Matrix.trace ((Matrix.conjTranspose M * M) ^ 3)).re := by
  rw [← Matrix.trace_mul_pow_comm_of_ne_zero M (Matrix.conjTranspose M) (by decide : 3 ≠ 0)]
  exact eigenvalue_cube_le_trace _ (Matrix.eigenvalues_self_mul_conjTranspose_nonneg M) i

/-- A common upper bound for the Hermitian eigenvalues bounds every
quadratic form by that bound times the squared input norm. -/
theorem hermitian_quadratic_le {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ}
    (hG : G.IsHermitian) {B : ℝ} (hB : ∀ i, hG.eigenvalues i ≤ B) (x : ι → ℂ) :
    (dotProduct (star x) (G.mulVec x)).re ≤ B * (dotProduct (star x) x).re := by
  let U : Matrix ι ι ℂ := hG.eigenvectorUnitary
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ hG.eigenvalues i)
  let y := (star U).mulVec x
  have hU : U * star U = 1 := Unitary.coe_mul_star_self hG.eigenvectorUnitary
  have hs : star y = Matrix.vecMul (star x) U := by
    dsimp only [y]
    rw [Matrix.star_mulVec, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have hnorm : dotProduct (star y) y = dotProduct (star x) x := by
    rw [hs]
    change dotProduct (Matrix.vecMul (star x) U) ((star U).mulVec x) = _
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
  have hdiag : G = U * D * star U := by
    conv_lhs => rw [hG.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have hform : dotProduct (star x) (G.mulVec x) = dotProduct (star y) (D.mulVec y) := by
    rw [hdiag, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hs]
  have hterm (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.normSq_apply]
    ring
  rw [hform, ← hnorm, dotProduct, dotProduct, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change (star (y i) * D.mulVec y i).re ≤ B * (star (y i) * y i).re
  have he : (star (y i) * D.mulVec y i).re = hG.eigenvalues i * (star (y i) * y i).re := by
    dsimp only [D]
    rw [Matrix.mulVec_diagonal, ← mul_left_comm, Complex.re_ofReal_mul]
  rw [he, hterm]
  exact mul_le_mul_of_nonneg_right (hB i) (sq_nonneg _)

/-- The number of rows taking values of magnitude at least `V` is
controlled by the cubic trace and the energy of the coefficient vector. -/
theorem matrix_large_rows_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℂ) (x : κ → ℂ) {V B : ℝ} (hV : 0 ≤ V) (hB : 0 ≤ B)
    (htrace : (Matrix.trace ((Matrix.conjTranspose M * M) ^ 3)).re ≤ B ^ 3)
    (hlarge : ∀ i, V ≤ ‖M.mulVec x i‖) : (Fintype.card ι : ℝ) * V ^ 2 ≤ B * ∑ j, ‖x j‖ ^ 2 := by
  let G := Matrix.conjTranspose M * M
  have hG := Matrix.isHermitian_conjTranspose_mul_self M
  have hn := Matrix.eigenvalues_conjTranspose_mul_self_nonneg M
  have he (i : κ) : hG.eigenvalues i ≤ B := by
    have hc := (eigenvalue_cube_le_trace hG hn i).trans htrace
    exact le_of_not_gt fun h ↦ (not_lt_of_ge hc) (pow_lt_pow_left₀ h hB (by decide))
  have hnorm (y : κ → ℂ) : (dotProduct (star y) y).re = ∑ j, ‖y j‖ ^ 2 := by
    rw [dotProduct, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (star (y j) * y j).re = _
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.normSq_apply]
    ring
  have hform : dotProduct (star x) (G.mulVec x) = dotProduct (star (M.mulVec x)) (M.mulVec x) := by
    rw [Matrix.star_mulVec]
    dsimp only [G]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  calc
    _ = ∑ _ : ι, V ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ ∑ i, ‖M.mulVec x i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ hV (hlarge i) 2
    _ = (dotProduct (star x) (G.mulVec x)).re := by
      rw [hform, dotProduct, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      change _ = (star (M.mulVec x i) * M.mulVec x i).re
      rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.normSq_apply]
      ring
    _ ≤ _ := (hermitian_quadratic_le hG he x).trans_eq (congrArg (B * ·) (hnorm x))

/-- Expand the cubic trace into the three cyclic matrix entries. -/
theorem trace_cube_eq_cycle_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) :
    Matrix.trace (G ^ 3) = ∑ i, ∑ j, ∑ k, G i j * (G j k * G k i) := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ', pow_two]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]

/-- The column Gram trace can be evaluated by the cyclic sum of row
correlations, each of which is a finite sum on the coefficient support. -/
theorem gram_trace_cube_eq_correlations {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℂ) :
    Matrix.trace ((Matrix.conjTranspose M * M) ^ 3) =
      ∑ i,
        ∑ j,
          ∑ k,
            (∑ n, M i n * star (M j n)) *
              ((∑ n, M j n * star (M k n)) * (∑ n, M k n * star (M i n))) := by
  classical
  rw [Matrix.trace_mul_pow_comm_of_ne_zero (Matrix.conjTranspose M) M (by decide : 3 ≠ 0),
    trace_cube_eq_cycle_sum]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- A cubic bound on the cyclic row correlations controls the count of
large matrix samples without an eigenvalue hypothesis. -/
theorem large_rows_of_correlations {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ)
    (x : κ → ℂ) {V B : ℝ} (hV : 0 ≤ V) (hB : 0 ≤ B)
    (hcycle :
      (∑ i,
            ∑ j,
              ∑ k,
                (∑ n, M i n * star (M j n)) *
                  ((∑ n, M j n * star (M k n)) * (∑ n, M k n * star (M i n)))).re ≤
        B ^ 3)
    (hlarge : ∀ i, V ≤ ‖M.mulVec x i‖) : (Fintype.card ι : ℝ) * V ^ 2 ≤ B * ∑ j, ‖x j‖ ^ 2 := by
  classical
  apply matrix_large_rows_le M x hV hB _ hlarge
  rwa [gram_trace_cube_eq_correlations]

/-- The matrix row for character and height `v` evaluates the polynomial
with an optional cutoff weight `w` on each column. -/
noncomputable def dirichletSampleMatrix {q : ℕ} (S : Finset ℕ)
    (W : Finset (DirichletCharacter ℂ q × ℝ)) (w : ℕ → ℂ) : Matrix W S ℂ := fun v n ↦
  w n * v.val.1 (n.val : ZMod q) * Complex.exp ((-(v.val.2 * Real.log n.val) : ℝ) * Complex.I)

/-- Matrix multiplication evaluates the weighted Dirichlet polynomial at each sample. -/
private theorem dirichlet_sample_mulVec {q : ℕ} (S : Finset ℕ)
    (W : Finset (DirichletCharacter ℂ q × ℝ)) (w a : ℕ → ℂ) (v : W) :
    (dirichletSampleMatrix S W w).mulVec (fun n ↦ a n.val) v =
      hybridDirichletPoly S (fun n ↦ (w n * a n) * v.val.1 (n : ZMod q)) v.val.2 := by
  simp only [Matrix.mulVec, dotProduct, dirichletSampleMatrix, hybridDirichletPoly,
    Finset.univ_eq_attach]
  rw [Finset.sum_attach S
      (fun n ↦
        w n * v.val.1 (n : ZMod q) * Complex.exp ((-(v.val.2 * Real.log n) : ℝ) * Complex.I) * a n)]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- A bound on the cubic trace of the weighted Dirichlet sample matrix
gives the large-value count on the original finite set. -/
theorem dirichlet_count_of_cubic_trace {q : ℕ} (S : Finset ℕ)
    (W : Finset (DirichletCharacter ℂ q × ℝ)) (w a : ℕ → ℂ) {V B : ℝ} (hV : 0 ≤ V) (hB : 0 ≤ B)
    (htrace :
      let M := dirichletSampleMatrix S W w
      (Matrix.trace ((Matrix.conjTranspose M * M) ^ 3)).re ≤ B ^ 3)
    (hlarge : ∀ v ∈ W, V ≤ ‖hybridDirichletPoly S (fun n ↦ (w n * a n) * v.1 (n : ZMod q)) v.2‖) :
    (W.card : ℝ) * V ^ 2 ≤ B * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  classical
  have h :=
    matrix_large_rows_le (dirichletSampleMatrix S W w) (fun n ↦ a n.val) hV hB htrace
      (fun v ↦ by
        rw [dirichlet_sample_mulVec]; exact hlarge v.val v.property)
  rw [Finset.univ_eq_attach, Finset.sum_attach S (fun n ↦ ‖a n‖ ^ 2)] at h
  simpa only [Fintype.card_coe] using h

/-- The row correlation uses the squared cutoff weight, the product of one
character with the conjugate of the other, and the difference of their heights. -/
noncomputable def dirichletCorrelation {q : ℕ} (S : Finset ℕ) (w : ℕ → ℂ)
    (v z : DirichletCharacter ℂ q × ℝ) : ℂ :=
  hybridDirichletPoly S (fun n ↦ (‖w n‖ ^ 2 : ℝ) * (v.1 (n : ZMod q) * star (z.1 (n : ZMod q))))
    (v.2 - z.2)

/-- A row entry of the Gram matrix is exactly the Dirichlet correlation
at the corresponding pair of samples. -/
theorem dirichlet_gram_entry {q : ℕ} (S : Finset ℕ) (W : Finset (DirichletCharacter ℂ q × ℝ))
    (w : ℕ → ℂ) (v z : W) :
    let M := dirichletSampleMatrix S W w
    (M * Matrix.conjTranspose M) v z = dirichletCorrelation S w v.val z.val := by
  intro M
  simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, dirichletSampleMatrix,
    dirichletCorrelation, hybridDirichletPoly, Finset.univ_eq_attach]
  rw [←
    Finset.sum_attach S
      (fun n ↦
        (‖w n‖ ^ 2 : ℝ) * (v.val.1 (n : ZMod q) * star (z.val.1 (n : ZMod q))) *
          Complex.exp ((-((v.val.2 - z.val.2) * Real.log n) : ℝ) * Complex.I))]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Complex.star_def, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
    sub_mul, neg_sub, Complex.ofReal_sub]
  rw [show
      (↑(z.val.2 * Real.log n.val) : ℂ) * Complex.I -
          (↑(v.val.2 * Real.log n.val) : ℂ) * Complex.I =
        (↑(-(v.val.2 * Real.log n.val)) : ℂ) * Complex.I +
          (↑(-(z.val.2 * Real.log n.val)) : ℂ) * (-Complex.I)
      by
      simp only [Complex.ofReal_neg]
      ring,
    Complex.exp_add, Complex.ofReal_pow, ← Complex.mul_conj']
  ring

/-- The cubic trace of the sample matrix is the finite cyclic sum of the
Dirichlet correlations at pairs of sample heights and characters. -/
theorem dirichlet_trace_eq_cycle {q : ℕ} (S : Finset ℕ) (W : Finset (DirichletCharacter ℂ q × ℝ))
    (w : ℕ → ℂ) :
    let M := dirichletSampleMatrix S W w
    Matrix.trace ((Matrix.conjTranspose M * M) ^ 3) =
      ∑ i : W,
        ∑ j : W,
          ∑ k : W,
            dirichletCorrelation S w i.val j.val *
              (dirichletCorrelation S w j.val k.val * dirichletCorrelation S w k.val i.val) := by
  classical
  intro M
  rw [Matrix.trace_mul_pow_comm_of_ne_zero (Matrix.conjTranspose M) M (by decide : 3 ≠ 0),
    trace_cube_eq_cycle_sum]
  dsimp only [M]
  simp only [dirichlet_gram_entry]

/-- Sum the character and height phases over the sample set for two column
indices. This is the kernel to which congruence and Fourier arguments apply. -/
noncomputable def dirichletColumnKernel {q : ℕ} (W : Finset (DirichletCharacter ℂ q × ℝ))
    (i j : ℕ) : ℂ :=
  ∑ v ∈ W,
    star (v.1 (i : ZMod q)) * v.1 (j : ZMod q) *
      Complex.exp ((v.2 * (Real.log i - Real.log j) : ℝ) * Complex.I)

/-- A column Gram entry is the sample kernel times the two cutoff weights. -/
theorem dirichlet_column_gram_entry {q : ℕ} (S : Finset ℕ) (W : Finset (DirichletCharacter ℂ q × ℝ))
    (w : ℕ → ℂ) (i j : S) :
    let M := dirichletSampleMatrix S W w
    (Matrix.conjTranspose M * M) i j =
      star (w i.val) * w j.val * dirichletColumnKernel W i.val j.val := by
  intro M
  simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, dirichletSampleMatrix,
    dirichletColumnKernel, Finset.univ_eq_attach, Finset.mul_sum]
  rw [←
    Finset.sum_attach W
      (fun v ↦
        star (w i.val) * w j.val *
          (star (v.1 (i.val : ZMod q)) * v.1 (j.val : ZMod q) *
            Complex.exp ((v.2 * (Real.log i.val - Real.log j.val) : ℝ) * Complex.I)))]
  apply Finset.sum_congr rfl
  intro v _
  simp only [Complex.star_def, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
    mul_sub, Complex.ofReal_sub]
  rw [show
      ((↑(v.val.2 * Real.log i.val) - ↑(v.val.2 * Real.log j.val)) : ℂ) * Complex.I =
        (↑(-(v.val.2 * Real.log i.val)) : ℂ) * (-Complex.I) +
          (↑(-(v.val.2 * Real.log j.val)) : ℂ) * Complex.I
      by
      simp only [Complex.ofReal_neg]
      ring,
    Complex.exp_add]
  ring

/-- The cubic trace expands over triples of coefficient indices. Each
index contributes a squared cutoff weight, and the sample kernels form a cycle. -/
theorem dirichlet_trace_eq_column_cycle {q : ℕ} (S : Finset ℕ)
    (W : Finset (DirichletCharacter ℂ q × ℝ)) (w : ℕ → ℂ) :
    let M := dirichletSampleMatrix S W w
    Matrix.trace ((Matrix.conjTranspose M * M) ^ 3) =
      ∑ i : S,
        ∑ j : S,
          ∑ k : S,
            ((‖w i.val‖ ^ 2 : ℝ) * (‖w j.val‖ ^ 2 : ℝ) * (‖w k.val‖ ^ 2 : ℝ)) *
              (dirichletColumnKernel W i.val j.val *
                (dirichletColumnKernel W j.val k.val * dirichletColumnKernel W k.val i.val)) := by
  classical
  intro M
  rw [trace_cube_eq_cycle_sum]
  dsimp only [M]
  simp only [dirichlet_column_gram_entry]
  refine
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Complex.star_def, Complex.ofReal_pow, ← Complex.mul_conj']
  ring

/-- A nonunit in either column forces the sample kernel to vanish. This
restricts the column cycle to unit residue classes. -/
theorem dirichlet_column_kernel_eq_zero {q : ℕ} (W : Finset (DirichletCharacter ℂ q × ℝ)) {i j : ℕ}
    (h : ¬IsUnit (i : ZMod q) ∨ ¬IsUnit (j : ZMod q)) : dirichletColumnKernel W i j = 0 := by
  rw [dirichletColumnKernel]
  apply Finset.sum_eq_zero
  intro v _
  rcases h with hi | hj
  · rw [MulChar.map_nonunit _ hi, star_zero, zero_mul, zero_mul]
  · rw [MulChar.map_nonunit _ hj, mul_zero, zero_mul]

/-- Poisson summation on a translated lattice of step `d`. The dual
frequencies have step `1/d`, and the transformed coefficients include
the inverse covolume factor. -/
theorem schwartz_progression_poisson (f : SchwartzMap ℝ ℂ) {d : ℝ} (hd : 0 < d) (a : ℝ) :
    (∑' n : ℤ, f (a + d * n)) =
      ∑' n : ℤ,
        (d⁻¹ : ℝ) •
          ((FourierTransform.fourier f : ℝ → ℂ) ((n : ℝ) / d) *
            AddCircle.fourier n ((a / d : ℝ) : UnitAddCircle)) := by
  let u : ℝˣ := Units.mk0 d hd.ne'
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.unitsEquivAut ℝ u) f
  have hg (x : ℝ) : g x = f (d * x) := by
    change f (x * d) = _
    rw [mul_comm]
  have hf (ξ : ℝ) :
    (FourierTransform.fourier g : ℝ → ℂ) ξ =
      (d⁻¹ : ℝ) • (FourierTransform.fourier f : ℝ → ℂ) (ξ / d) := by
    rw [hybrid_fourier_exp, hybrid_fourier_exp]
    simp only [Complex.ofReal_div]
    let h (y : ℝ) := Complex.exp ((-2 * Real.pi * y * (ξ / d)) * Complex.I) * f y
    have hc := MeasureTheory.Measure.integral_comp_mul_left h d
    rw [abs_of_pos (inv_pos.mpr hd)] at hc
    calc
      _ = ∫ x : ℝ, h (d * x) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [] with x
        rw [hg]
        dsimp only [h]
        rw [Complex.ofReal_mul]
        have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
        have he :
          -2 * (Real.pi : ℂ) * x * ξ * Complex.I =
            -2 * (Real.pi : ℂ) * ((d : ℂ) * x) * ((ξ : ℂ) / d) * Complex.I := by
          rw [mul_assoc (-2 * (Real.pi : ℂ)) ((d : ℂ) * x), mul_comm (d : ℂ) (x : ℂ),
            mul_assoc (x : ℂ), mul_div_cancel₀ _ hdC, mul_assoc (-2 * (Real.pi : ℂ))]
        rw [he]
      _ = _ := by
        simpa only [h, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat] using hc
  have hp := SchwartzMap.tsum_eq_tsum_fourier g (a / d)
  simp only [hg, hf, smul_mul_assoc] at hp
  refine (tsum_congr ?_).trans hp
  intro n
  congr 1
  rw [mul_add, mul_div_cancel₀ _ hd.ne']

/-- A finite integer sum in a single residue class agrees with the
corresponding translated lattice sum when the function vanishes outside
the finite support. -/
theorem finite_residue_sum_eq_lattice (S : Finset ℤ) (f : ℝ → ℂ) {d : ℤ} (hd : 0 < d) (a : ℤ)
    (hf : ∀ n : ℤ, n ∉ S → f n = 0) :
    (∑ n ∈ S with d ∣ n - a, f n) = ∑' k : ℤ, f ((a : ℝ) + (d : ℝ) * k) := by
  classical
  let U := S.filter (fun n ↦ d ∣ n - a)
  let g (n : ℤ) := (n - a) / d
  have he (n : ℤ) (hn : n ∈ U) : a + d * g n = n := by
    have hh := Int.ediv_mul_cancel (Finset.mem_filter.mp hn).2
    dsimp only [g]
    rw [mul_comm d, hh, add_sub_cancel]
  have hi : Set.InjOn g U := by
    intro x hx y hy hxy
    rw [← he x hx, ← he y hy, hxy]
  have hzero (k : ℤ) (hk : k ∉ U.image g) : f ((a : ℝ) + (d : ℝ) * k) = 0 := by
    have hn : a + d * k ∉ S := by
      intro hn
      have hdiv : d ∣ (a + d * k) - a := ⟨k, by ring⟩
      have hmem : a + d * k ∈ U := Finset.mem_filter.mpr ⟨hn, hdiv⟩
      have hg : g (a + d * k) = k := by
        dsimp only [g]
        rw [show a + d * k - a = k * d by ring, Int.mul_ediv_cancel _ hd.ne']
      exact hk (Finset.mem_image.mpr ⟨_, hmem, hg⟩)
    simpa only [Int.cast_add, Int.cast_mul] using hf (a + d * k) hn
  rw [tsum_eq_sum hzero, Finset.sum_image hi]
  exact Finset.sum_congr rfl fun n hn ↦ by exact congrArg f (by exact_mod_cast (he n hn).symm)

/-- Apply Poisson summation to the residue-class part of a finite
Schwartz sum on integer indices. -/
theorem finite_residue_sum_poisson (S : Finset ℤ) (f : SchwartzMap ℝ ℂ) {d : ℤ} (hd : 0 < d) (a : ℤ)
    (hf : ∀ n : ℤ, n ∉ S → f n = 0) :
    (∑ n ∈ S with d ∣ n - a, f n) =
      ∑' k : ℤ,
        ((d : ℝ)⁻¹ : ℝ) •
          ((FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / d) *
            AddCircle.fourier k (((a : ℝ) / d : ℝ) : UnitAddCircle)) := by
  exact
    (finite_residue_sum_eq_lattice S f hd a hf).trans
      (schwartz_progression_poisson f (Int.cast_pos.mpr hd) a)

/-- Apply the progression formula separately to every residue in a finite
Schwartz sum with an arbitrary multiplier on the residue classes. -/
theorem finite_periodic_sum_poisson {q : ℕ} [NeZero q] (S : Finset ℤ) (f : SchwartzMap ℝ ℂ)
    (c : ZMod q → ℂ) (hf : ∀ n : ℤ, n ∉ S → f n = 0) :
    (∑ n ∈ S, c (n : ZMod q) * f n) =
      ∑ a : ZMod q,
        c a *
          ∑' k : ℤ,
            ((q : ℝ)⁻¹ : ℝ) •
              ((FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / q) *
                AddCircle.fourier k (((a.val : ℝ) / q : ℝ) : UnitAddCircle)) := by
  classical
  have h :=
    Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ) (g := fun n : ℤ ↦ (n : ZMod q))
      (fun n _ ↦ Finset.mem_univ (n : ZMod q)) (fun n ↦ c (n : ZMod q) * f n)
  rw [← h]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have he (n : ℤ) : (n : ZMod q) = a ↔ (q : ℤ) ∣ n - (a.val : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub (a.val : ℤ) n, Int.cast_natCast, ZMod.natCast_val,
      ZMod.cast_id, eq_comm]
  have hfilter :
    S.filter (fun n : ℤ ↦ (n : ZMod q) = a) = S.filter (fun n ↦ (q : ℤ) ∣ n - (a.val : ℤ)) := by
    ext n
    simp only [Finset.mem_filter, he]
  calc
    _ = c a * ∑ n ∈ S.filter (fun n : ℤ ↦ (n : ZMod q) = a), f n := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n hn ↦ by rw [(Finset.mem_filter.mp hn).2]
    _ = _ := by
      rw [hfilter]
      congr 1
      have hq : (0 : ℤ) < q := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
      simpa only [Int.cast_natCast] using finite_residue_sum_poisson S f hq (a.val : ℤ) hf

/-- The residue-weighted Poisson formula for a finite natural support,
provided the Schwartz extension vanishes at all other integer points. -/
theorem nat_periodic_sum_poisson {q : ℕ} [NeZero q] (S : Finset ℕ) (f : SchwartzMap ℝ ℂ)
    (c : ZMod q → ℂ) (hf : ∀ n : ℤ, (∀ m ∈ S, (m : ℤ) ≠ n) → f n = 0) :
    (∑ n ∈ S, c (n : ZMod q) * f n) =
      ∑ a : ZMod q,
        c a *
          ∑' k : ℤ,
            ((q : ℝ)⁻¹ : ℝ) •
              ((FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / q) *
                AddCircle.fourier k (((a.val : ℝ) / q : ℝ) : UnitAddCircle)) := by
  let e : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩
  have h :=
    finite_periodic_sum_poisson (S.map e) f c
      (fun n hn ↦ hf n (fun m hm he ↦ hn (Finset.mem_map.mpr ⟨m, hm, he⟩)))
  rw [Finset.sum_map] at h
  simpa only [e, Function.Embedding.coeFn_mk, Int.ofNat_eq_natCast, Int.cast_natCast] using h

/-- The Poisson formula for a row correlation uses the two characters as
residue multipliers and the weighted height phase as the Schwartz input. -/
theorem dirichlet_correlation_poisson {q : ℕ} [NeZero q] (S : Finset ℕ) (w : ℕ → ℂ)
    (v z : DirichletCharacter ℂ q × ℝ) (f : SchwartzMap ℝ ℂ)
    (hs : ∀ n : ℤ, (∀ m ∈ S, (m : ℤ) ≠ n) → f n = 0)
    (hf :
      ∀ n ∈ S,
        f n = (‖w n‖ ^ 2 : ℝ) * Complex.exp ((-((v.2 - z.2) * Real.log n) : ℝ) * Complex.I)) :
    dirichletCorrelation S w v z =
      ∑ a : ZMod q,
        (v.1 a * star (z.1 a)) *
          ∑' k : ℤ,
            ((q : ℝ)⁻¹ : ℝ) •
              ((FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / q) *
                AddCircle.fourier k (((a.val : ℝ) / q : ℝ) : UnitAddCircle)) := by
  rw [← nat_periodic_sum_poisson S f (fun a ↦ v.1 a * star (z.1 a)) hs]
  simp only [dirichletCorrelation, hybridDirichletPoly]
  exact
    Finset.sum_congr rfl fun n hn ↦ by
      rw [hf n hn]; ring

/-- Applying the residue-weighted Poisson formula to each pair of samples
rewrites the complete cubic trace as a cycle of dual sums. -/
theorem dirichlet_trace_eq_poisson_cycle {q : ℕ} [NeZero q] (S : Finset ℕ)
    (W : Finset (DirichletCharacter ℂ q × ℝ)) (w : ℕ → ℂ) (f : W → W → SchwartzMap ℝ ℂ)
    (hs : ∀ v z : W, ∀ n : ℤ, (∀ m ∈ S, (m : ℤ) ≠ n) → f v z n = 0)
    (hf :
      ∀ v z : W,
        ∀ n ∈ S,
          f v z n =
            (‖w n‖ ^ 2 : ℝ) * Complex.exp ((-((v.val.2 - z.val.2) * Real.log n) : ℝ) * Complex.I)) :
    let M := dirichletSampleMatrix S W w
    let K (v z : W) :=
      ∑ a : ZMod q,
        (v.val.1 a * star (z.val.1 a)) *
          ∑' k : ℤ,
            ((q : ℝ)⁻¹ : ℝ) •
              ((FourierTransform.fourier (f v z) : ℝ → ℂ) ((k : ℝ) / q) *
                AddCircle.fourier k (((a.val : ℝ) / q : ℝ) : UnitAddCircle))
    Matrix.trace ((Matrix.conjTranspose M * M) ^ 3) =
      ∑ i : W, ∑ j : W, ∑ k : W, K i j * (K j k * K k i) := by
  intro M K
  have he (v z : W) : dirichletCorrelation S w v.val z.val = K v z :=
    dirichlet_correlation_poisson S w v.val z.val (f v z) (hs v z) (hf v z)
  rw [dirichlet_trace_eq_cycle]
  simp only [he]

/-- Square a smooth real cutoff and multiply by the logarithmic height
phase. A positive lower cutoff makes the function smooth at zero, while
compact support makes the product a Schwartz function. -/
noncomputable def cutoffLogPhase (w : ℝ → ℝ) (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w)
    (hc : HasCompactSupport w) {b : ℝ} (hb : 0 < b) (hz : ∀ x < b, w x = 0) (t : ℝ) :
    SchwartzMap ℝ ℂ := by
  let W (x : ℝ) : ℂ := (w x ^ 2 : ℝ)
  let E (x : ℝ) : ℂ := Complex.exp ((-(t * Real.log x) : ℝ) * Complex.I)
  have hW : HasCompactSupport W := by
    have hw₂ : HasCompactSupport (w * w) := hc.mul_right
    have he : W = Complex.ofReal ∘ (w * w) := by
      funext x
      simp only [W, Function.comp_apply, Pi.mul_apply, pow_two]
    rw [he]
    exact hw₂.comp_left Complex.ofReal_zero
  refine (hW.mul_right (f' := E)).toSchwartzMap (contDiff_iff_contDiffAt.mpr ?_)
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hb] with y hy
    simp only [Pi.mul_apply, W, hz y hy, zero_pow (by decide : (2 : ℕ) ≠ 0), Complex.ofReal_zero,
      zero_mul]
  · have hl : ContDiffAt ℝ (↑(⊤ : ℕ∞)) Real.log x := Real.contDiffAt_log.mpr hx
    have ha := (contDiffAt_const (c := t)).mul hl
    have he : ContDiffAt ℝ (↑(⊤ : ℕ∞)) E x := by
      exact
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp x ha.neg).mul
            (contDiffAt_const (c := Complex.I))).cexp
    have hWs : ContDiff ℝ (↑(⊤ : ℕ∞)) W :=
      ContDiff.continuousLinearMap_comp Complex.ofRealCLM (hw.pow 2)
    exact hWs.contDiffAt.mul he

/-- The Schwartz extension evaluates to the squared cutoff times the
ordinary logarithmic phase at every real argument. -/
theorem cutoffLogPhase_apply (w : ℝ → ℝ) (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w) (hc : HasCompactSupport w)
    {b : ℝ} (hb : 0 < b) (hz : ∀ x < b, w x = 0) (t x : ℝ) :
    cutoffLogPhase w hw hc hb hz t x =
      (w x ^ 2 : ℝ) * Complex.exp ((-(t * Real.log x) : ℝ) * Complex.I) := by
  rw [cutoffLogPhase]
  rfl

/-- The cubic Poisson expansion for a smooth cutoff uses the constructed
Schwartz function at each height difference. -/
theorem dirichlet_trace_eq_cutoff_poisson {q : ℕ} [NeZero q] (S : Finset ℕ)
    (W : Finset (DirichletCharacter ℂ q × ℝ)) (w : ℝ → ℝ) (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w)
    (hc : HasCompactSupport w) {b : ℝ} (hb : 0 < b) (hz : ∀ x < b, w x = 0)
    (hi : ∀ n : ℤ, (∀ m ∈ S, (m : ℤ) ≠ n) → w n = 0) :
    let M := dirichletSampleMatrix S W (fun n ↦ (w n : ℂ))
    let K (v z : W) :=
      ∑ a : ZMod q,
        (v.val.1 a * star (z.val.1 a)) *
          ∑' k : ℤ,
            ((q : ℝ)⁻¹ : ℝ) •
              ((FourierTransform.fourier (cutoffLogPhase w hw hc hb hz (v.val.2 - z.val.2)) : ℝ → ℂ)
                  ((k : ℝ) / q) *
                AddCircle.fourier k (((a.val : ℝ) / q : ℝ) : UnitAddCircle))
    Matrix.trace ((Matrix.conjTranspose M * M) ^ 3) =
      ∑ i : W, ∑ j : W, ∑ k : W, K i j * (K j k * K k i) := by
  apply
    dirichlet_trace_eq_poisson_cycle S W (fun n ↦ (w n : ℂ))
      (fun v z ↦ cutoffLogPhase w hw hc hb hz (v.val.2 - z.val.2))
  · intro v z n hn
    rw [cutoffLogPhase_apply, hi n hn]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), Complex.ofReal_zero, zero_mul]
  · intro v z n _
    rw [cutoffLogPhase_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- For a Schwartz input, every derivative supplies an explicit Fourier
decay bound in terms of integrals of the function and that derivative. -/
theorem schwartz_fourier_decay_le (f : SchwartzMap ℝ ℂ) (m : ℕ) (ξ : ℝ) :
    (1 + |ξ| ^ m) * ‖(FourierTransform.fourier f : ℝ → ℂ) ξ‖ ≤
      (∫ x : ℝ, ‖f x‖ ∂MeasureTheory.volume) +
        ((2 * Real.pi) ^ m)⁻¹ * ∫ x : ℝ, ‖iteratedDeriv m f x‖ ∂MeasureTheory.volume := by
  change (1 + |ξ| ^ m) * ‖FourierTransform.fourier (f : ℝ → ℂ) ξ‖ ≤ _
  apply Real.one_add_pow_mul_norm_fourier_le (f.smooth m)
  intro k hk
  have hi := f.integrable_pow_mul_iteratedFDeriv MeasureTheory.volume 0 k
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hi
  have hc := (f.smooth m).continuous_iteratedDeriv k (by exact_mod_cast hk)
  exact
    hi.mono hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)])

/-- At lattice frequency `k/d`, a nonzero frequency has a power-decay
bound with the scale factor `d ^ m` made explicit. -/
theorem schwartz_lattice_fourier_le (f : SchwartzMap ℝ ℂ) (m : ℕ) {d : ℝ} (hd : 0 < d) {k : ℤ}
    (hk : k ≠ 0) :
    ‖(FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / d)‖ ≤
      ((∫ x : ℝ, ‖f x‖ ∂MeasureTheory.volume) +
          ((2 * Real.pi) ^ m)⁻¹ * ∫ x : ℝ, ‖iteratedDeriv m f x‖ ∂MeasureTheory.volume) *
        (d ^ m / |(k : ℝ)| ^ m) := by
  have hp : 0 < |(k : ℝ)| ^ m := pow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hk)) _
  have h := schwartz_fourier_decay_le f m ((k : ℝ) / d)
  rw [abs_div, abs_of_pos hd, div_pow] at h
  have h' :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one : |(k : ℝ)| ^ m / d ^ m ≤ 1 + _)
          (norm_nonneg _)).trans
      h
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hp).2
  rw [mul_comm _ (|(k : ℝ)| ^ m)]
  exact (div_le_iff₀ (pow_pos hd _)).1 (by simpa only [div_mul_eq_mul_div] using h')

/-- A finite collection of nonzero Poisson frequencies is bounded by the
corresponding reciprocal-power sum once the translation phases have norm at most one. -/
theorem poisson_frequency_block_le (f : SchwartzMap ℝ ℂ) (m : ℕ) {d : ℝ} (hd : 0 < d) (U : Finset ℤ)
    (hU : ∀ k ∈ U, k ≠ 0) (z : ℤ → ℂ) (hz : ∀ k ∈ U, ‖z k‖ ≤ 1) :
    ‖∑ k ∈ U, (d⁻¹ : ℝ) • ((FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / d) * z k)‖ ≤
      (d⁻¹ *
          ((∫ x : ℝ, ‖f x‖ ∂MeasureTheory.volume) +
            ((2 * Real.pi) ^ m)⁻¹ * ∫ x : ℝ, ‖iteratedDeriv m f x‖ ∂MeasureTheory.volume) *
          d ^ m) *
        ∑ k ∈ U, (|(k : ℝ)| ^ m)⁻¹ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), norm_mul]
  calc
    _ ≤ d⁻¹ * ‖(FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / d)‖ :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (hz k hk) (norm_nonneg _)).trans_eq (mul_one _))
        (inv_nonneg.mpr hd.le)
    _ ≤ _ :=
      (mul_le_mul_of_nonneg_left (schwartz_lattice_fourier_le f m hd (hU k hk))
            (inv_nonneg.mpr hd.le)).trans_eq
        (by ring)

/-- Above frequency cutoff `R > 0`, use `m + 2` derivatives to bound the
whole Poisson tail by `R^(-m)` times the convergent reciprocal-square sum. -/
theorem poisson_frequency_tail_le (f : SchwartzMap ℝ ℂ) (m : ℕ) {d R : ℝ} (hd : 0 < d) (hR : 0 < R)
    (z : ℤ → ℂ) (hz : ∀ k, ‖z k‖ ≤ 1) :
    ‖∑' k : ℤ,
          if R ≤ |(k : ℝ)| then
            (d⁻¹ : ℝ) • ((FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / d) * z k)
          else 0‖ ≤
      (d⁻¹ *
          ((∫ x : ℝ, ‖f x‖ ∂MeasureTheory.volume) +
            ((2 * Real.pi) ^ (m + 2))⁻¹ *
              ∫ x : ℝ, ‖iteratedDeriv (m + 2) f x‖ ∂MeasureTheory.volume) *
          d ^ (m + 2) *
          (R ^ m)⁻¹) *
        ∑' k : ℤ, (|(k : ℝ)| ^ 2)⁻¹ := by
  let F := (FourierTransform.fourier f : ℝ → ℂ)
  let D :=
    (∫ x : ℝ, ‖f x‖ ∂MeasureTheory.volume) +
      ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) f x‖ ∂MeasureTheory.volume
  let C := d⁻¹ * D * d ^ (m + 2) * (R ^ m)⁻¹
  let g (k : ℤ) := if R ≤ |(k : ℝ)| then (d⁻¹ : ℝ) • (F ((k : ℝ) / d) * z k) else 0
  have hD : 0 ≤ D := by
    exact
      add_nonneg (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
        (mul_nonneg (inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _))
          (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _))
  have hscale := mul_nonneg (mul_nonneg (inv_nonneg.mpr hd.le) hD) (pow_nonneg hd.le (m + 2))
  have hC : 0 ≤ C := mul_nonneg hscale (inv_nonneg.mpr (pow_nonneg hR.le _))
  have hs : Summable fun k : ℤ ↦ (|(k : ℝ)| ^ 2)⁻¹ := by
    simpa only [Real.rpow_neg (abs_nonneg _), Real.rpow_two] using
      (Real.summable_abs_int_rpow (show (1 : ℝ) < 2 by norm_num only))
  have hpoint (k : ℤ) : ‖g k‖ ≤ C * (|(k : ℝ)| ^ 2)⁻¹ := by
    by_cases hk : R ≤ |(k : ℝ)|
    · have hk₀ : k ≠ 0 := by
        intro he
        exact hR.not_ge (by simpa only [he, Int.cast_zero, abs_zero] using hk)
      have hden := inv_anti₀ (pow_pos hR m) (pow_le_pow_left₀ hR.le hk m)
      simp only [g, ite_eq_left hk, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), norm_mul]
      calc
        _ ≤ d⁻¹ * ‖F ((k : ℝ) / d)‖ :=
          mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left (hz k) (norm_nonneg _)).trans_eq (mul_one _))
            (inv_nonneg.mpr hd.le)
        _ ≤ d⁻¹ * (D * (d ^ (m + 2) / |(k : ℝ)| ^ (m + 2))) :=
          mul_le_mul_of_nonneg_left (schwartz_lattice_fourier_le f (m + 2) hd hk₀)
            (inv_nonneg.mpr hd.le)
        _ = d⁻¹ * D * d ^ (m + 2) * (|(k : ℝ)| ^ 2)⁻¹ * (|(k : ℝ)| ^ m)⁻¹ := by
          simp only [pow_add, div_eq_mul_inv, mul_inv_rev]
          ring
        _ ≤ _ := by
          exact
            (mul_le_mul_of_nonneg_left hden
                  (mul_nonneg hscale (inv_nonneg.mpr (sq_nonneg _)))).trans_eq
              (by
                dsimp only [C]; ring)
    · simpa only [g, ite_eq_right hk, norm_zero] using
        mul_nonneg hC (inv_nonneg.mpr (sq_nonneg |(k : ℝ)|))
  have hsum := Summable.of_nonneg_of_le (fun k ↦ norm_nonneg (g k)) hpoint (hs.mul_left C)
  have ht := hsum.tsum_le_tsum hpoint (hs.mul_left C)
  rw [tsum_mul_left] at ht
  exact (norm_tsum_le_tsum_norm hsum).trans ht

/-- Restrict the complex-power derivative formula to the positive real
axis, retaining the falling product at every order. -/
theorem iteratedDeriv_real_cpow (s : ℂ) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv m (fun y : ℝ ↦ (y : ℂ) ^ s) x =
      Analysis.complexFalling s m * (x : ℂ) ^ (s - m) := by
  induction m generalizing x with
  | zero =>
    simp only [iteratedDeriv_zero, Analysis.complexFalling_zero, Nat.cast_zero, sub_zero, one_mul]
  | succ m ih =>
    have he := (lt_mem_nhds hx).mono (fun y hy ↦ ih hy)
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq he]
    have hs : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx
    have hc := (Complex.hasStrictDerivAt_cpow_const (c := s - m) hs).hasDerivAt
    have hd := (hc.const_mul (Analysis.complexFalling s m)).comp_ofReal
    rw [hd.deriv, Analysis.complexFalling_succ, Nat.cast_succ]
    rw [show s - ((m : ℂ) + 1) = (s - m) - 1 by ring]
    ring

/-- The norm of each logarithmic-phase derivative factors into a falling
product depending on height and an inverse power of the positive input. -/
theorem norm_iteratedDeriv_log_phase (t : ℝ) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖iteratedDeriv m (fun y : ℝ ↦ Complex.exp ((-(t * Real.log y) : ℝ) * Complex.I)) x‖ =
      ‖Analysis.complexFalling (-(t : ℂ) * Complex.I) m‖ * (x ^ m)⁻¹ := by
  have he :
    (fun y : ℝ ↦ Complex.exp ((-(t * Real.log y) : ℝ) * Complex.I)) =ᶠ[nhds x]
      (fun y : ℝ ↦ (y : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    have hy₀ : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    rw [Complex.cpow_def_of_ne_zero hy₀, ← Complex.ofReal_log hy.le]
    simp only [Complex.ofReal_neg, Complex.ofReal_mul]
    congr 1
    ring
  rw [he.iteratedDeriv_eq, iteratedDeriv_real_cpow _ _ hx, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have hre : (-(t : ℂ) * Complex.I - (m : ℂ)).re = -(m : ℝ) := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, neg_zero, mul_zero, zero_mul, sub_zero, Complex.natCast_re,
      zero_sub]
  rw [hre, Real.rpow_neg hx.le, Real.rpow_natCast]

/-- Each logarithmic-phase derivative is bounded by a power of
`(|t| + m) / x` on the positive axis. -/
theorem norm_iteratedDeriv_log_phase_le (t : ℝ) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖iteratedDeriv m (fun y : ℝ ↦ Complex.exp ((-(t * Real.log y) : ℝ) * Complex.I)) x‖ ≤
      ((|t| + m) / x) ^ m := by
  have hfall (n : ℕ) (hn : n ≤ m) :
    ‖Analysis.complexFalling (-(t : ℂ) * Complex.I) n‖ ≤ (|t| + m) ^ n := by
    induction n with
    | zero => rw [Analysis.complexFalling_zero, norm_one, pow_zero]
    | succ n ih =>
      rw [Analysis.complexFalling_succ, norm_mul, pow_succ]
      refine
        mul_le_mul (ih (Nat.le_of_succ_le hn)) ?_ (norm_nonneg _)
          (pow_nonneg (add_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) _)
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        Complex.norm_natCast]
      exact add_le_add_right (Nat.cast_le.mpr (Nat.le_of_succ_le hn)) _
  rw [norm_iteratedDeriv_log_phase t m hx, div_pow, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hfall m le_rfl) (inv_nonneg.mpr (pow_nonneg hx.le _))

/-- Leibniz's formula bounds the derivatives of the cutoff-weighted phase
by derivatives of the squared cutoff and explicit inverse powers of height
along the positive real axis. -/
theorem cutoff_log_phase_deriv_le (w : ℝ → ℝ) (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w)
    (hc : HasCompactSupport w) {b : ℝ} (hb : 0 < b) (hz : ∀ x < b, w x = 0) (t : ℝ) (m : ℕ) {x : ℝ}
    (hx : 0 < x) :
    ‖iteratedDeriv m (cutoffLogPhase w hw hc hb hz t) x‖ ≤
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * ‖iteratedDeriv j (fun y ↦ ((w y ^ 2 : ℝ) : ℂ)) x‖ *
          ((|t| + (m - j : ℕ)) / x) ^ (m - j) := by
  let W (y : ℝ) : ℂ := (w y ^ 2 : ℝ)
  let E (y : ℝ) : ℂ := Complex.exp ((-(t * Real.log y) : ℝ) * Complex.I)
  have he : (cutoffLogPhase w hw hc hb hz t : ℝ → ℂ) = fun y ↦ W y * E y :=
    funext (cutoffLogPhase_apply w hw hc hb hz t)
  have hW : ContDiffAt ℝ m W x :=
    (ContDiff.continuousLinearMap_comp Complex.ofRealCLM (hw.pow 2)).contDiffAt.of_le
      (WithTop.coe_le_coe.mpr (show (m : ℕ∞) ≤ ⊤ from le_top))
  have hl : ContDiffAt ℝ m Real.log x := Real.contDiffAt_log.mpr hx.ne'
  have ha := (contDiffAt_const (c := t)).mul hl
  have hE : ContDiffAt ℝ m E x :=
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp x ha.neg).mul
        (contDiffAt_const (c := Complex.I))).cexp
  rw [he, iteratedDeriv_fun_mul hW hE]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  exact
    mul_le_mul_of_nonneg_left (norm_iteratedDeriv_log_phase_le t (m - j) hx)
      (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))

/-- Uniform derivative bounds for the squared cutoff on its compact
support give the integrated derivative estimate used in the Poisson tail. -/
theorem cutoff_log_phase_deriv_integral_le (w : ℝ → ℝ) (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w)
    (hc : HasCompactSupport w) {b c : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hz : ∀ x < b, w x = 0)
    (hzc : ∀ x > c, w x = 0) (t : ℝ) (m : ℕ) (A : ℕ → ℝ)
    (hA : ∀ j ≤ m, ∀ x ∈ Set.Icc b c, ‖iteratedDeriv j (fun y ↦ ((w y ^ 2 : ℝ) : ℂ)) x‖ ≤ A j) :
    (∫ x : ℝ, ‖iteratedDeriv m (cutoffLogPhase w hw hc hb hz t) x‖) ≤
      (c - b) *
        ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℝ) * A j * ((|t| + (m - j : ℕ)) / b) ^ (m - j) := by
  let B := ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A j * ((|t| + (m - j : ℕ)) / b) ^ (m - j)
  let f := cutoffLogPhase w hw hc hb hz t
  have hpoint (x : ℝ) : ‖iteratedDeriv m f x‖ ≤ (Set.Icc b c).indicator (fun _ ↦ B) x := by
    by_cases hx : x ∈ Set.Icc b c
    · rw [Set.indicator_of_mem hx]
      refine
        (cutoff_log_phase_deriv_le w hw hc hb hz t m (hb.trans_le hx.1)).trans
          (Finset.sum_le_sum fun j hj ↦ ?_)
      have hjm := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hAj := hA j hjm x hx
      have hAj₀ := (norm_nonneg _).trans hAj
      have ht := add_nonneg (abs_nonneg t) (Nat.cast_nonneg (m - j))
      have hdiv := div_le_div_of_nonneg_left ht hb hx.1
      have hx₀ := hb.trans_le hx.1
      have hbase := div_nonneg ht hx₀.le
      exact
        mul_le_mul (mul_le_mul_of_nonneg_left hAj (Nat.cast_nonneg _))
          (pow_le_pow_left₀ hbase hdiv _) (pow_nonneg hbase _) (mul_nonneg (Nat.cast_nonneg _) hAj₀)
    · have he : (f : ℝ → ℂ) =ᶠ[nhds x] fun _ ↦ (0 : ℂ) := by
        by_cases hxb : x < b
        · filter_upwards [gt_mem_nhds hxb] with y hy
          simp only [f, cutoffLogPhase_apply, hz y hy, zero_pow (by decide : (2 : ℕ) ≠ 0),
            Complex.ofReal_zero, zero_mul]
        · have hcx : c < x := lt_of_not_ge (fun h ↦ hx ⟨le_of_not_gt hxb, h⟩)
          filter_upwards [lt_mem_nhds hcx] with y hy
          simp only [f, cutoffLogPhase_apply, hzc y hy, zero_pow (by decide : (2 : ℕ) ≠ 0),
            Complex.ofReal_zero, zero_mul]
      rw [Set.indicator_of_notMem hx, he.iteratedDeriv_eq, iteratedDeriv_const, ite_self, norm_zero]
  have hi : MeasureTheory.Integrable ((Set.Icc b c).indicator (fun _ ↦ B)) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr continuous_const.integrableOn_Icc
  have h :=
    MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun x ↦ norm_nonneg (iteratedDeriv m f x)) hi
      (Filter.Eventually.of_forall hpoint)
  rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
    Real.volume_real_Icc_of_le hbc, smul_eq_mul] at h
  exact h

/-- The high-frequency tail for the cutoff phase has a bound uniform
for all height differences of magnitude at most `H`. -/
theorem cutoff_poisson_tail_le (w : ℝ → ℝ) (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w)
    (hc : HasCompactSupport w) {b c : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hz : ∀ x < b, w x = 0)
    (hzc : ∀ x > c, w x = 0) {t H : ℝ} (ht : |t| ≤ H) (m : ℕ) (A : ℕ → ℝ)
    (hA : ∀ j ≤ m + 2, ∀ x ∈ Set.Icc b c, ‖iteratedDeriv j (fun y ↦ ((w y ^ 2 : ℝ) : ℂ)) x‖ ≤ A j)
    {d R : ℝ} (hd : 0 < d) (hR : 0 < R) (z : ℤ → ℂ) (hz' : ∀ k, ‖z k‖ ≤ 1) :
    let f := cutoffLogPhase w hw hc hb hz t
    let D :=
      (c - b) *
        (A 0 +
          ((2 * Real.pi) ^ (m + 2))⁻¹ *
            ∑ j ∈ Finset.range (m + 3),
              ((m + 2).choose j : ℝ) * A j * ((H + (m + 2 - j : ℕ)) / b) ^ (m + 2 - j))
    ‖∑' k : ℤ,
          if R ≤ |(k : ℝ)| then
            (d⁻¹ : ℝ) • ((FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / d) * z k)
          else 0‖ ≤
      (d⁻¹ * D * d ^ (m + 2) * (R ^ m)⁻¹) * ∑' k : ℤ, (|(k : ℝ)| ^ 2)⁻¹ := by
  intro f D
  have hzero : (∫ x : ℝ, ‖f x‖) ≤ (c - b) * A 0 := by
    have he :=
      cutoff_log_phase_deriv_integral_le w hw hc hb hbc hz hzc t 0 A
        (fun j hj ↦ hA j (hj.trans (Nat.zero_le _)))
    simpa only [f, iteratedDeriv_zero, zero_add, Finset.sum_range_one, Nat.choose_zero_right,
      Nat.cast_one, one_mul, Nat.zero_sub, pow_zero, mul_one] using he
  have hder := cutoff_log_phase_deriv_integral_le w hw hc hb hbc hz hzc t (m + 2) A hA
  have hsum :
    (∑ j ∈ Finset.range (m + 3),
        ((m + 2).choose j : ℝ) * A j * ((|t| + (m + 2 - j : ℕ)) / b) ^ (m + 2 - j)) ≤
      ∑ j ∈ Finset.range (m + 3),
        ((m + 2).choose j : ℝ) * A j * ((H + (m + 2 - j : ℕ)) / b) ^ (m + 2 - j) := by
    apply Finset.sum_le_sum
    intro j hj
    have hAj : 0 ≤ A j :=
      (norm_nonneg _).trans (hA j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) b ⟨le_rfl, hbc⟩)
    exact
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (add_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) hb.le)
          (div_le_div_of_nonneg_right (add_le_add_left ht _) hb.le) _)
        (mul_nonneg (Nat.cast_nonneg _) hAj)
  have hD :
    (∫ x : ℝ, ‖f x‖) + ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) f x‖ ≤ D := by
    dsimp only [D]
    rw [mul_add]
    apply add_le_add hzero
    exact
      (mul_le_mul_of_nonneg_left (hder.trans (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hbc)))
            (inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _))).trans_eq
        (by ring)
  refine (poisson_frequency_tail_le f m hd hR z hz').trans ?_
  exact
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (inv_nonneg.mpr hd.le))
          (pow_nonneg hd.le _))
        (inv_nonneg.mpr (pow_nonneg hR.le _)))
      (tsum_nonneg fun _ ↦ inv_nonneg.mpr (sq_nonneg _))

/-- A fixed smooth cutoff has derivative constants on `[1,2]` that give
uniform bounds for all its dilations on `[L,2L]`. The derivative of order
`j` gains exactly the inverse scale factor `L^(-j)`. -/
theorem exists_scaled_cutoff_deriv_bounds (w : ℝ → ℝ) (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w) :
    ∃ A : ℕ → ℝ,
      (∀ j, 0 ≤ A j) ∧
        ∀ {L : ℝ},
          0 < L →
            ∀ j : ℕ,
              ∀ x ∈ Set.Icc L (2 * L),
                ‖iteratedDeriv j (fun y ↦ ((w (y / L) ^ 2 : ℝ) : ℂ)) x‖ ≤ A j * (L ^ j)⁻¹ := by
  let W (y : ℝ) : ℂ := (w y ^ 2 : ℝ)
  have hW : ContDiff ℝ (↑(⊤ : ℕ∞)) W :=
    ContDiff.continuousLinearMap_comp Complex.ofRealCLM (hw.pow 2)
  have hmax (j : ℕ) :
    ∃ y ∈ Set.Icc (1 : ℝ) 2, IsMaxOn (fun x ↦ ‖iteratedDeriv j W x‖) (Set.Icc 1 2) y := by
    have hcont :=
      (hW.continuous_iteratedDeriv j (WithTop.coe_le_coe.mpr (show (j : ℕ∞) ≤ ⊤ from le_top))).norm
    exact isCompact_Icc.exists_isMaxOn ⟨1, le_rfl, by norm_num only⟩ hcont.continuousOn
  refine ⟨fun j ↦ ‖iteratedDeriv j W (hmax j).choose‖, fun j ↦ norm_nonneg _, ?_⟩
  intro L hL j x hx
  have hx' : L⁻¹ * x ∈ Set.Icc (1 : ℝ) 2 := by
    rw [inv_mul_eq_div]
    exact ⟨(le_div_iff₀ hL).2 (by simpa only [one_mul] using hx.1), (div_le_iff₀ hL).2 hx.2⟩
  have he : (fun y ↦ ((w (y / L) ^ 2 : ℝ) : ℂ)) = fun y ↦ W (L⁻¹ * y) := by
    funext y
    rw [inv_mul_eq_div]
  rw [he,
    iteratedDeriv_comp_const_smul
      (hW.of_le (WithTop.coe_le_coe.mpr (show (j : ℕ∞) ≤ ⊤ from le_top))),
    norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hL.le) _), inv_pow, mul_comm]
  exact
    mul_le_mul_of_nonneg_right ((hmax j).choose_spec.2 hx') (inv_nonneg.mpr (pow_nonneg hL.le _))

/-- A smooth cutoff supported on `[1,2]) supplies a scaled Schwartz phase on
`[L,2L]` with integrated derivative bounds of the form `L * (L^m)⁻¹`
times a polynomial in the height difference. -/
theorem exists_scaled_log_phase_integral (w : ℝ → ℝ) (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w)
    (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) :
    ∃ A : ℕ → ℝ,
      (∀ j, 0 ≤ A j) ∧
        ∀ {L : ℝ},
          0 < L →
            ∀ t : ℝ,
              ∃ f : SchwartzMap ℝ ℂ,
                (∀ x : ℝ,
                    f x = (w (x / L) ^ 2 : ℝ) * Complex.exp ((-(t * Real.log x) : ℝ) * Complex.I)) ∧
                  ∀ m : ℕ,
                    (∫ x : ℝ, ‖iteratedDeriv m f x‖) ≤
                      (L * (L ^ m)⁻¹) *
                        ∑ j ∈ Finset.range (m + 1),
                          (m.choose j : ℝ) * A j * (|t| + (m - j : ℕ)) ^ (m - j) := by
  obtain ⟨A, hA, hscaled⟩ := exists_scaled_cutoff_deriv_bounds w hw
  refine ⟨A, hA, ?_⟩
  intro L hL t
  let W (x : ℝ) := w (x / L)
  have hW : ContDiff ℝ (↑(⊤ : ℕ∞)) W := hw.comp (contDiff_id.div_const L)
  have hlo (x : ℝ) (hx : x < L) : W x = 0 :=
    hz _ (fun hm ↦ hx.not_ge (by simpa only [one_mul] using (le_div_iff₀ hL).mp hm.1))
  have hhi (x : ℝ) (hx : 2 * L < x) : W x = 0 :=
    hz _ (fun hm ↦ hx.not_ge ((div_le_iff₀ hL).mp hm.2))
  have hc : HasCompactSupport W :=
    HasCompactSupport.intro isCompact_Icc
      (fun x hx ↦ by
        by_cases h : x < L
        · exact hlo x h
        · exact hhi x (lt_of_not_ge (fun h' ↦ hx ⟨le_of_not_gt h, h'⟩)))
  refine ⟨cutoffLogPhase W hW hc hL hlo t, cutoffLogPhase_apply W hW hc hL hlo t, ?_⟩
  intro m
  refine
    (cutoff_log_phase_deriv_integral_le W hW hc hL (by linarith only [hL]) hlo hhi t m
          (fun j ↦ A j * (L ^ j)⁻¹) (fun j _ x hx ↦ hscaled hL j x hx)).trans_eq
      ?_
  rw [show 2 * L - L = L by ring, mul_assoc]
  apply congrArg (L * ·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hp : (L ^ j)⁻¹ * (L ^ (m - j))⁻¹ = (L ^ m)⁻¹ := by
    rw [← mul_inv, ← pow_add, Nat.add_sub_of_le hjm]
  rw [div_pow, div_eq_mul_inv, ← hp]
  ring

/-- Away from zero frequency, the Fourier bound keeps only the derivative
integral. This preserves the inverse scale supplied by every derivative. -/
theorem schwartz_fourier_deriv_le (f : SchwartzMap ℝ ℂ) (m : ℕ) (ξ : ℝ) :
    (2 * Real.pi * |ξ|) ^ m * ‖(FourierTransform.fourier f : ℝ → ℂ) ξ‖ ≤
      ∫ x : ℝ, ‖iteratedDeriv m f x‖ := by
  have hI (k : ℕ) (hk : k ≤ (m : ℕ∞)) : MeasureTheory.Integrable (iteratedDeriv k f) := by
    have hi := f.integrable_pow_mul_iteratedFDeriv MeasureTheory.volume 0 k
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hi
    have hc := (f.smooth m).continuous_iteratedDeriv k (by exact_mod_cast hk)
    exact
      hi.mono hc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)])
  have he := congrFun (Real.fourier_iteratedDeriv (f.smooth m) hI (show (m : ℕ∞) ≤ m from le_rfl)) ξ
  have h := Real.norm_fourier_le_integral_norm (iteratedDeriv m f) ξ
  rw [he, norm_smul, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg Real.pi_pos.le, Complex.norm_ofNat] at h
  exact h

/-- The homogeneous Fourier bound for the scaled cutoff has denominator
`(2π L |ξ|)^m`. The cutoff constants are independent of `L` and `t`. -/
theorem exists_scaled_log_phase_fourier (w : ℝ → ℝ) (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w)
    (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) :
    ∃ A : ℕ → ℝ,
      (∀ j, 0 ≤ A j) ∧
        ∀ {L : ℝ},
          0 < L →
            ∀ t : ℝ,
              ∃ f : SchwartzMap ℝ ℂ,
                (∀ x : ℝ,
                    f x = (w (x / L) ^ 2 : ℝ) * Complex.exp ((-(t * Real.log x) : ℝ) * Complex.I)) ∧
                  ∀ (m : ℕ) {ξ : ℝ},
                    ξ ≠ 0 →
                      ‖(FourierTransform.fourier f : ℝ → ℂ) ξ‖ ≤
                        (L *
                            ∑ j ∈ Finset.range (m + 1),
                              (m.choose j : ℝ) * A j * (|t| + (m - j : ℕ)) ^ (m - j)) /
                          (2 * Real.pi * |ξ| * L) ^ m := by
  obtain ⟨A, hA, hphase⟩ := exists_scaled_log_phase_integral w hw hz
  refine ⟨A, hA, ?_⟩
  intro L hL t
  obtain ⟨f, hf, hder⟩ := hphase hL t
  refine ⟨f, hf, ?_⟩
  intro m ξ hξ
  have hξ₀ := abs_pos.mpr hξ
  have hπ := Real.pi_pos
  rw [mul_pow]
  apply (le_div_iff₀ (mul_pos (pow_pos (mul_pos (mul_pos zero_lt_two hπ) hξ₀) _) (pow_pos hL _))).2
  have h :=
    mul_le_mul_of_nonneg_right ((schwartz_fourier_deriv_le f m ξ).trans (hder m))
      (pow_nonneg hL.le m)
  convert h using 1
  · ring
  · rw [show
        (L * (L ^ m)⁻¹) *
            (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A j * (|t| + (m - j : ℕ)) ^ (m - j)) *
            L ^ m =
          L * (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A j * (|t| + (m - j : ℕ)) ^ (m - j)) *
            ((L ^ m)⁻¹ * L ^ m)
        by ring,
      inv_mul_cancel₀ (pow_pos hL m).ne', mul_one]

/-- A reciprocal power bound on a lattice sequence controls its entire
tail by the reciprocal-square series. -/
theorem lattice_tail_of_power_le (g : ℤ → ℂ) (m : ℕ) {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hg : ∀ k : ℤ, k ≠ 0 → ‖g k‖ ≤ C * (|(k : ℝ)| ^ (m + 2))⁻¹) :
    ‖∑' k : ℤ, if R ≤ |(k : ℝ)| then g k else 0‖ ≤
      (C * (R ^ m)⁻¹) * ∑' k : ℤ, (|(k : ℝ)| ^ 2)⁻¹ := by
  let F (k : ℤ) := if R ≤ |(k : ℝ)| then g k else 0
  have hs : Summable fun k : ℤ ↦ (|(k : ℝ)| ^ 2)⁻¹ := by
    simpa only [Real.rpow_neg (abs_nonneg _), Real.rpow_two] using
      (Real.summable_abs_int_rpow (show (1 : ℝ) < 2 by norm_num only))
  have hpoint (k : ℤ) : ‖F k‖ ≤ (C * (R ^ m)⁻¹) * (|(k : ℝ)| ^ 2)⁻¹ := by
    by_cases hk : R ≤ |(k : ℝ)|
    · have hk₀ : k ≠ 0 := by
        intro h
        exact hR.not_ge (by simpa only [h, Int.cast_zero, abs_zero] using hk)
      rw [show F k = g k from ite_eq_left hk]
      calc
        _ ≤ C * (|(k : ℝ)| ^ (m + 2))⁻¹ := hg k hk₀
        _ = (C * (|(k : ℝ)| ^ m)⁻¹) * (|(k : ℝ)| ^ 2)⁻¹ := by
          rw [pow_add, mul_inv_rev]
          ring
        _ ≤ _ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hR m) (pow_le_pow_left₀ hR.le hk m)) hC)
            (inv_nonneg.mpr (sq_nonneg _))
    · rw [show F k = 0 from ite_eq_right hk, norm_zero]
      exact
        mul_nonneg (mul_nonneg hC (inv_nonneg.mpr (pow_nonneg hR.le _)))
          (inv_nonneg.mpr (sq_nonneg _))
  have hmaj := hs.mul_left (C * (R ^ m)⁻¹)
  have hg' := Summable.of_nonneg_of_le (fun k ↦ norm_nonneg (F k)) hpoint hmaj
  have h := hg'.tsum_le_tsum hpoint hmaj
  rw [tsum_mul_left] at h
  exact (norm_tsum_le_tsum_norm hg').trans h

/-- The scaled cutoff Poisson tail retains the inverse power of the
cutoff length at every differentiation order. -/
theorem exists_scaled_log_phase_tail (w : ℝ → ℝ) (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w)
    (hw₀ : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) :
    ∃ A : ℕ → ℝ,
      (∀ j, 0 ≤ A j) ∧
        ∀ {L : ℝ},
          0 < L →
            ∀ t : ℝ,
              ∃ f : SchwartzMap ℝ ℂ,
                (∀ x : ℝ,
                    f x = (w (x / L) ^ 2 : ℝ) * Complex.exp ((-(t * Real.log x) : ℝ) * Complex.I)) ∧
                  ∀ (m : ℕ) {d R : ℝ},
                    0 < d →
                      0 < R →
                        ∀ z : ℤ → ℂ,
                          (∀ k, ‖z k‖ ≤ 1) →
                            let P :=
                              ∑ j ∈ Finset.range (m + 3),
                                ((m + 2).choose j : ℝ) * A j * (|t| + (m + 2 - j : ℕ)) ^ (m + 2 - j)
                            ‖∑' k : ℤ,
                                  if R ≤ |(k : ℝ)| then
                                    (d⁻¹ : ℝ) •
                                      ((FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / d) * z k)
                                  else 0‖ ≤
                              (d⁻¹ * (L * P) * (d / (2 * Real.pi * L)) ^ (m + 2) * (R ^ m)⁻¹) *
                                ∑' k : ℤ, (|(k : ℝ)| ^ 2)⁻¹ := by
  obtain ⟨A, hA, hphase⟩ := exists_scaled_log_phase_fourier w hw hw₀
  refine ⟨A, hA, ?_⟩
  intro L hL t
  obtain ⟨f, hf, hFourier⟩ := hphase hL t
  refine ⟨f, hf, ?_⟩
  intro m d R hd hR z hz P
  let C := d⁻¹ * (L * P) * (d / (2 * Real.pi * L)) ^ (m + 2)
  have hP : 0 ≤ P :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA j))
        (pow_nonneg (add_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) _)
  have hπ := Real.pi_pos
  have hC : 0 ≤ C := by
    exact
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hd.le) (mul_nonneg hL.le hP))
        (pow_nonneg (div_nonneg hd.le (mul_nonneg (mul_nonneg zero_le_two hπ.le) hL.le)) _)
  refine lattice_tail_of_power_le _ m hR hC (fun k hk ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), norm_mul]
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hF := hFourier (m + 2) (div_ne_zero hkR hd.ne')
  rw [abs_div, abs_of_pos hd] at hF
  calc
    _ ≤ d⁻¹ * ‖(FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / d)‖ :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (hz k) (norm_nonneg _)).trans_eq (mul_one _))
        (inv_nonneg.mpr hd.le)
    _ ≤ _ :=
      (mul_le_mul_of_nonneg_left hF (inv_nonneg.mpr hd.le)).trans_eq
        (by
          dsimp only [C, P]
          rw [show 2 * Real.pi * (|(k : ℝ)| / d) * L = (2 * Real.pi * L / d) * |(k : ℝ)| by ring,
            mul_pow, div_eq_mul_inv, mul_inv_rev, ← inv_pow (2 * Real.pi * L / d), inv_div]
          ring)

/-- Perturbing each factor of a triple product by at most `E` costs at
most `3 * B^2 * E` when all six factors have norm at most `B`. -/
private theorem triple_product_error_le (a b c x y z : ℂ) {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ B) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (ha' : ‖a - x‖ ≤ E)
    (hb' : ‖b - y‖ ≤ E) (hc' : ‖c - z‖ ≤ E) : ‖a * (b * c) - x * (y * z)‖ ≤ 3 * B ^ 2 * E := by
  have h₁ : ‖(a - x) * b * c‖ ≤ E * B * B := by
    simp only [norm_mul]
    gcongr
  have h₂ : ‖x * (b - y) * c‖ ≤ B * E * B := by
    simp only [norm_mul]
    gcongr
  have h₃ : ‖x * y * (c - z)‖ ≤ B * B * E := by
    simp only [norm_mul]
    gcongr
  have he : a * (b * c) - x * (y * z) = (a - x) * b * c + x * (b - y) * c + x * y * (c - z) := by
    ring
  rw [he]
  exact
    (norm_add_le _ _).trans
      (by linarith only [h₁, h₂, h₃, norm_add_le ((a - x) * b * c) (x * (b - y) * c)])

/-- Uniform truncation error in the pair correlations gives an explicit
error bound in the cyclic sum used for the cubic trace. -/
theorem cycle_truncation_error_le {ι : Type*} [Fintype ι] (K J : ι → ι → ℂ) {B E : ℝ} (hB : 0 ≤ B)
    (hE : 0 ≤ E) (hK : ∀ i j, ‖K i j‖ ≤ B) (hJ : ∀ i j, ‖J i j‖ ≤ B)
    (herror : ∀ i j, ‖K i j - J i j‖ ≤ E) :
    ‖(∑ i, ∑ j, ∑ k, K i j * (K j k * K k i)) - (∑ i, ∑ j, ∑ k, J i j * (J j k * J k i))‖ ≤
      (Fintype.card ι : ℝ) ^ 3 * (3 * B ^ 2 * E) := by
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _ : ι, ∑ _ : ι, ∑ _ : ι, 3 * B ^ 2 * E :=
      (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ ↦
          (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ ↦
              (norm_sum_le _ _).trans
                (Finset.sum_le_sum fun k _ ↦
                  triple_product_error_le _ _ _ _ _ _ hB hE (hK j k) (hK k i) (hJ i j) (hJ j k)
                    (herror i j) (herror j k) (herror k i))))
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      ring

/-- Removing a finite block from a summable frequency series leaves its
complementary tail, extended by zero on the block. -/
theorem tsum_sub_frequency_block (g : ℤ → ℂ) (hg : Summable g) (U : Finset ℤ) :
    (∑' k, g k) - (∑ k ∈ U, g k) = ∑' k, if k ∈ U then 0 else g k := by
  let l (k : ℤ) := if k ∈ U then g k else 0
  have hl : Summable l := summable_of_ne_finset_zero (s := U) (fun k hk ↦ ite_eq_right hk)
  have he : (∑' k, l k) = ∑ k ∈ U, g k := by
    rw [tsum_eq_sum (s := U) (fun k hk ↦ show l k = 0 from ite_eq_right hk)]
    exact Finset.sum_congr rfl (fun k hk ↦ ite_eq_left hk)
  rw [← he, ← hg.tsum_sub hl]
  apply tsum_congr
  intro k
  by_cases hk : k ∈ U
  · simp only [l, ite_eq_left hk, sub_self]
  · simp only [l, ite_eq_right hk, sub_zero]

/-- A finite approximation of the Dirichlet correlations controls the
difference from the exact cubic trace. -/
theorem dirichlet_trace_truncation_le {q : ℕ} (S : Finset ℕ)
    (W : Finset (DirichletCharacter ℂ q × ℝ)) (w : ℕ → ℂ) (J : W → W → ℂ) {B E : ℝ} (hB : 0 ≤ B)
    (hE : 0 ≤ E) (hK : ∀ i j : W, ‖dirichletCorrelation S w i.val j.val‖ ≤ B)
    (hJ : ∀ i j, ‖J i j‖ ≤ B) (he : ∀ i j : W, ‖dirichletCorrelation S w i.val j.val - J i j‖ ≤ E) :
    let M := dirichletSampleMatrix S W w
    ‖Matrix.trace ((Matrix.conjTranspose M * M) ^ 3) -
          (∑ i : W, ∑ j : W, ∑ k : W, J i j * (J j k * J k i))‖ ≤
      (W.card : ℝ) ^ 3 * (3 * B ^ 2 * E) := by
  intro M
  have ht := dirichlet_trace_eq_cycle S W w
  change Matrix.trace ((Matrix.conjTranspose M * M) ^ 3) = _ at ht
  rw [ht]
  have hh :=
    cycle_truncation_error_le (ι := W) (fun i j ↦ dirichletCorrelation S w i.val j.val) J hB hE hK
      hJ he
  rw [Fintype.card_coe] at hh
  exact hh

/-- A quadratic decay bound away from zero gives absolute summability on
the full integer lattice, with the zero mode accounted for separately. -/
theorem summable_lattice_of_quadratic {g : ℤ → ℂ} {C : ℝ}
    (hg : ∀ k : ℤ, k ≠ 0 → ‖g k‖ ≤ C * (|(k : ℝ)| ^ 2)⁻¹) : Summable fun k ↦ ‖g k‖ := by
  have hs : Summable fun k : ℤ ↦ (|(k : ℝ)| ^ 2)⁻¹ := by
    simpa only [Real.rpow_neg (abs_nonneg _), Real.rpow_two] using
      (Real.summable_abs_int_rpow (show (1 : ℝ) < 2 by norm_num only))
  have hzero : Summable fun k : ℤ ↦ if k = 0 then ‖g 0‖ else 0 :=
    summable_of_ne_finset_zero (s := {0})
      (fun k hk ↦ ite_eq_right (fun he ↦ hk (Finset.mem_singleton.mpr he)))
  refine Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) ?_ ((hs.mul_left C).add hzero)
  intro k
  by_cases hk : k = 0
  · subst k
    simp only [Int.cast_zero, abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), inv_zero, mul_zero,
      zero_add, ite_true, le_refl]
  · exact (hg k hk).trans_eq (by rw [ite_eq_right hk, add_zero])

/-- Reassembling the Poisson tails over all residue classes costs at most
the modulus times the uniform tail bound. -/
theorem residue_truncation_error_le {q : ℕ} [NeZero q] (U : Finset ℤ) (c : ZMod q → ℂ)
    (g : ZMod q → ℤ → ℂ) {E : ℝ} (hc : ∀ a, ‖c a‖ ≤ 1) (hg : ∀ a, Summable (g a))
    (he : ∀ a, ‖∑' k, if k ∈ U then 0 else g a k‖ ≤ E) :
    ‖(∑ a, c a * ∑' k, g a k) - (∑ a, c a * ∑ k ∈ U, g a k)‖ ≤ (q : ℝ) * E := by
  classical
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _ : ZMod q, E :=
      (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun a _ ↦ by
          rw [← mul_sub, tsum_sub_frequency_block (g a) (hg a) U, norm_mul]
          exact
            ((mul_le_mul_of_nonneg_right (hc a) (norm_nonneg _)).trans_eq (one_mul _)).trans (he a))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ZMod.card]

/-- The dual Poisson sequence is absolutely summable for a Schwartz input
and any bounded phase factors. -/
theorem summable_poisson_terms (f : SchwartzMap ℝ ℂ) {d : ℝ} (hd : 0 < d) (z : ℤ → ℂ)
    (hz : ∀ k, ‖z k‖ ≤ 1) :
    Summable
      (fun k : ℤ ↦ (d⁻¹ : ℝ) • ((FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / d) * z k)) := by
  let D := (∫ x : ℝ, ‖f x‖) + ((2 * Real.pi) ^ 2)⁻¹ * ∫ x : ℝ, ‖iteratedDeriv 2 f x‖
  apply (summable_lattice_of_quadratic (C := d⁻¹ * D * d ^ 2) ?_).of_norm
  intro k hk
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), norm_mul]
  calc
    _ ≤ d⁻¹ * ‖(FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / d)‖ :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (hz k) (norm_nonneg _)).trans_eq (mul_one _))
        (inv_nonneg.mpr hd.le)
    _ ≤ _ :=
      (mul_le_mul_of_nonneg_left (schwartz_lattice_fourier_le f 2 hd hk)
            (inv_nonneg.mpr hd.le)).trans_eq
        (by
          dsimp only [D]; ring)

/-- Truncating each residue's Poisson series gives a finite approximation
to the Dirichlet correlation with error at most `q * E`. -/
theorem dirichlet_correlation_truncate {q : ℕ} [NeZero q] (S : Finset ℕ) (w : ℕ → ℂ)
    (v z : DirichletCharacter ℂ q × ℝ) (f : SchwartzMap ℝ ℂ)
    (hs : ∀ n : ℤ, (∀ m ∈ S, (m : ℤ) ≠ n) → f n = 0)
    (hf :
      ∀ n ∈ S, f n = (‖w n‖ ^ 2 : ℝ) * Complex.exp ((-((v.2 - z.2) * Real.log n) : ℝ) * Complex.I))
    (U : Finset ℤ) {E : ℝ} :
    let g (a : ZMod q) (k : ℤ) :=
      ((q : ℝ)⁻¹ : ℝ) •
        ((FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / q) *
          AddCircle.fourier k (((a.val : ℝ) / q : ℝ) : UnitAddCircle))
    (∀ a, ‖∑' k, if k ∈ U then 0 else g a k‖ ≤ E) →
      ‖dirichletCorrelation S w v z - (∑ a : ZMod q, (v.1 a * star (z.1 a)) * ∑ k ∈ U, g a k)‖ ≤
        (q : ℝ) * E := by
  intro g he
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  rw [dirichlet_correlation_poisson S w v z f hs hf]
  apply residue_truncation_error_le U (fun a ↦ v.1 a * star (z.1 a)) g _ _ he
  · intro a
    rw [norm_mul, norm_star]
    exact
      (mul_le_mul (v.1.norm_le_one a) (z.1.norm_le_one a) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
  · intro a
    apply summable_poisson_terms f hq
    intro k
    rw [AddCircle.fourier_apply, Circle.norm_coe]

/-- The strict frequency range `|k| < R` as a finite set of integers. -/
noncomputable def intFrequencyBlock (R : ℝ) : Finset ℤ :=
  (Finset.Icc (-⌈R⌉) ⌈R⌉).filter (fun k ↦ |(k : ℝ)| < R)

/-- Membership in the finite frequency block is precisely the strict
cutoff condition, including when the cutoff itself is an integer. -/
theorem mem_intFrequencyBlock {R : ℝ} {k : ℤ} : k ∈ intFrequencyBlock R ↔ |(k : ℝ)| < R := by
  rw [intFrequencyBlock, Finset.mem_filter]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  have hb := (abs_lt.mp h)
  have hceil := Int.le_ceil R
  apply Finset.mem_Icc.mpr
  exact
    ⟨by exact_mod_cast ((neg_le_neg hceil).trans hb.1.le), by exact_mod_cast (hb.2.le.trans hceil)⟩

/-- Truncating the Poisson expansion of a scaled correlation at `|k| < R`
has the explicit scaled tail bound. The sum over residues cancels the
inverse covolume factor in the uniform tail estimate. -/
theorem exists_scaled_correlation_truncation {q : ℕ} [NeZero q] (w : ℝ → ℝ)
    (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w) (hw₀ : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) {L : ℝ} (hL : 0 < L)
    (S : Finset ℕ) (hi : ∀ n : ℤ, (∀ m ∈ S, (m : ℤ) ≠ n) → w ((n : ℝ) / L) = 0) :
    ∃ A : ℕ → ℝ,
      (∀ j, 0 ≤ A j) ∧
        ∀ v z : DirichletCharacter ℂ q × ℝ,
          ∃ f : SchwartzMap ℝ ℂ,
            ∀ (m : ℕ) {R : ℝ},
              0 < R →
                let P :=
                  ∑ j ∈ Finset.range (m + 3),
                    ((m + 2).choose j : ℝ) * A j * (|v.2 - z.2| + (m + 2 - j : ℕ)) ^ (m + 2 - j)
                let J :=
                  ∑ a : ZMod q,
                    (v.1 a * star (z.1 a)) *
                      ∑ k ∈ intFrequencyBlock R,
                        ((q : ℝ)⁻¹ : ℝ) •
                          ((FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / q) *
                            AddCircle.fourier k (((a.val : ℝ) / q : ℝ) : UnitAddCircle))
                ‖dirichletCorrelation S (fun n ↦ (w (n / L) : ℂ)) v z - J‖ ≤
                  ((L * P) * ((q : ℝ) / (2 * Real.pi * L)) ^ (m + 2) * (R ^ m)⁻¹) *
                    ∑' k : ℤ, (|(k : ℝ)| ^ 2)⁻¹ := by
  obtain ⟨A, hA, hphase⟩ := exists_scaled_log_phase_tail w hw hw₀
  refine ⟨A, hA, ?_⟩
  intro v z
  obtain ⟨f, hf, htail⟩ := hphase hL (v.2 - z.2)
  refine ⟨f, ?_⟩
  intro m R hR P J
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  let E :=
    ((q : ℝ)⁻¹ * (L * P) * ((q : ℝ) / (2 * Real.pi * L)) ^ (m + 2) * (R ^ m)⁻¹) *
      ∑' k : ℤ, (|(k : ℝ)| ^ 2)⁻¹
  have h :=
    dirichlet_correlation_truncate (E := E) S (fun n ↦ (w (n / L) : ℂ)) v z f
      (fun n hn ↦ by
        rw [hf, hi n hn]
        simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), Complex.ofReal_zero, zero_mul])
      (fun n _ ↦ by rw [hf, Complex.norm_real, Real.norm_eq_abs, sq_abs]) (intFrequencyBlock R)
  refine (h (fun a ↦ ?_)).trans_eq ?_
  · have ht :=
      htail m hq hR (fun k ↦ AddCircle.fourier k (((a.val : ℝ) / q : ℝ) : UnitAddCircle))
        (fun k ↦ by rw [AddCircle.fourier_apply, Circle.norm_coe])
    simpa only [mem_intFrequencyBlock, ← not_le, ite_not] using ht
  · change
      (q : ℝ) * (((q : ℝ)⁻¹ * (L * P) * ((q : ℝ) / (2 * Real.pi * L)) ^ (m + 2) * (R ^ m)⁻¹) * _) =
        _
    simp only [← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]

private theorem character_mul_star_apply {q : ℕ} (χ ψ : DirichletCharacter ℂ q) (a : ZMod q) :
    χ a * star (ψ a) = (χ * ψ⁻¹) a := by
  rw [MulChar.mul_apply]
  by_cases ha : IsUnit a
  · have hn : ‖ψ a‖ = 1 := by
      rw [← ha.unit_spec]
      exact DirichletCharacter.unit_norm_eq_one ψ ha.unit
    rw [MulChar.inv_apply_eq_inv', Complex.inv_eq_conj hn, Complex.star_def]
  · simp only [MulChar.map_nonunit χ ha, zero_mul]

/-- Residue summation of the character product in a Poisson kernel
vanishes for distinct characters and gives the totient on the diagonal. -/
theorem sum_character_mul_star {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q) :
    (∑ a : ZMod q, χ a * star (ψ a)) =
      (by classical exact if χ = ψ then (q.totient : ℂ) else 0) := by
  classical
  simp only [character_mul_star_apply]
  by_cases h : χ = ψ
  · subst ψ
    rw [ite_eq_left rfl, mul_inv_cancel, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  · rw [ite_eq_right h, MulChar.sum_eq_zero_of_ne_one]
    exact fun he ↦ h ((mul_inv_eq_one.mp he))

/-- The zero-frequency part of a residue-weighted Poisson correlation
is supported on pairs with equal characters. -/
theorem poisson_zero_correlation {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q)
    (f : SchwartzMap ℝ ℂ) :
    (∑ a : ZMod q,
        (χ a * star (ψ a)) *
          ((q : ℝ)⁻¹ : ℝ) •
            ((FourierTransform.fourier f : ℝ → ℂ) ((0 : ℤ) / (q : ℝ)) *
              AddCircle.fourier 0 (((a.val : ℝ) / q : ℝ) : UnitAddCircle))) =
      (by
        classical
          exact
          if χ = ψ then (q.totient : ℂ) * (((q : ℝ)⁻¹ : ℝ) • (FourierTransform.fourier f : ℝ → ℂ) 0)
          else 0) := by
  classical
  simp only [Int.cast_zero, zero_div, AddCircle.fourier_zero, mul_one]
  rw [← Finset.sum_mul, sum_character_mul_star]
  by_cases h : χ = ψ
  · simp only [h, ite_true]
  · simp only [ite_eq_right h, zero_mul]

/-- Regardless of the characters, the zero-frequency correlation is at
most the integral of the absolute value of its Schwartz input. -/
theorem norm_poisson_zero_correlation_le {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q)
    (f : SchwartzMap ℝ ℂ) :
    ‖∑ a : ZMod q,
          (χ a * star (ψ a)) *
            ((q : ℝ)⁻¹ : ℝ) •
              ((FourierTransform.fourier f : ℝ → ℂ) ((0 : ℤ) / (q : ℝ)) *
                AddCircle.fourier 0 (((a.val : ℝ) / q : ℝ) : UnitAddCircle))‖ ≤
      ∫ x : ℝ, ‖f x‖ := by
  classical
  rw [poisson_zero_correlation χ ψ f]
  by_cases he : χ = ψ
  · have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    rw [ite_eq_left he, norm_mul, Complex.norm_natCast, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hq.le), ← mul_assoc, ← div_eq_mul_inv]
    have hφ : (q.totient : ℝ) / q ≤ 1 :=
      (div_le_iff₀ hq).2 (by simpa only [one_mul] using (Nat.cast_le.mpr (Nat.totient_le q)))
    exact
      ((mul_le_mul_of_nonneg_right hφ (norm_nonneg _)).trans_eq (one_mul _)).trans
        (Real.norm_fourier_le_integral_norm (f : ℝ → ℂ) 0)
  · rw [ite_eq_right he, norm_zero]
    exact MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _

/-- A uniform entry bound and a row-sum bound control the cyclic
third moment linearly in the number of samples. -/
theorem cycle_norm_le_row_sums {ι : Type*} [Fintype ι] (K : ι → ι → ℂ) {B D : ℝ} (hB : 0 ≤ B)
    (hD : 0 ≤ D) (hK : ∀ i j, ‖K i j‖ ≤ B) (hrow : ∀ i, (∑ j, ‖K i j‖) ≤ D) :
    ‖∑ i, ∑ j, ∑ k, K i j * (K j k * K k i)‖ ≤ (Fintype.card ι : ℝ) * (B * D ^ 2) := by
  have hinner (i j : ι) : ‖∑ k, K i j * (K j k * K k i)‖ ≤ ‖K i j‖ * (B * D) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    calc
      _ ≤ ∑ k, ‖K i j‖ * (‖K j k‖ * B) :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK k i) (norm_nonneg _))
            (norm_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, mul_comm B D]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hrow j) hB) (norm_nonneg _)
  calc
    _ ≤ ∑ i, B * D ^ 2 :=
      (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ ↦ by
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hinner i j).trans ?_)
          rw [← Finset.sum_mul]
          exact (mul_le_mul_of_nonneg_right (hrow i) (mul_nonneg hB hD)).trans_eq (by ring))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

/-- The all-zero-frequency cyclic contribution needs row-sum bounds only
within a single character, since the residue sum kills all other pairs. -/
theorem poisson_zero_cycle_le {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (χ : ι → DirichletCharacter ℂ q) (f : ι → ι → SchwartzMap ℝ ℂ) {B D : ℝ} (hB : 0 ≤ B)
    (hD : 0 ≤ D) (hentry : ∀ i j, (∫ x : ℝ, ‖f i j x‖) ≤ B)
    (hrow :
      ∀ i,
        ∀ U : Finset ι,
          (∀ j ∈ U, χ i = χ j) → (∑ j ∈ U, ‖(FourierTransform.fourier (f i j) : ℝ → ℂ) 0‖) ≤ D) :
    let K (i j : ι) :=
      ∑ a : ZMod q,
        (χ i a * star (χ j a)) *
          ((q : ℝ)⁻¹ : ℝ) •
            ((FourierTransform.fourier (f i j) : ℝ → ℂ) ((0 : ℤ) / (q : ℝ)) *
              AddCircle.fourier 0 (((a.val : ℝ) / q : ℝ) : UnitAddCircle))
    ‖∑ i, ∑ j, ∑ k, K i j * (K j k * K k i)‖ ≤ (Fintype.card ι : ℝ) * (B * D ^ 2) := by
  classical
  intro K
  refine
    cycle_norm_le_row_sums K hB hD
      (fun i j ↦ (norm_poisson_zero_correlation_le (χ i) (χ j) (f i j)).trans (hentry i j)) ?_
  intro i
  let U := Finset.univ.filter (fun j ↦ χ i = χ j)
  have he (j : ι) : j ∉ U → K i j = 0 := by
    intro hj
    have hn : χ i ≠ χ j := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    dsimp only [K]
    rw [poisson_zero_correlation, ite_eq_right hn]
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hφ : (q.totient : ℝ) * (q : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hq).2 (by simpa only [one_mul] using (Nat.cast_le.mpr (Nat.totient_le q)))
  rw [← Finset.sum_subset (Finset.subset_univ U) (fun j _ hj ↦ by rw [he j hj, norm_zero])]
  refine (Finset.sum_le_sum fun j hj ↦ ?_).trans (hrow i U (fun j hj ↦ (Finset.mem_filter.mp hj).2))
  have hc := (Finset.mem_filter.mp hj).2
  dsimp only [K]
  rw [poisson_zero_correlation, ite_eq_left hc, norm_mul, Complex.norm_natCast, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hq.le), ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hφ (norm_nonneg _)).trans_eq (one_mul _)

/-- The zero-frequency integral of the scaled phase is a fixed Fourier
transform in the height difference. Scaling contributes only the length
and a unit-modulus phase. -/
theorem scaled_phase_zero_fourier (w : ℝ → ℝ) (hw₀ : ∀ x < 1, w x = 0) {L : ℝ} (hL : 0 < L) (t : ℝ)
    (f : SchwartzMap ℝ ℂ)
    (hf : ∀ x : ℝ, f x = (w (x / L) ^ 2 : ℝ) * Complex.exp ((-(t * Real.log x) : ℝ) * Complex.I)) :
    (FourierTransform.fourier f : ℝ → ℂ) 0 =
      (L : ℂ) * Complex.exp ((-(t * Real.log L) : ℝ) * Complex.I) *
        FourierTransform.fourier (fun u : ℝ ↦ ((Real.exp u * w (Real.exp u) ^ 2 : ℝ) : ℂ))
          (t / (2 * Real.pi)) := by
  let g (u : ℝ) : ℂ := (Real.exp u * w (Real.exp u) ^ 2 : ℝ)
  let p := Complex.exp ((-(t * Real.log L) : ℝ) * Complex.I)
  rw [hybrid_fourier_exp]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  have hscale := MeasureTheory.Measure.integral_comp_mul_left (f : ℝ → ℂ) L
  rw [abs_of_pos (inv_pos.mpr hL)] at hscale
  have hs : (∫ x : ℝ, f x) = (L : ℂ) * ∫ x : ℝ, f (L * x) := by
    rw [hscale, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hL.ne',
      Complex.ofReal_one, one_mul]
  rw [hs, ←
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0 : ℝ)) (f :=
      fun x ↦ f (L * x))
      (fun x hx ↦ by
        have hx₀ : x ≤ 0 := le_of_not_gt hx
        rw [hf, mul_div_cancel_left₀ _ hL.ne', hw₀ x (hx₀.trans_lt zero_lt_one)]
        simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), Complex.ofReal_zero, zero_mul])]
  rw [← MeasureTheory.integral_comp_exp, Real.fourier_real_eq_integral_exp_smul]
  rw [mul_assoc]
  apply congrArg ((L : ℂ) * ·)
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with u
  rw [hf, mul_div_cancel_left₀ _ hL.ne', Real.log_mul hL.ne' (Real.exp_pos u).ne', Real.log_exp]
  have he : -(t * (Real.log L + u)) = -(t * Real.log L) + -(t * u) := by ring
  rw [he, Complex.ofReal_add, add_mul, Complex.exp_add]
  change _ = p * (Complex.exp _ • g u)
  rw [smul_eq_mul, Complex.real_smul]
  dsimp only [p, g]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [show
      -2 * (Real.pi : ℂ) * u * ((t : ℂ) / (2 * Real.pi)) * Complex.I = -((t : ℂ) * u) * Complex.I
      by
      have hp : 2 * (Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
      rw [neg_mul, neg_mul, neg_mul, mul_right_comm (2 * (Real.pi : ℂ)), mul_div_cancel₀ _ hp]]
  ring

/-- For a smooth cutoff on `[1,2]`, any derivative order gives a
zero-frequency bound with denominator `1 + |t|^m`, uniformly in `L` and `t`. -/
theorem exists_scaled_phase_zero_decay_pow (w : ℝ → ℝ) (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w)
    (hw₀ : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) (m : ℕ) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {L : ℝ},
          0 < L →
            ∀ (t : ℝ) (f : SchwartzMap ℝ ℂ),
              (∀ x : ℝ,
                  f x = (w (x / L) ^ 2 : ℝ) * Complex.exp ((-(t * Real.log x) : ℝ) * Complex.I)) →
                ‖(FourierTransform.fourier f : ℝ → ℂ) 0‖ ≤ L * C / (1 + |t| ^ m) := by
  let g (u : ℝ) : ℂ := (Real.exp u * w (Real.exp u) ^ 2 : ℝ)
  have hg : HasCompactSupport g :=
    HasCompactSupport.intro (K := Set.Icc 0 (Real.log 2)) isCompact_Icc
      (fun u hu ↦ by
        have h : Real.exp u ∉ Set.Icc (1 : ℝ) 2 := fun hx ↦
          hu ⟨(Real.one_le_exp_iff).mp hx.1, (Real.le_log_iff_exp_le (by norm_num only)).2 hx.2⟩
        simp only [g, hw₀ _ h, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, Complex.ofReal_zero])
  have hgs : ContDiff ℝ (↑(⊤ : ℕ∞)) g :=
    ContDiff.continuousLinearMap_comp Complex.ofRealCLM
      (Real.contDiff_exp.mul (hw.comp Real.contDiff_exp |>.pow 2))
  let G := hg.toSchwartzMap hgs
  let C := (∫ u : ℝ, ‖G u‖) + ∫ u : ℝ, ‖iteratedDeriv m G u‖
  refine
    ⟨C, by
      exact
        add_nonneg (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
          (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _),
      ?_⟩
  intro L hL t f hf
  have hπ : (0 : ℝ) < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have hn := Real.norm_fourier_le_integral_norm (G : ℝ → ℂ) (t / (2 * Real.pi))
  have hd := schwartz_fourier_deriv_le G m (t / (2 * Real.pi))
  rw [abs_div, abs_of_pos hπ, mul_div_cancel₀ _ hπ.ne'] at hd
  have hu : ‖(FourierTransform.fourier G : ℝ → ℂ) (t / (2 * Real.pi))‖ ≤ C / (1 + |t| ^ m) := by
    apply (le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg (abs_nonneg _) _))).2
    rw [mul_comm, add_mul, one_mul]
    exact add_le_add hn hd
  have he := scaled_phase_zero_fourier w (fun x hx ↦ hw₀ x (fun h ↦ hx.not_ge h.1)) hL t f hf
  change _ = (L : ℂ) * _ * FourierTransform.fourier (G : ℝ → ℂ) _ at he
  rw [he, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    zero_mul, sub_zero, Real.exp_zero, mul_one]
  exact (mul_le_mul_of_nonneg_left hu hL.le).trans_eq (mul_div_assoc _ _ _).symm

/-- For a smooth cutoff on `[1,2]`, the zero-frequency coefficient is
bounded by a constant times `L / (1 + |t|^2)`, uniformly in `L` and `t`. -/
theorem exists_scaled_phase_zero_decay (w : ℝ → ℝ) (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w)
    (hw₀ : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {L : ℝ},
          0 < L →
            ∀ (t : ℝ) (f : SchwartzMap ℝ ℂ),
              (∀ x : ℝ,
                  f x = (w (x / L) ^ 2 : ℝ) * Complex.exp ((-(t * Real.log x) : ℝ) * Complex.I)) →
                ‖(FourierTransform.fourier f : ℝ → ℂ) 0‖ ≤ L * C / (1 + |t| ^ 2) :=
  exists_scaled_phase_zero_decay_pow w hw hw₀ 2

/-- The lattice majorant for separated frequencies has value one at zero
and twice a reciprocal square elsewhere. Both branches are nonnegative,
so finite rows can be bounded by the sum over all integers. -/
private theorem separated_weight_nonneg (k : ℤ) :
    0 ≤ if k = 0 then (1 : ℝ) else 2 * (|(k : ℝ)| ^ 2)⁻¹ := by
  split
  · exact zero_le_one
  · exact mul_nonneg zero_le_two (inv_nonneg.mpr (sq_nonneg _))

/-- Unit-separated heights have uniformly bounded quadratic decay mass.
Integer floor bins give an injective index for the shifted heights. -/
theorem separated_quadratic_mass_le {ι : Type*} (U : Finset ι) (t : ι → ℝ) (a : ℝ)
    (hsep : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → 1 ≤ |t i - t j|) :
    (∑ i ∈ U, (1 + |t i - a| ^ 2)⁻¹) ≤ ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹ := by
  classical
  let g (i : ι) := ⌊t i - a⌋
  let b (k : ℤ) : ℝ := if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹
  have hi : Set.InjOn g U := by
    intro i hi j hj he
    by_contra hne
    have h₁ := Int.floor_le (t i - a)
    have h₂ := Int.lt_floor_add_one (t i - a)
    have h₃ := Int.floor_le (t j - a)
    have h₄ := Int.lt_floor_add_one (t j - a)
    change ⌊t i - a⌋ = ⌊t j - a⌋ at he
    rw [he] at h₁ h₂
    exact
      (not_lt_of_ge (hsep i hi j hj hne))
        (abs_lt.mpr ⟨by linarith only [h₁, h₄], by linarith only [h₂, h₃]⟩)
  have hp (i : ι) : (1 + |t i - a| ^ 2)⁻¹ ≤ b (g i) := by
    by_cases h : g i = 0
    · rw [show b (g i) = 1 from ite_eq_left h]
      exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
    · rw [show b (g i) = 2 * (|((g i : ℤ) : ℝ)| ^ 2)⁻¹ from ite_eq_right h]
      have hs : |((g i : ℤ) : ℝ)| ≤ |t i - a| + 1 := by
        apply abs_le.mpr
        exact
          ⟨by linarith only [Int.lt_floor_add_one (t i - a), neg_abs_le (t i - a)], by
            linarith only [Int.floor_le (t i - a), le_abs_self (t i - a)]⟩
      have hb := pow_le_pow_left₀ (abs_nonneg _) hs 2
      have hh : |((g i : ℤ) : ℝ)| ^ 2 ≤ 2 * (1 + |t i - a| ^ 2) := by
        nlinarith only [hb, sq_nonneg (|t i - a| - 1)]
      rw [← one_div, ← div_eq_mul_inv]
      exact
        (div_le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))
              (pow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr h)) _)).2
          (by simpa only [one_mul] using hh)
  have hs : Summable fun k : ℤ ↦ (|(k : ℝ)| ^ 2)⁻¹ := by
    simpa only [Real.rpow_neg (abs_nonneg _), Real.rpow_two] using
      (Real.summable_abs_int_rpow (show (1 : ℝ) < 2 by norm_num only))
  have hz : Summable fun k : ℤ ↦ if k = 0 then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := {0})
      (fun k hk ↦ ite_eq_right (fun h ↦ hk (Finset.mem_singleton.mpr h)))
  have hb : Summable b :=
    ((hs.mul_left 2).add hz).congr
      (fun k ↦ by
        by_cases hk : k = 0
        · subst k
          simp only [Int.cast_zero, abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), inv_zero,
            mul_zero, b, ite_true, zero_add]
        · simp only [b, ite_eq_right hk, add_zero])
  calc
    _ ≤ ∑ i ∈ U, b (g i) := Finset.sum_le_sum fun i _ ↦ hp i
    _ = ∑ k ∈ U.image g, b k := (Finset.sum_image hi).symm
    _ ≤ _ := hb.sum_le_tsum _ (fun k _ ↦ separated_weight_nonneg k)

/-- The all-zero Poisson cycle of unit-separated samples is bounded by a
constant times the sample count and the cube of the cutoff scale. -/
theorem exists_scaled_zero_cycle_bound {q : ℕ} [NeZero q] (w : ℝ → ℝ)
    (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w) (hw₀ : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {ι : Type} [Fintype ι] (χ : ι → DirichletCharacter ℂ q) (t : ι → ℝ)
          (_hsep : ∀ i j, χ i = χ j → i ≠ j → 1 ≤ |t i - t j|) {L : ℝ} (_hL : 0 < L)
          (f : ι → ι → SchwartzMap ℝ ℂ)
          (_hf :
            ∀ i j x,
              f i j x =
                (w (x / L) ^ 2 : ℝ) * Complex.exp ((-((t i - t j) * Real.log x) : ℝ) * Complex.I)),
          let K (i j : ι) :=
            ∑ a : ZMod q,
              (χ i a * star (χ j a)) *
                ((q : ℝ)⁻¹ : ℝ) •
                  ((FourierTransform.fourier (f i j) : ℝ → ℂ) ((0 : ℤ) / (q : ℝ)) *
                    AddCircle.fourier 0 (((a.val : ℝ) / q : ℝ) : UnitAddCircle))
          ‖∑ i, ∑ j, ∑ k, K i j * (K j k * K k i)‖ ≤ (Fintype.card ι : ℝ) * (C * L ^ 3) := by
  classical
  obtain ⟨B, hB, hdecay⟩ := exists_scaled_phase_zero_decay w hw hw₀
  let D := ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹
  have hD : 0 ≤ D := tsum_nonneg separated_weight_nonneg
  refine ⟨B ^ 3 * D ^ 2, mul_nonneg (pow_nonneg hB _) (sq_nonneg _), ?_⟩
  intro ι _ χ t hsep L hL f hf K
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hφ : (q.totient : ℝ) * (q : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hq).2 (by simpa only [one_mul] using (Nat.cast_le.mpr (Nat.totient_le q)))
  have hpoint (i j : ι) : ‖K i j‖ ≤ L * B * (1 + |t j - t i| ^ 2)⁻¹ := by
    dsimp only [K]
    rw [poisson_zero_correlation]
    by_cases he : χ i = χ j
    · rw [ite_eq_left he, norm_mul, Complex.norm_natCast, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hq.le), ← mul_assoc]
      refine
        (((mul_le_mul_of_nonneg_right hφ (norm_nonneg _)).trans_eq (one_mul _)).trans
              (hdecay hL (t i - t j) (f i j) (hf i j))).trans_eq
          ?_
      rw [abs_sub_comm, div_eq_mul_inv]
    · rw [ite_eq_right he, norm_zero]
      exact mul_nonneg (mul_nonneg hL.le hB) (inv_nonneg.mpr (add_nonneg zero_le_one (sq_nonneg _)))
  have hcount :=
    cycle_norm_le_row_sums K (mul_nonneg hL.le hB) (mul_nonneg (mul_nonneg hL.le hB) hD)
      (fun i j ↦
        (hpoint i j).trans
          (by
            nth_rewrite 2 [← mul_one (L * B)]
            exact
              mul_le_mul_of_nonneg_left
                (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _)))
                (mul_nonneg hL.le hB)))
      ?_
  · exact hcount.trans_eq (by ring)
  · intro i
    let U := Finset.univ.filter (fun j ↦ χ i = χ j)
    rw [←
      Finset.sum_subset (Finset.subset_univ U)
        (fun j _ hj ↦ by
          have hn : χ i ≠ χ j := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          dsimp only [K]
          rw [poisson_zero_correlation, ite_eq_right hn, norm_zero])]
    refine (Finset.sum_le_sum fun j _ ↦ hpoint i j).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hL.le hB)
    exact
      separated_quadratic_mass_le U t (t i)
        (fun j hj k hk hne ↦
          hsep j k ((Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hk).2) hne)

/-- The residue phase in the Poisson expansion is the standard additive
character evaluated at the frequency times the residue. -/
theorem poisson_phase_eq_stdAddChar {q : ℕ} [NeZero q] (a : ZMod q) (k : ℤ) :
    AddCircle.fourier k (((a.val : ℝ) / q : ℝ) : UnitAddCircle) =
      ZMod.stdAddChar ((k : ZMod q) * a) := by
  rw [AddCircle.fourier_coe_apply]
  have ha : ((a.val : ℤ) : ZMod q) = a := by rw [Int.cast_natCast, ZMod.natCast_val, ZMod.cast_id]
  conv_rhs => rw [← ha, ← Int.cast_mul, ZMod.stdAddChar_coe]
  simp only [Int.cast_mul, Int.cast_natCast, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_one, div_one]
  congr 1
  ring

/-- The residue sum at each Poisson frequency is the Gauss sum of
the quotient character against the corresponding additive character. -/
theorem poisson_residue_gauss {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q) (k : ℤ) :
    (∑ a : ZMod q,
        (χ a * star (ψ a)) * AddCircle.fourier k (((a.val : ℝ) / q : ℝ) : UnitAddCircle)) =
      gaussSum (χ * ψ⁻¹) (ZMod.stdAddChar.mulShift (k : ZMod q)) := by
  simp only [poisson_phase_eq_stdAddChar, character_mul_star_apply, gaussSum,
    AddChar.mulShift_apply]

/-- The truncated correlation can be written as a sum over frequencies
with one Gauss factor and one Fourier coefficient per frequency. -/
theorem poisson_block_eq_gauss {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q)
    (f : SchwartzMap ℝ ℂ) (U : Finset ℤ) :
    (∑ a : ZMod q,
        (χ a * star (ψ a)) *
          ∑ k ∈ U,
            ((q : ℝ)⁻¹ : ℝ) •
              ((FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / q) *
                AddCircle.fourier k (((a.val : ℝ) / q : ℝ) : UnitAddCircle))) =
      ∑ k ∈ U,
        ((q : ℝ)⁻¹ : ℝ) •
          ((FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / q) *
            gaussSum (χ * ψ⁻¹) (ZMod.stdAddChar.mulShift (k : ZMod q))) := by
  simp only [Finset.mul_sum, Complex.real_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← poisson_residue_gauss χ ψ k, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- A nonzero shifted Gauss sum requires the multiplicative conductor to
divide the additive conductor. For the standard character shifted by `k`,
the latter conductor is the modulus divided by the gcd of the shift and modulus. -/
theorem cgl_gauss_conductor_dvd {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (k : ZMod q)
    (hk : gaussSum χ (ZMod.stdAddChar.mulShift k) ≠ 0) : χ.conductor ∣ q / q.gcd k.val := by
  let g := q.gcd k.val
  let d := q / g
  have hg : g ∣ q := Nat.gcd_dvd_left _ _
  have hd : d ∣ q := ⟨g, (Nat.div_mul_cancel hg).symm⟩
  obtain ⟨r, hr⟩ := Nat.gcd_dvd_right q k.val
  have hmul : k * (d : ZMod q) = 0 := by
    calc
      _ = ((k.val * d : ℕ) : ZMod q) := by rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      _ = ((q * r : ℕ) : ZMod q) := by
        congr 1
        rw [hr, mul_comm g r, mul_assoc, mul_comm g d, Nat.div_mul_cancel hg, mul_comm r q]
      _ = 0 := by rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
  apply (χ.mem_conductorSet_iff_conductor_dvd hd).mp
  apply factorsThrough_of_gaussSum_ne_zero _ hd _ hk
  rw [AddChar.mulShift_mulShift, hmul, AddChar.mulShift_zero]

/-- In a finite Gauss expansion only frequencies whose additive conductor
is divisible by the multiplicative conductor contribute. -/
theorem cgl_gauss_sum_filter {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (V : Finset ℤ)
    (a : ℤ → ℂ) :
    (∑ k ∈ V, a k * gaussSum χ (ZMod.stdAddChar.mulShift (k : ZMod q))) =
      ∑ k ∈ V.filter (fun k : ℤ ↦ χ.conductor ∣ q / q.gcd (k : ZMod q).val),
        a k * gaussSum χ (ZMod.stdAddChar.mulShift (k : ZMod q)) := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
  have hbad : ¬χ.conductor ∣ q / q.gcd (k : ZMod q).val := fun h ↦
    hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
  have hz : gaussSum χ (ZMod.stdAddChar.mulShift (k : ZMod q)) = 0 :=
    not_not.mp (fun hn ↦ hbad (cgl_gauss_conductor_dvd χ (k : ZMod q) hn))
  rw [hz, mul_zero]

/-- For a nonzero Gauss factor, the gcd of the frequency and modulus
divides the complementary factor of the multiplicative conductor. -/
theorem cgl_gauss_gcd_dvd {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (k : ZMod q)
    (hk : gaussSum χ (ZMod.stdAddChar.mulShift k) ≠ 0) : q.gcd k.val ∣ q / χ.conductor := by
  apply (Nat.dvd_div_iff_mul_dvd χ.conductor_dvd_level).2
  rw [Nat.mul_comm]
  exact (Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left q k.val)).1 (cgl_gauss_conductor_dvd χ k hk)

/-- Group a finite Gauss expansion by the gcd of its frequency with the modulus.
Only divisors of the multiplicative conductor's complementary factor are needed. -/
theorem cgl_gauss_sum_by_frequency_gcd {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (V : Finset ℤ) (a : ℤ → ℂ) :
    let r := q / χ.conductor
    let g (k : ℤ) := q.gcd (k : ZMod q).val
    let f (k : ℤ) := a k * gaussSum χ (ZMod.stdAddChar.mulShift (k : ZMod q))
    (∑ k ∈ V, f k) = ∑ d ∈ r.divisors, ∑ k ∈ V.filter (fun k ↦ g k = d), f k := by
  intro r g f
  let U := V.filter (fun k ↦ g k ∣ r)
  have hr : r ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level)
        (Nat.pos_of_ne_zero χ.conductor_ne_zero)).ne'
  have hmap (k : ℤ) (hk : k ∈ U) : g k ∈ r.divisors :=
    Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hk).2, hr⟩
  calc
    _ = ∑ k ∈ U, f k := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hU ↦ ?_
      have hz : gaussSum χ (ZMod.stdAddChar.mulShift (k : ZMod q)) = 0 :=
        not_not.mp (fun hn ↦ hU (Finset.mem_filter.mpr ⟨hk, cgl_gauss_gcd_dvd χ _ hn⟩))
      simp only [f, hz, mul_zero]
    _ = ∑ d ∈ r.divisors, ∑ k ∈ U.filter (fun k ↦ g k = d), f k :=
      (Finset.sum_fiberwise_of_maps_to hmap f).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      apply Finset.sum_congr _ (fun _ _ ↦ rfl)
      ext k
      simp only [U, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ (Nat.mem_divisors.mp hd).1⟩, h.2⟩⟩

/-- The gcd used to group residue frequencies agrees with the integer gcd,
including at negative frequencies. -/
theorem cgl_frequency_gcd_eq {q : ℕ} [NeZero q] (k : ℤ) :
    q.gcd (k : ZMod q).val = q.gcd k.natAbs := by
  have h := Int.gcd_emod k (q : ℤ)
  rw [← ZMod.val_intCast k] at h
  simpa only [Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm] using h

/-- Divide each frequency in a fixed gcd block by its gcd with the modulus.
The image sum uses exact multiplication by the gcd to recover each frequency. -/
theorem cgl_frequency_gcd_reindex {q : ℕ} [NeZero q] (V : Finset ℤ) (d : ℕ) (F : ℤ → ℂ) :
    let S := V.filter (fun k : ℤ ↦ q.gcd (k : ZMod q).val = d)
    let U := S.image (fun k ↦ k / (d : ℤ))
    (∑ k ∈ S, F k) = ∑ j ∈ U, F (j * d) := by
  intro S U
  have hmul (k : ℤ) (hk : k ∈ S) : k / (d : ℤ) * d = k := by
    have he := (Finset.mem_filter.mp hk).2
    rw [cgl_frequency_gcd_eq] at he
    exact Int.ediv_mul_cancel (Int.natCast_dvd.mpr (he ▸ Nat.gcd_dvd_right q k.natAbs))
  have hinj : Set.InjOn (fun k : ℤ ↦ k / (d : ℤ)) (↑S : Set ℤ) := fun k hk l hl h ↦
    (hmul k hk).symm.trans ((congrArg (fun j : ℤ ↦ j * d) h).trans (hmul l hl))
  rw [show U = S.image (fun k ↦ k / (d : ℤ)) from rfl, Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun k hk ↦ congrArg F (hmul k hk).symm

/-- Reduction by the frequency gcd makes the new frequency coprime to
the reduced modulus and preserves the real Fourier sample. -/
theorem cgl_frequency_gcd_reduce {q d : ℕ} [NeZero q] (k : ℤ) (hd : q.gcd k.natAbs = d) :
    let j := k / (d : ℤ)
    let r := q / d
    r.Coprime j.natAbs ∧ (k : ℝ) / q = (j : ℝ) / r := by
  intro j r
  have hq := NeZero.pos q
  have hdq : d ∣ q := hd ▸ Nat.gcd_dvd_left q k.natAbs
  have hd₀ : 0 < d := hd ▸ Nat.gcd_pos_of_pos_left k.natAbs hq
  have hqr : d * r = q := Nat.mul_div_cancel' hdq
  have hk : j * (d : ℤ) = k :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (hd ▸ Nat.gcd_dvd_right q k.natAbs))
  have habs := congrArg Int.natAbs hk
  rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm] at habs
  constructor
  · have he : d * r.gcd j.natAbs = d * 1 := by rw [← Nat.gcd_mul_left, hqr, habs, hd, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hd₀ he
  · have hc : (k : ℝ) = (j : ℝ) * (d : ℝ) := by exact_mod_cast hk.symm
    have hq' : (q : ℝ) = (d : ℝ) * (r : ℝ) := by exact_mod_cast hqr.symm
    rw [hc, hq', mul_comm (j : ℝ), mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hd₀.ne')]

/-- Factor the shifted Gauss sum into the Gauss sum at the gcd and a
character value on a unit taking the gcd to the original frequency. -/
theorem cgl_gauss_frequency_factor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (k : ZMod q) :
    ∃ u : (ZMod q)ˣ,
      k = (q.gcd k.val : ZMod q) * u ∧
        gaussSum χ (ZMod.stdAddChar.mulShift k) =
          χ⁻¹ u * gaussSum χ (ZMod.stdAddChar.mulShift (q.gcd k.val : ZMod q)) := by
  obtain ⟨d, hd, u, hu, hk⟩ := ZMod.eq_unit_mul_divisor k
  have hu' : u.val.Coprime q :=
    (ZMod.isUnit_iff_coprime u.val q).mp (by rwa [ZMod.natCast_zmod_val])
  have hcast : (((u.val * d : ℕ) : ℤ) : ZMod q) = k := by
    rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, hk]
  have hg : q.gcd k.val = d := by
    rw [← hcast, cgl_frequency_gcd_eq, Int.natAbs_natCast, Nat.gcd_comm q]
    exact Nat.gcd_mul_of_coprime_of_dvd hu' hd
  have hku : k = (q.gcd k.val : ZMod q) * ↑hu.unit := by rw [hg, hu.unit_spec, mul_comm, ← hk]
  refine ⟨hu.unit, hku, ?_⟩
  nth_rewrite 1 [hku]
  rw [← AddChar.mulShift_mulShift, gaussSum_mulShift_eq]

/-- All frequencies with the same gcd with the modulus have the same Gauss
norm. A unit factor in the frequency changes the sum only by a character value. -/
theorem cgl_gauss_norm_frequency_gcd {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (k : ZMod q) :
    ‖gaussSum χ (ZMod.stdAddChar.mulShift k)‖ =
      ‖gaussSum χ (ZMod.stdAddChar.mulShift (q.gcd k.val : ZMod q))‖ := by
  obtain ⟨u, _, h⟩ := cgl_gauss_frequency_factor χ k
  rw [h, norm_mul, DirichletCharacter.unit_norm_eq_one χ⁻¹ u, one_mul]

/-- For a lifted character, the unit phase in a gcd block is the inverse
character at the reduced integer frequency. -/
theorem cgl_gauss_factor_at_reduced_mod {d r : ℕ} [NeZero (d * r)] (χ : DirichletCharacter ℂ r)
    (j : ℤ) (h : (d * r).gcd ((j * (d : ℤ) : ℤ) : ZMod (d * r)).val = d) :
    let ρ := DirichletCharacter.changeLevel (dvd_mul_left r d) χ
    gaussSum ρ (ZMod.stdAddChar.mulShift ((j * (d : ℤ) : ℤ) : ZMod (d * r))) =
      χ⁻¹ (j : ZMod r) * gaussSum ρ (ZMod.stdAddChar.mulShift (d : ZMod (d * r))) := by
  intro ρ
  obtain ⟨u, hu, hG⟩ := cgl_gauss_frequency_factor ρ ((j * (d : ℤ) : ℤ) : ZMod (d * r))
  rw [h] at hu hG
  have hcast :
    (((u.val.val : ℤ) * (d : ℤ) : ℤ) : ZMod (d * r)) = ((j * (d : ℤ) : ℤ) : ZMod (d * r)) := by
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact (mul_comm _ _).trans hu.symm
  have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast
  rw [← sub_mul, Nat.cast_mul, mul_comm (d : ℤ)] at hdiv
  have hd : (d : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (fun hzero ↦ NeZero.ne (d * r) (by rw [hzero, zero_mul]))
  have he : ((u.val.val : ℤ) : ZMod r) = (j : ZMod r) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (Int.dvd_of_mul_dvd_mul_right hd hdiv)
  have hχ : ρ⁻¹ u = χ⁻¹ (j : ZMod r) := by
    dsimp only [ρ]
    rw [← map_inv, DirichletCharacter.changeLevel_eq_cast_of_dvd]
    rw [← ZMod.natCast_zmod_val u.val, ZMod.cast_natCast (dvd_mul_left r d), ← Int.cast_natCast, he]
  exact hG.trans (congrArg (fun z : ℂ ↦ z * _) hχ)

/-- A fixed frequency gcd block of a lifted character is a single Gauss factor
times the Fourier sum weighted by the inverse character at the reduced modulus. -/
theorem cgl_gauss_block_reduced {d r : ℕ} [NeZero (d * r)] (χ : DirichletCharacter ℂ r)
    (V : Finset ℤ) (a : ℝ → ℂ) :
    let ρ := DirichletCharacter.changeLevel (dvd_mul_left r d) χ
    let S := V.filter (fun k : ℤ ↦ (d * r).gcd (k : ZMod (d * r)).val = d)
    let U := S.image (fun k ↦ k / (d : ℤ))
    (∑ k ∈ S,
        a ((k : ℝ) / (d * r : ℕ)) * gaussSum ρ (ZMod.stdAddChar.mulShift (k : ZMod (d * r)))) =
      (∑ j ∈ U, a ((j : ℝ) / r) * χ⁻¹ (j : ZMod r)) *
        gaussSum ρ (ZMod.stdAddChar.mulShift (d : ZMod (d * r))) := by
  intro ρ S U
  let F (k : ℤ) :=
    a ((k : ℝ) / (d * r : ℕ)) * gaussSum ρ (ZMod.stdAddChar.mulShift (k : ZMod (d * r)))
  have hsum : (∑ k ∈ S, F k) = ∑ j ∈ U, F (j * d) := cgl_frequency_gcd_reindex V d F
  rw [show _ = ∑ k ∈ S, F k from rfl, hsum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
  have hg := (Finset.mem_filter.mp hk).2
  have hg' := (cgl_frequency_gcd_eq k).symm.trans hg
  have hmul : k / (d : ℤ) * d = k :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (hg' ▸ Nat.gcd_dvd_right _ _))
  have hG := cgl_gauss_factor_at_reduced_mod χ (k / (d : ℤ)) (hmul.symm ▸ hg)
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (dvd_mul_right d r) (NeZero.pos (d * r))
  dsimp only [F]
  rw [hG, hmul, (cgl_frequency_gcd_reduce k hg').2, Nat.mul_div_cancel_left r hd, mul_assoc]

/-- Divide positive frequencies in a fixed gcd class by the removed factor.
The resulting support comprises the coprime frequencies whose multiples lie in the source set. -/
theorem cgl_nat_gcd_support {d r : ℕ} (hd : 0 < d) (S : Finset ℕ) (j : ℕ) :
    j ∈ (S.filter (fun n ↦ (d * r).gcd n = d)).image (fun n ↦ n / d) ↔ j * d ∈ S ∧ r.Coprime j := by
  constructor
  · rintro hj
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hnS, hg⟩ := Finset.mem_filter.mp hn
    have he : n / d * d = n := Nat.div_mul_cancel (hg ▸ Nat.gcd_dvd_right _ _)
    refine ⟨by rwa [he], ?_⟩
    have h : d * r.gcd (n / d) = d * 1 := by
      rw [← Nat.gcd_mul_left, mul_comm d (n / d), he, hg, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hd h
  · intro hj
    have hg : (d * r).gcd (j * d) = d := by rw [mul_comm j d, Nat.gcd_mul_left, hj.2, mul_one]
    exact Finset.mem_image.mpr ⟨j * d, Finset.mem_filter.mpr ⟨hj.1, hg⟩, Nat.mul_div_cancel j hd⟩

/-- Reindex a finite gcd block by its positive reduced frequencies.
Every reduced frequency recovers its original frequency by multiplication. -/
theorem cgl_nat_gcd_sum {d r : ℕ} (S : Finset ℕ) (F : ℕ → ℂ) :
    let V := S.filter (fun n ↦ (d * r).gcd n = d)
    let U := V.image (fun n ↦ n / d)
    (∑ n ∈ V, F n) = ∑ j ∈ U, F (j * d) := by
  intro V U
  have hm (n : ℕ) (hn : n ∈ V) : n / d * d = n :=
    Nat.div_mul_cancel ((Finset.mem_filter.mp hn).2 ▸ Nat.gcd_dvd_right _ _)
  have hi : Set.InjOn (fun n : ℕ ↦ n / d) ↑V := fun n hn m hmem h ↦
    (hm n hn).symm.trans ((congrArg (· * d) h).trans (hm m hmem))
  rw [show U = V.image (fun n ↦ n / d) from rfl, Finset.sum_image hi]
  exact Finset.sum_congr rfl fun n hn ↦ congrArg F (hm n hn).symm

/-- Factor a fixed positive-frequency gcd block into a common Gauss factor
and a Dirichlet polynomial modulo the reduced level. The height phase from
dilating the frequencies is also common to the block. -/
theorem cgl_gcd_polynomial_reduce {d r : ℕ} [NeZero (d * r)] (χ : DirichletCharacter ℂ r)
    (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) (t : ℝ) :
    let ρ := DirichletCharacter.changeLevel (dvd_mul_left r d) χ
    let k (n : ℕ) : ℤ := if 0 < t then -(n : ℤ) else (n : ℤ)
    let U := (S.filter (fun n ↦ (d * r).gcd n = d)).image (fun n ↦ n / d)
    (∑ n ∈ S.filter (fun n ↦ (d * r).gcd n = d),
        gaussSum ρ (ZMod.stdAddChar.mulShift (k n : ZMod (d * r))) *
          Complex.exp ((t * Real.log n : ℝ) * Complex.I)) =
      (∑ j ∈ U, χ⁻¹ (k j : ZMod r) * Complex.exp ((t * Real.log j : ℝ) * Complex.I)) *
        (gaussSum ρ (ZMod.stdAddChar.mulShift (d : ZMod (d * r))) *
          Complex.exp ((t * Real.log d : ℝ) * Complex.I)) := by
  intro ρ k U
  have hd := Nat.pos_of_dvd_of_pos (dvd_mul_right d r) (NeZero.pos (d * r))
  rw [cgl_nat_gcd_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hmem := (cgl_nat_gcd_support hd S j).mp hj
  have hj₀ : j ≠ 0 := by
    intro he
    have h := hS _ hmem.1
    rw [he, zero_mul] at h
    exact (lt_irrefl 0) h
  have hmul : k (j * d) = k j * (d : ℤ) := by
    dsimp only [k]
    split_ifs <;> simp only [Nat.cast_mul, neg_mul]
  have habs : (k (j * d)).natAbs = j * d := by
    dsimp only [k]
    split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]
  have hg : (d * r).gcd (k (j * d) : ZMod (d * r)).val = d := by
    rw [cgl_frequency_gcd_eq, habs, mul_comm j d, Nat.gcd_mul_left, hmem.2, mul_one]
  have hG := cgl_gauss_factor_at_reduced_mod χ (k j) (hmul ▸ hg)
  rw [hmul, hG, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hj₀) (Nat.cast_ne_zero.mpr hd.ne'),
    mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  ac_rfl

/-- Remove the common dilation phase from the norm of a normalized gcd block.
The remaining factor is the representative Gauss norm divided by the original modulus. -/
theorem cgl_gcd_polynomial_norm {d r : ℕ} [NeZero (d * r)] (χ : DirichletCharacter ℂ r)
    (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) (t : ℝ) :
    let ρ := DirichletCharacter.changeLevel (dvd_mul_left r d) χ
    let k (n : ℕ) : ℤ := if 0 < t then -(n : ℤ) else (n : ℤ)
    let U := (S.filter (fun n ↦ (d * r).gcd n = d)).image (fun n ↦ n / d)
    ‖∑ n ∈ S.filter (fun n ↦ (d * r).gcd n = d),
          (((d * r : ℕ) : ℂ)⁻¹) *
            (gaussSum ρ (ZMod.stdAddChar.mulShift (k n : ZMod (d * r))) *
              Complex.exp ((t * Real.log n : ℝ) * Complex.I))‖ =
      (‖gaussSum ρ (ZMod.stdAddChar.mulShift (d : ZMod (d * r)))‖ / (d * r : ℕ)) *
        ‖∑ j ∈ U, χ⁻¹ (k j : ZMod r) * Complex.exp ((t * Real.log j : ℝ) * Complex.I)‖ := by
  intro ρ k U
  rw [← Finset.mul_sum, cgl_gcd_polynomial_reduce χ S hS t]
  simp only [norm_mul, norm_inv, ← Complex.ofReal_natCast, Complex.norm_real,
    Real.norm_of_nonneg (Nat.cast_nonneg _), Complex.norm_exp_ofReal_mul_I, mul_one, div_eq_mul_inv]
  dsimp only [U, k, ρ]
  ac_rfl

/-- A nonzero representative Gauss factor in a gcd block forces the character
to lift from the modulus divided by that gcd. -/
theorem cgl_factorsThrough_gauss_block {d r : ℕ} [NeZero (d * r)] (ρ : DirichletCharacter ℂ (d * r))
    (hG : gaussSum ρ (ZMod.stdAddChar.mulShift (d : ZMod (d * r))) ≠ 0) : ρ.FactorsThrough r := by
  refine factorsThrough_of_gaussSum_ne_zero _ (dvd_mul_left r d) ?_ hG
  rw [AddChar.mulShift_mulShift, ← Nat.cast_mul, ZMod.natCast_self, AddChar.mulShift_zero]

/-- A frequency equal to the removed factor makes the standard additive
character descend to the reduced modulus. -/
theorem cgl_stdAddChar_reduce {d r : ℕ} [NeZero (d * r)] [NeZero r] (a : ZMod (d * r)) :
    ZMod.stdAddChar.mulShift (d : ZMod (d * r)) a = ZMod.stdAddChar (a.cast : ZMod r) := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h ↦ NeZero.ne (d * r) (by rw [h, zero_mul]))
  rw [← ZMod.natCast_zmod_val a, AddChar.mulShift_apply, ZMod.cast_natCast (dvd_mul_left r d), ←
    Nat.cast_mul, ← Int.cast_natCast (R := ZMod (d * r)), ← Int.cast_natCast (R := ZMod r),
    ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  push_cast
  congr 1
  rw [show
      2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * a.val) =
        (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * a.val)
      by ring,
    mul_div_mul_left _ _ hd]

/-- A Gauss sum can be summed on the unit group because a multiplicative
character vanishes outside that group. -/
private theorem cgl_gauss_sum_units {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (e : AddChar (ZMod q) ℂ) : gaussSum χ e = ∑ u : (ZMod q)ˣ, χ u * e u := by
  classical
  symm
  apply Fintype.sum_of_injective (fun u : (ZMod q)ˣ ↦ (u : ZMod q)) Units.val_injective
  · intro a ha
    have hn : ¬IsUnit a := fun h ↦ ha ⟨h.unit, h.unit_spec⟩
    rw [MulChar.map_nonunit _ hn, zero_mul]
  · intro u
    rfl

/-- The representative Gauss sum of a lifted character is the reduced
standard Gauss sum times the size of the unit-reduction kernel. -/
theorem cgl_gauss_representative_eq {d r : ℕ} [NeZero (d * r)] [NeZero r]
    (χ : DirichletCharacter ℂ r) :
    let hd : r ∣ d * r := dvd_mul_left r d
    let u := ZMod.unitsMap hd
    let C := (Finset.univ.filter fun a ↦ u a = 1).card
    gaussSum (DirichletCharacter.changeLevel hd χ) (ZMod.stdAddChar.mulShift (d : ZMod (d * r))) =
      (C : ℂ) * gaussSum χ ZMod.stdAddChar := by
  classical
  intro hd u C
  rw [cgl_gauss_sum_units, cgl_gauss_sum_units]
  have hf (a : (ZMod (d * r))ˣ) : ((u a : (ZMod r)ˣ) : ZMod r) = (a.val.cast : ZMod r) := by rfl
  simp only [DirichletCharacter.changeLevel_eq_cast_of_dvd, cgl_stdAddChar_reduce, ← hf]
  rw [←
    Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (fun a (_ : a ∈ Finset.univ) ↦ Finset.mem_univ (u a))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hcard : (Finset.univ.filter fun a ↦ u a = b).card = C :=
    MonoidHom.card_fiber_eq_of_mem_range u (ZMod.unitsMap_surjective hd b)
      (ZMod.unitsMap_surjective hd 1)
  calc
    _ = ∑ _ ∈ Finset.univ.filter (fun a ↦ u a = b), χ b * ZMod.stdAddChar b := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]

/-- The size of the unit-reduction kernel times the reduced totient equals
the original totient, by counting all fibers of the reduction map. -/
theorem cgl_units_reduction_count {d r : ℕ} [NeZero (d * r)] [NeZero r] :
    let u := ZMod.unitsMap (dvd_mul_left r d)
    (Finset.univ.filter (fun a ↦ u a = 1)).card * r.totient = (d * r).totient := by
  classical
  intro u
  let C := (Finset.univ.filter (fun a ↦ u a = 1)).card
  rw [← ZMod.card_units_eq_totient r, ← ZMod.card_units_eq_totient (d * r)]
  calc
    _ = ∑ _ : (ZMod r)ˣ, C := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      exact Nat.mul_comm _ _
    _ = ∑ b : (ZMod r)ˣ, (Finset.univ.filter fun a ↦ u a = b).card := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      exact
        (MonoidHom.card_fiber_eq_of_mem_range u (ZMod.unitsMap_surjective (dvd_mul_left r d) b)
            (ZMod.unitsMap_surjective (dvd_mul_left r d) 1)).symm
    _ = _ := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ]

/-- The energy of a frequency gcd block factors into the squared size of
the unit-reduction kernel, the reduced Gauss norm, and the reduced Fourier sum. -/
theorem cgl_gauss_block_norm_reduced {d r : ℕ} [NeZero (d * r)] [NeZero r]
    (χ : DirichletCharacter ℂ r) (V : Finset ℤ) (a : ℝ → ℂ) :
    let ρ := DirichletCharacter.changeLevel (dvd_mul_left r d) χ
    let S := V.filter (fun k : ℤ ↦ (d * r).gcd (k : ZMod (d * r)).val = d)
    let U := S.image (fun k ↦ k / (d : ℤ))
    let C := (Finset.univ.filter (fun u ↦ ZMod.unitsMap (dvd_mul_left r d) u = 1)).card
    ‖∑ k ∈ S,
            a ((k : ℝ) / (d * r : ℕ)) * gaussSum ρ (ZMod.stdAddChar.mulShift (k : ZMod (d * r)))‖ ^
        2 =
      (C : ℝ) ^ 2 * ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 *
        ‖∑ j ∈ U, a ((j : ℝ) / r) * χ⁻¹ (j : ZMod r)‖ ^ 2 := by
  intro ρ S U C
  rw [cgl_gauss_block_reduced χ V a, cgl_gauss_representative_eq χ]
  simp only [norm_mul, Complex.norm_natCast, mul_pow]
  exact mul_comm _ _

/-- Parseval for the unnormalized standard Fourier transform on a residue ring. -/
private theorem cgl_zmod_parseval {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ k : ZMod q, ‖∑ a : ZMod q, f a * ZMod.stdAddChar (k * a)‖ ^ 2) =
      (q : ℝ) * ∑ a : ZMod q, ‖f a‖ ^ 2 := by
  classical
  let e := ZMod.stdAddChar (N := q)
  let P (a b k : ZMod q) := (f a * star (f b)) * e ((a - b) * k)
  have he (a : ZMod q) : star (e a) = e (-a) := by
    change (starRingEnd ℂ) (↑(ZMod.toCircle a) : ℂ) = ↑(ZMod.toCircle (-a))
    rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  have ho (t : ZMod q) : (∑ k : ZMod q, e (t * k)) = if t = 0 then (q : ℂ) else 0 := by
    by_cases h : t = 0
    · simp only [h, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, mul_one, ite_true]
    · rw [ite_eq_right h]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow,
    ← Complex.mul_conj']
  calc
    _ = ∑ k : ZMod q, ∑ a : ZMod q, ∑ b : ZMod q, P a b k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (∑ a : ZMod q, f a * e (k * a)) * star (∑ b : ZMod q, f b * e (k * b)) = _
      rw [star_sum, Finset.sum_mul]
      simp only [Finset.mul_sum, star_mul, he]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only [P]
      rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, mul_comm a k, mul_comm b k]
      ring
    _ = ∑ a : ZMod q, ∑ b : ZMod q, ∑ k : ZMod q, P a b k := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := by
      conv_rhs => rw [Finset.mul_sum]
      conv_lhs =>
        simp only [P, ← Finset.mul_sum, ho, sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
      exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

/-- The squared norm of the standard Gauss sum is at most the modulus
for every Dirichlet character. Unit frequencies have the same norm, so
their energy alone already costs one totient times the squared norm. -/
theorem cgl_standard_gauss_norm_sq_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 ≤ (q : ℝ) := by
  classical
  let G (k : ZMod q) := ‖gaussSum χ (ZMod.stdAddChar.mulShift k)‖ ^ 2
  have hp : (∑ k : ZMod q, G k) = (q : ℝ) * ∑ a : ZMod q, ‖χ a‖ ^ 2 := cgl_zmod_parseval χ
  have hmass : (∑ a : ZMod q, ‖χ a‖ ^ 2) = (Fintype.card (ZMod q)ˣ : ℝ) := by
    rw [←
      show (∑ _ : (ZMod q)ˣ, (1 : ℝ)) = (Fintype.card (ZMod q)ˣ : ℝ) by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]]
    symm
    apply Fintype.sum_of_injective (fun u : (ZMod q)ˣ ↦ (u : ZMod q)) Units.val_injective
    · intro a ha
      have hn : ¬IsUnit a := fun h ↦ ha ⟨h.unit, h.unit_spec⟩
      rw [MulChar.map_nonunit χ hn, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    · intro u
      rw [χ.unit_norm_eq_one, one_pow]
  have hunit (u : (ZMod q)ˣ) : G u = ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 := by
    dsimp only [G]
    rw [gaussSum_mulShift_eq, norm_mul, DirichletCharacter.unit_norm_eq_one, one_mul]
  let U : Finset (ZMod q) := Finset.univ.image (fun u : (ZMod q)ˣ ↦ (u : ZMod q))
  have hle :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) (f := G) (fun _ _ _ ↦ sq_nonneg _)
  rw [show U = Finset.univ.image (fun u : (ZMod q)ˣ ↦ (u : ZMod q)) from rfl,
    Finset.sum_image (Units.val_injective.injOn), hp, hmass] at hle
  simp only [hunit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
  have hcard : 0 < (Fintype.card (ZMod q)ˣ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [mul_comm (q : ℝ)] at hle
  exact le_of_mul_le_mul_left hle hcard

/-- Bound the Gauss factor in a reduced frequency block by the reduced modulus. -/
theorem cgl_gauss_block_norm_le_reduced {d r : ℕ} [NeZero (d * r)] [NeZero r]
    (χ : DirichletCharacter ℂ r) (V : Finset ℤ) (a : ℝ → ℂ) :
    let ρ := DirichletCharacter.changeLevel (dvd_mul_left r d) χ
    let S := V.filter (fun k : ℤ ↦ (d * r).gcd (k : ZMod (d * r)).val = d)
    let U := S.image (fun k ↦ k / (d : ℤ))
    let C := (Finset.univ.filter (fun u ↦ ZMod.unitsMap (dvd_mul_left r d) u = 1)).card
    ‖∑ k ∈ S,
            a ((k : ℝ) / (d * r : ℕ)) * gaussSum ρ (ZMod.stdAddChar.mulShift (k : ZMod (d * r)))‖ ^
        2 ≤
      (C : ℝ) ^ 2 * (r : ℝ) * ‖∑ j ∈ U, a ((j : ℝ) / r) * χ⁻¹ (j : ZMod r)‖ ^ 2 := by
  intro ρ S U C
  rw [cgl_gauss_block_norm_reduced χ V a]
  exact
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (cgl_standard_gauss_norm_sq_le χ) (sq_nonneg _)) (sq_nonneg _)

/-- A bound for reduced Fourier sums controls a gcd block of any character.
If the representative Gauss sum vanishes, the whole block vanishes. -/
theorem cgl_gauss_block_le_of_reduced {d r : ℕ} [NeZero (d * r)] [NeZero r]
    (ρ : DirichletCharacter ℂ (d * r)) (V : Finset ℤ) (a : ℝ → ℂ) {B : ℝ} (hB : 0 ≤ B) :
    let S := V.filter (fun k : ℤ ↦ (d * r).gcd (k : ZMod (d * r)).val = d)
    let U := S.image (fun k ↦ k / (d : ℤ))
    let C := (Finset.univ.filter (fun u ↦ ZMod.unitsMap (dvd_mul_left r d) u = 1)).card
    (∀ χ : DirichletCharacter ℂ r,
        ρ = DirichletCharacter.changeLevel (dvd_mul_left r d) χ →
          ‖∑ j ∈ U, a ((j : ℝ) / r) * χ⁻¹ (j : ZMod r)‖ ^ 2 ≤ B) →
      ‖∑ k ∈ S,
              a ((k : ℝ) / (d * r : ℕ)) *
                gaussSum ρ (ZMod.stdAddChar.mulShift (k : ZMod (d * r)))‖ ^
          2 ≤
        (C : ℝ) ^ 2 * (r : ℝ) * B := by
  intro S U C h
  by_cases hG : gaussSum ρ (ZMod.stdAddChar.mulShift (d : ZMod (d * r))) = 0
  · have hz (k : ℤ) (hk : k ∈ S) :
      gaussSum ρ (ZMod.stdAddChar.mulShift (k : ZMod (d * r))) = 0 := by
      apply norm_eq_zero.mp
      rw [cgl_gauss_norm_frequency_gcd, (Finset.mem_filter.mp hk).2, hG, norm_zero]
    rw [Finset.sum_eq_zero (fun k hk ↦ by rw [hz k hk, mul_zero]), norm_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hB
  · obtain ⟨hd, χ, hχ⟩ := cgl_factorsThrough_gauss_block ρ hG
    have hχ' : ρ = DirichletCharacter.changeLevel (dvd_mul_left r d) χ := hχ
    refine
      (congrArg
            (fun θ : DirichletCharacter ℂ (d * r) ↦
              ‖∑ k ∈ S,
                    a ((k : ℝ) / (d * r : ℕ)) *
                      gaussSum θ (ZMod.stdAddChar.mulShift (k : ZMod (d * r)))‖ ^
                2)
            hχ').le.trans
        ?_
    exact
      (cgl_gauss_block_norm_le_reduced χ V a).trans
        (mul_le_mul_of_nonneg_left (h χ hχ') (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))

/-- Every fiber of reduction on units embeds into the quotient range of
length `d`, by taking the integer quotient of its least residue by `r`. -/
theorem cgl_units_reduction_fiber_le {d r : ℕ} [NeZero (d * r)] [NeZero r] (b : (ZMod r)ˣ) :
    (Finset.univ.filter (fun a ↦ ZMod.unitsMap (dvd_mul_left r d) a = b)).card ≤ d := by
  classical
  let u := ZMod.unitsMap (dvd_mul_left r d)
  let S := Finset.univ.filter (fun a ↦ u a = b)
  change S.card ≤ d
  refine
    (Finset.card_le_card_of_injOn (s := S) (t := Finset.range d)
          (fun a : (ZMod (d * r))ˣ ↦ a.val.val / r) ?_ ?_).trans_eq
      (Finset.card_range d)
  · intro a _
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos r)).mpr (ZMod.val_lt a.val))
  · intro a ha c hc he
    change a.val.val / r = c.val.val / r at he
    have hres (x : (ZMod (d * r))ˣ) (hx : x ∈ S) : x.val.val % r = b.val.val := by
      have hu : (x.val.cast : ZMod r) = b.val := congrArg Units.val (Finset.mem_filter.mp hx).2
      rw [← ZMod.natCast_zmod_val x.val, ZMod.cast_natCast (dvd_mul_left r d)] at hu
      exact (ZMod.val_natCast r x.val.val).symm.trans (congrArg ZMod.val hu)
    apply Units.val_injective
    apply ZMod.val_injective
    calc
      _ = r * (a.val.val / r) + a.val.val % r := (Nat.div_add_mod _ _).symm
      _ = r * (c.val.val / r) + c.val.val % r := by rw [he, hres a ha, hres c hc]
      _ = _ := Nat.div_add_mod _ _

/-- With Poisson normalization the reduced Fourier energy costs at most
the reciprocal of the reduced modulus. -/
theorem cgl_gauss_block_normalized_le {d r : ℕ} [NeZero (d * r)] [NeZero r]
    (ρ : DirichletCharacter ℂ (d * r)) (V : Finset ℤ) (a : ℝ → ℂ) {B : ℝ} (hB : 0 ≤ B) :
    let S := V.filter (fun k : ℤ ↦ (d * r).gcd (k : ZMod (d * r)).val = d)
    let U := S.image (fun k ↦ k / (d : ℤ))
    (∀ χ : DirichletCharacter ℂ r,
        ρ = DirichletCharacter.changeLevel (dvd_mul_left r d) χ →
          ‖∑ j ∈ U, a ((j : ℝ) / r) * χ⁻¹ (j : ZMod r)‖ ^ 2 ≤ B) →
      ‖∑ k ∈ S,
                a ((k : ℝ) / (d * r : ℕ)) *
                  gaussSum ρ (ZMod.stdAddChar.mulShift (k : ZMod (d * r)))‖ ^
            2 /
          ((d * r : ℕ) : ℝ) ^ 2 ≤
        B / (r : ℝ) := by
  intro S U h
  let C := (Finset.univ.filter (fun u ↦ ZMod.unitsMap (dvd_mul_left r d) u = 1)).card
  have hC : (C : ℝ) ≤ d := Nat.cast_le.mpr (cgl_units_reduction_fiber_le (d := d) (r := r) 1)
  have hb := cgl_gauss_block_le_of_reduced ρ V a hB h
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (fun hz ↦ NeZero.ne (d * r) (by rw [hz, zero_mul]))
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hc : (C : ℝ) ^ 2 * (r : ℝ) * B ≤ (d : ℝ) ^ 2 * (r : ℝ) * B :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hC 2) (Nat.cast_nonneg _))
      hB
  refine (div_le_div_of_nonneg_right (hb.trans hc) (sq_nonneg _)).trans_eq ?_
  rw [Nat.cast_mul]
  rw [mul_pow, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hd), sq (r : ℝ),
    mul_div_mul_left _ _ hr]

/-- A shifted primitive Gauss sum has squared norm bounded by the
conductor, with equality precisely at unit frequencies. -/
theorem primitive_shifted_gauss_normSq_le {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (k : ZMod q) :
    Complex.normSq (gaussSum χ (ZMod.stdAddChar.mulShift k)) = if IsUnit k then (q : ℝ) else 0 := by
  rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ k, Complex.normSq_mul,
    gaussSum_normSq_eq_q hq χ hχ]
  by_cases hk : IsUnit k
  · have hn : ‖χ⁻¹ k‖ = 1 := by
      rw [← hk.unit_spec]
      exact DirichletCharacter.unit_norm_eq_one χ⁻¹ hk.unit
    rw [ite_eq_left hk, Complex.normSq_eq_norm_sq, hn, one_pow, one_mul]
  · rw [ite_eq_right hk, MulChar.map_nonunit χ⁻¹ hk, Complex.normSq_zero, zero_mul]

/-- At a coprime complementary factor, the lifted primitive Gauss sum
retains its conductor bound times the Ramanujan factor, including at
nonunit frequencies of the full modulus. -/
theorem lifted_primitive_gauss_normSq_le {d r : ℕ} [NeZero d] [NeZero r] (hd : 1 < d)
    (hcop : d.Coprime r) (χ : DirichletCharacter ℂ d) (hχ : χ.IsPrimitive) (k : ZMod (d * r)) :
    Complex.normSq
        (gaussSum (DirichletCharacter.changeLevel (Nat.dvd_mul_right d r) χ)
          (ZMod.stdAddChar.mulShift k)) ≤
      (d : ℝ) * Complex.normSq (ramanujanSum r k.val) := by
  have hk : (k.val : ZMod (d * r)) = k := by rw [ZMod.natCast_val, ZMod.cast_id]
  nth_rewrite 1 [← hk]
  rw [← mul_one (DirichletCharacter.changeLevel (Nat.dvd_mul_right d r) χ), ←
    map_one (DirichletCharacter.changeLevel (R := ℂ) (Nat.dvd_mul_left r d)),
    gauss_principal_crt hcop χ k.val, Complex.normSq_mul, Complex.normSq_mul,
    primitive_shifted_gauss_normSq_le hd χ hχ]
  have hu : ‖χ (((ZMod.isUnit_iff_coprime r d).2 hcop.symm).unit : ZMod d)‖ = 1 :=
    DirichletCharacter.unit_norm_eq_one χ _
  rw [Complex.normSq_eq_norm_sq, hu, one_pow, one_mul]
  exact
    mul_le_mul_of_nonneg_right
      (by
        split
        · exact le_rfl
        · exact Nat.cast_nonneg _)
      (Complex.normSq_nonneg _)

/-- For a Poisson coefficient with conductor equal to the coprime
factor `d`, the quotient character's Gauss factor is bounded by its
conductor and the complementary Ramanujan sum. -/
theorem poisson_quotient_gauss_le {d r : ℕ} [NeZero d] [NeZero r] (hd : 1 < d) (hcop : d.Coprime r)
    (χ ψ : DirichletCharacter ℂ (d * r)) (hcon : (χ * ψ⁻¹).conductor = d) (k : ℤ) :
    Complex.normSq
        (∑ a : ZMod (d * r),
          (χ a * star (ψ a)) *
            AddCircle.fourier k (((a.val : ℝ) / ((d * r : ℕ) : ℝ)) : UnitAddCircle)) ≤
      (d : ℝ) * Complex.normSq (ramanujanSum r (k : ZMod (d * r)).val) := by
  rw [poisson_residue_gauss]
  have hprim {e q : ℕ} (hdiv : e ∣ q) (ρ : DirichletCharacter ℂ q) (he : ρ.conductor = e) :
    ∃ θ : DirichletCharacter ℂ e, θ.IsPrimitive ∧ DirichletCharacter.changeLevel hdiv θ = ρ := by
    subst e
    exact ⟨_, ρ.primitiveCharacter_isPrimitive, ρ.changeLevel_primitiveCharacter⟩
  obtain ⟨θ, hp, he⟩ := hprim (Nat.dvd_mul_right d r) (χ * ψ⁻¹) hcon
  rw [← he]
  exact lifted_primitive_gauss_normSq_le hd hcop θ hp (k : ZMod (d * r))

/-- At a prime modulus the Ramanujan factor is at most the gcd of the
frequency and the modulus. The nonzero residue case has norm one. -/
theorem ramanujan_prime_norm_le_gcd {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ‖@ramanujanSum p n ⟨hp.ne_zero⟩‖ ≤ (p.gcd n : ℝ) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases h : p ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [Nat.gcd_eq_left (dvd_mul_right p k)]
    exact (ramanujan_norm_bound p (p * k)).trans (Nat.cast_le.mpr (Nat.totient_le p))
  · have hc := hp.coprime_iff_not_dvd.mpr h
    rw [hc.gcd_eq_one, ramanujan_eq_at_one hc.symm, ramanujan_prime_one, norm_neg, norm_one,
      Nat.cast_one]

/-- Coprime multiplicativity bounds a squarefree Ramanujan sum by the
greatest common divisor of its modulus and frequency. -/
theorem ramanujan_squarefree_norm_le_gcd (r n : ℕ) (hr : 0 < r) (hs : Squarefree r) :
    ‖@ramanujanSum r n ⟨hr.ne'⟩‖ ≤ (r.gcd n : ℝ) := by
  revert hr hs
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr hs
    by_cases hr₁ : r = 1
    · subst r
      exact (ramanujan_norm_bound 1 n).trans_eq (by rw [Nat.totient_one, Nat.gcd_one_left])
    · obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd hr₁
      have hm := Nat.pos_of_dvd_of_pos (dvd_mul_left m p) hr
      have hms := hs.squarefree_of_dvd (dvd_mul_left m p)
      have hcop := Nat.coprime_of_squarefree_mul hs
      have hlt : m < p * m := by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hm
      let _ : NeZero p := ⟨hp.ne_zero⟩
      let _ : NeZero m := ⟨hm.ne'⟩
      rw [ramanujan_mul_coprime hcop, norm_mul]
      have hg : p.gcd n * m.gcd n ∣ (p * m).gcd n := by
        apply Nat.dvd_gcd (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        rw [Nat.gcd_comm p n, Nat.gcd_comm m n]
        exact
          (hcop.gcd_both n n).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left n p) (Nat.gcd_dvd_left n m)
      exact
        (mul_le_mul (ramanujan_prime_norm_le_gcd hp n) (ih m hlt hm hms) (norm_nonneg _)
              (Nat.cast_nonneg _)).trans
          (by
            rw [← Nat.cast_mul]
            exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n hr) hg))

/-- The Poisson residue coefficient is controlled by the conductor and
the squared gcd of the frequency with the squarefree complementary factor. -/
theorem poisson_quotient_gauss_gcd_le {d r : ℕ} [NeZero d] [NeZero r] (hd : 1 < d)
    (hcop : d.Coprime r) (hs : Squarefree r) (χ ψ : DirichletCharacter ℂ (d * r))
    (hcon : (χ * ψ⁻¹).conductor = d) (k : ℤ) :
    Complex.normSq
        (∑ a : ZMod (d * r),
          (χ a * star (ψ a)) *
            AddCircle.fourier k (((a.val : ℝ) / ((d * r : ℕ) : ℝ)) : UnitAddCircle)) ≤
      (d : ℝ) * (r.gcd (k : ZMod (d * r)).val : ℝ) ^ 2 := by
  refine (poisson_quotient_gauss_le hd hcop χ ψ hcon k).trans ?_
  rw [Complex.normSq_eq_norm_sq]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
  exact
    pow_le_pow_left₀ (norm_nonneg _)
      (ramanujan_squarefree_norm_le_gcd r _ (Nat.pos_of_ne_zero (NeZero.ne r)) hs) 2

/-- At any squarefree modulus, the shifted Gauss factor is bounded in
terms of the conductor and its complement, including conductor one. -/
theorem squarefree_gauss_normSq_le {q : ℕ} [NeZero q] (hs : Squarefree q)
    (ρ : DirichletCharacter ℂ q) (k : ZMod q) :
    Complex.normSq (gaussSum ρ (ZMod.stdAddChar.mulShift k)) ≤
      (ρ.conductor : ℝ) * ((q / ρ.conductor).gcd k.val : ℝ) ^ 2 := by
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  by_cases hc : ρ.conductor = 1
  · have he := ρ.eq_one_iff_conductor_eq_one.mpr hc
    have hk : (k.val : ZMod q) = k := by rw [ZMod.natCast_val, ZMod.cast_id]
    nth_rewrite 1 [← hk]
    rw [hc, he, gauss_one_ramanujan, Nat.div_one, Nat.cast_one, one_mul, Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (ramanujan_squarefree_norm_le_gcd q _ hq hs) 2
  let d := ρ.conductor
  let r := q / d
  have hdvd : d ∣ q := ρ.conductor_dvd_level
  have hfact : d * r = q := Nat.mul_div_cancel' hdvd
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdvd hq
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hq hdvd) hd
  have hd₁ : 1 < d := lt_of_le_of_ne hd (Ne.symm hc)
  have hcop := Nat.coprime_of_squarefree_mul (hfact ▸ hs : Squarefree (d * r))
  let _ : NeZero d := ⟨hd.ne'⟩
  let _ : NeZero r := ⟨hr.ne'⟩
  have hstep {Q : ℕ} [NeZero Q] (hQ : d * r = Q) (χ : DirichletCharacter ℂ Q) (hχ : χ.conductor = d)
    (u : ZMod Q) :
    Complex.normSq (gaussSum χ (ZMod.stdAddChar.mulShift u)) ≤ (d : ℝ) * (r.gcd u.val : ℝ) ^ 2 := by
    subst Q
    have hprim {e N : ℕ} (he : e ∣ N) (ψ : DirichletCharacter ℂ N) (hψ : ψ.conductor = e) :
      ∃ θ : DirichletCharacter ℂ e, θ.IsPrimitive ∧ DirichletCharacter.changeLevel he θ = ψ := by
      subst e
      exact ⟨_, ψ.primitiveCharacter_isPrimitive, ψ.changeLevel_primitiveCharacter⟩
    obtain ⟨θ, hp, he⟩ := hprim (Nat.dvd_mul_right d r) χ hχ
    rw [← he]
    refine (lifted_primitive_gauss_normSq_le hd₁ hcop θ hp u).trans ?_
    rw [Complex.normSq_eq_norm_sq]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
    exact
      pow_le_pow_left₀ (norm_nonneg _)
        (ramanujan_squarefree_norm_le_gcd r _ hr (hs.squarefree_of_dvd (hfact ▸ dvd_mul_left r d)))
        2
  exact hstep hfact ρ rfl k

/-- The residue factor in the truncated Poisson correlation satisfies the
squarefree Gauss bound at every frequency. -/
theorem squarefree_poisson_residue_le {q : ℕ} [NeZero q] (hs : Squarefree q)
    (χ ψ : DirichletCharacter ℂ q) (k : ℤ) :
    let d := (χ * ψ⁻¹).conductor
    Complex.normSq
        (∑ a : ZMod q,
          (χ a * star (ψ a)) * AddCircle.fourier k (((a.val : ℝ) / q : ℝ) : UnitAddCircle)) ≤
      (d : ℝ) * ((q / d).gcd (k : ZMod q).val : ℝ) ^ 2 := by
  intro d
  rw [poisson_residue_gauss]
  exact squarefree_gauss_normSq_le hs (χ * ψ⁻¹) (k : ZMod q)

/-- The sum of the gcd weights on the first `M` positive frequencies is
at most `M` times the number of divisors of the complementary modulus. -/
theorem sum_frequency_gcd_le (r M : ℕ) (hr : 0 < r) :
    (∑ k ∈ Finset.range M, r.gcd (k + 1)) ≤ M * r.divisors.card := by
  classical
  have hpoint (k : ℕ) : r.gcd (k + 1) ≤ ∑ d ∈ r.divisors, if d ∣ k + 1 then d else 0 := by
    have hd := Nat.gcd_dvd_right r (k + 1)
    have hm : r.gcd (k + 1) ∈ r.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hr.ne'⟩
    have h :=
      Finset.single_le_sum (f := fun d ↦ if d ∣ k + 1 then d else 0) (fun d _ ↦ Nat.zero_le _) hm
    simpa only [ite_eq_left hd] using h
  calc
    _ ≤ ∑ k ∈ Finset.range M, ∑ d ∈ r.divisors, if d ∣ k + 1 then d else 0 :=
      Finset.sum_le_sum fun k _ ↦ hpoint k
    _ = ∑ d ∈ r.divisors, ∑ k ∈ Finset.range M, if d ∣ k + 1 then d else 0 := Finset.sum_comm
    _ ≤ ∑ _ ∈ r.divisors, M := by
      apply Finset.sum_le_sum
      intro d _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_multiples]
      exact Nat.div_mul_le_self _ _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]

/-- Summing the absolute Gauss factors on the first positive frequencies
costs one square-root conductor factor and one divisor-count factor. -/
theorem sum_squarefree_gauss_norm_le {q : ℕ} [NeZero q] (hs : Squarefree q)
    (ρ : DirichletCharacter ℂ q) (M : ℕ) :
    let r := q / ρ.conductor
    (∑ k ∈ Finset.range M, ‖gaussSum ρ (ZMod.stdAddChar.mulShift ((k + 1 : ℕ) : ZMod q))‖) ≤
      Real.sqrt ρ.conductor * (M * r.divisors.card : ℕ) := by
  intro r
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd := ρ.conductor_dvd_level
  have hq' : r ∣ q := Nat.div_dvd_of_dvd hd
  have hr := Nat.pos_of_dvd_of_pos hq' hq
  have hpoint (n : ℕ) :
    ‖gaussSum ρ (ZMod.stdAddChar.mulShift (n : ZMod q))‖ ≤
      Real.sqrt ρ.conductor * (r.gcd n : ℝ) := by
    have h := squarefree_gauss_normSq_le hs ρ (n : ZMod q)
    rw [Complex.normSq_eq_norm_sq, ZMod.val_natCast] at h
    have hdiv : r.gcd (n % q) ∣ r.gcd n := by
      apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      have he : r.gcd (n % q) ∣ n % q + q * (n / q) :=
        Nat.dvd_add (Nat.gcd_dvd_right _ _)
          (dvd_mul_of_dvd_left ((Nat.gcd_dvd_left _ _).trans hq') _)
      exact he.trans (dvd_of_eq (Nat.mod_add_div n q))
    have hg : (r.gcd (n % q) : ℝ) ≤ r.gcd n :=
      Nat.cast_le.mpr (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hr) hdiv)
    refine le_of_not_gt fun hbad ↦ ?_
    have hsq :=
      pow_lt_pow_left₀ hbad (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
        (by decide : (2 : ℕ) ≠ 0)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    exact
      (not_lt_of_ge
          (h.trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hg 2)
              (Nat.cast_nonneg _))))
        hsq
  calc
    _ ≤ ∑ k ∈ Finset.range M, Real.sqrt ρ.conductor * (r.gcd (k + 1) : ℝ) :=
      Finset.sum_le_sum fun k _ ↦ hpoint (k + 1)
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← Nat.cast_sum]
      exact
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (sum_frequency_gcd_le r M hr))
          (Real.sqrt_nonneg _)

/-- With exactly one nonzero edge frequency, the two zero edges force all
three characters to agree. Away from the full diagonal one of the two
zero edges is off diagonal, so its smaller bound is available. -/
theorem one_nonzero_cycle_term_le {ι G : Type*} (χ : ι → G) (K J : ι → ι → ℂ) {B E F : ℝ}
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hF : 0 ≤ F) (hzero : ∀ i j, χ i ≠ χ j → K i j = 0)
    (hK : ∀ i j, ‖K i j‖ ≤ B) (hoff : ∀ i j, χ i = χ j → i ≠ j → ‖K i j‖ ≤ E)
    (hJ : ∀ i j, ‖J i j‖ ≤ F) (i j k : ι) (hne : i ≠ j ∨ j ≠ k) :
    ‖K i j * (K j k * J k i)‖ ≤ B * E * F := by
  by_cases hij : χ i = χ j
  · by_cases hjk : χ j = χ k
    · rw [norm_mul, norm_mul]
      rcases hne with h | h
      · have hb := mul_le_mul (hK j k) (hJ k i) (norm_nonneg _) hB
        exact
          (mul_le_mul (hoff i j hij h) hb (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hE).trans_eq
            (by ring)
      · have hb := mul_le_mul (hoff j k hjk h) (hJ k i) (norm_nonneg _) hE
        exact
          (mul_le_mul (hK i j) hb (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hB).trans_eq
            (by ring)
    · rw [hzero j k hjk, zero_mul, mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg hB hE) hF
  · rw [hzero i j hij, zero_mul, norm_zero]
    exact mul_nonneg (mul_nonneg hB hE) hF

/-- Sum the exactly-one-nonzero contribution over triples with at least
two distinct samples. This is the single-orientation estimate. The other
orientations follow by cyclic permutation of the triple. -/
theorem one_nonzero_cycle_sum_le {ι G : Type*} [Fintype ι] [DecidableEq ι] (χ : ι → G)
    (K J : ι → ι → ℂ) {B E F : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hzero : ∀ i j, χ i ≠ χ j → K i j = 0) (hK : ∀ i j, ‖K i j‖ ≤ B)
    (hoff : ∀ i j, χ i = χ j → i ≠ j → ‖K i j‖ ≤ E) (hJ : ∀ i j, ‖J i j‖ ≤ F) :
    ‖∑ i, ∑ j, ∑ k, if i ≠ j ∨ j ≠ k then K i j * (K j k * J k i) else 0‖ ≤
      (Fintype.card ι : ℝ) ^ 3 * (B * E * F) := by
  have hpoint (i j k : ι) : ‖if i ≠ j ∨ j ≠ k then K i j * (K j k * J k i) else 0‖ ≤ B * E * F := by
    by_cases h : i ≠ j ∨ j ≠ k
    · rw [ite_eq_left h]
      exact one_nonzero_cycle_term_le χ K J hB hE hF hzero hK hoff hJ i j k h
    · rw [ite_eq_right h, norm_zero]
      exact mul_nonneg (mul_nonneg hB hE) hF
  calc
    _ ≤ ∑ _ : ι, ∑ _ : ι, ∑ _ : ι, B * E * F :=
      (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ ↦
          (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ ↦
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hpoint i j k)))
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      ring

/-- When the nonzero edge is fixed, the off-diagonal one-frequency
contribution gains arbitrary inverse powers of the same-character spacing. -/
theorem exists_scaled_one_nonzero_bound {q : ℕ} [NeZero q] (w : ℝ → ℝ)
    (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w) (hw₀ : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) (m : ℕ) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (χ : ι → DirichletCharacter ℂ q) (t : ι → ℝ)
          {L H F : ℝ} (_hL : 0 < L) (_hH : 0 ≤ H) (_hF : 0 ≤ F)
          (_hsep : ∀ i j, χ i = χ j → i ≠ j → H ≤ |t i - t j|) (f : ι → ι → SchwartzMap ℝ ℂ)
          (_hf :
            ∀ i j x,
              f i j x =
                (w (x / L) ^ 2 : ℝ) * Complex.exp ((-((t i - t j) * Real.log x) : ℝ) * Complex.I))
          (J : ι → ι → ℂ) (_hJ : ∀ i j, ‖J i j‖ ≤ F),
          let K (i j : ι) :=
            ∑ a : ZMod q,
              (χ i a * star (χ j a)) *
                ((q : ℝ)⁻¹ : ℝ) •
                  ((FourierTransform.fourier (f i j) : ℝ → ℂ) ((0 : ℤ) / (q : ℝ)) *
                    AddCircle.fourier 0 (((a.val : ℝ) / q : ℝ) : UnitAddCircle))
          ‖∑ i, ∑ j, ∑ k, if i ≠ j ∨ j ≠ k then K i j * (K j k * J k i) else 0‖ ≤
            (Fintype.card ι : ℝ) ^ 3 * ((C * L ^ 2 * F) / (1 + H ^ m)) := by
  classical
  obtain ⟨B, hB, hdecay⟩ := exists_scaled_phase_zero_decay_pow w hw hw₀ m
  refine ⟨B ^ 2, sq_nonneg _, ?_⟩
  intro ι _ _ χ t L H F hL hH hF hsep f hf J hJ K
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hφ : (q.totient : ℝ) * (q : ℝ)⁻¹ ≤ 1 :=
    (mul_inv_le_iff₀ hq).2 (by simpa only [one_mul] using (Nat.cast_le.mpr (Nat.totient_le q)))
  have hzero (i j : ι) (h : χ i ≠ χ j) : K i j = 0 := by
    dsimp only [K]
    rw [poisson_zero_correlation, ite_eq_right h]
  have he (i j : ι) : ‖K i j‖ ≤ L * B / (1 + |t i - t j| ^ m) := by
    by_cases h : χ i = χ j
    · dsimp only [K]
      rw [poisson_zero_correlation, ite_eq_left h, norm_mul, Complex.norm_natCast, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hq.le), ← mul_assoc]
      exact
        ((mul_le_mul_of_nonneg_right hφ (norm_nonneg _)).trans_eq (one_mul _)).trans
          (hdecay hL _ _ (hf i j))
    · rw [hzero i j h, norm_zero]
      exact div_nonneg (mul_nonneg hL.le hB) (add_nonneg zero_le_one (pow_nonneg (abs_nonneg _) _))
  have hLB : 0 ≤ L * B := mul_nonneg hL.le hB
  have hsmall (i j : ι) (h : χ i = χ j) (hne : i ≠ j) : ‖K i j‖ ≤ L * B / (1 + H ^ m) :=
    (he i j).trans
      (div_le_div_of_nonneg_left hLB (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hH _))
        (add_le_add_right (pow_le_pow_left₀ hH (hsep i j h hne) m) 1))
  have hall (i j : ι) : ‖K i j‖ ≤ L * B :=
    (he i j).trans (div_le_self hLB (le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)))
  exact
    (one_nonzero_cycle_sum_le χ K J hLB (div_nonneg hLB (add_nonneg zero_le_one (pow_nonneg hH _)))
          hF hzero hall hsmall hJ).trans_eq
      (by ring)

/-- With a single zero-frequency edge, the cubic cycle is bounded by the
nonzero kernel's squared energy times the zero kernel's row and column bound.
The inequality uses both orientations of the two nonzero factors. -/
theorem two_nonzero_masked_cycle_le {ι : Type*} [Fintype ι] (K J : ι → ι → ℂ) (p : ι → ι → ι → Bool)
    {D : ℝ} (hrow : ∀ i, (∑ j, ‖K i j‖) ≤ D) (hcol : ∀ j, (∑ i, ‖K i j‖) ≤ D) :
    ‖∑ i, ∑ j, ∑ k, if p i j k then K i j * (J j k * J k i) else 0‖ ≤
      D * ∑ i, ∑ j, ‖J i j‖ ^ 2 := by
  have hpoint (i j k : ι) :
    ‖if p i j k then K i j * (J j k * J k i) else 0‖ ≤
      (‖K i j‖ * ‖J j k‖ ^ 2 + ‖K i j‖ * ‖J k i‖ ^ 2) / 2 := by
    by_cases h : p i j k
    · rw [ite_eq_left h]
      rw [norm_mul, norm_mul, ← mul_add, mul_div_assoc]
      exact
        mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (‖J j k‖ - ‖J k i‖)])
          (norm_nonneg _)
    · rw [ite_eq_right h, norm_zero]
      exact
        div_nonneg
          (add_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))
            (mul_nonneg (norm_nonneg _) (sq_nonneg _)))
          zero_le_two
  have hleft : (∑ i, ∑ j, ∑ k, ‖K i j‖ * ‖J j k‖ ^ 2) ≤ D * ∑ i, ∑ j, ‖J i j‖ ^ 2 := by
    simp only [← Finset.mul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact
      Finset.sum_le_sum fun j _ ↦ by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hcol j) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
  have hright : (∑ i, ∑ j, ∑ k, ‖K i j‖ * ‖J k i‖ ^ 2) ≤ D * ∑ i, ∑ j, ‖J i j‖ ^ 2 := by
    simp only [← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i k ↦ ‖J i k‖ ^ 2), Finset.mul_sum]
    exact
      Finset.sum_le_sum fun i _ ↦ by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
  calc
    _ ≤ ∑ i, ∑ j, ∑ k, (‖K i j‖ * ‖J j k‖ ^ 2 + ‖K i j‖ * ‖J k i‖ ^ 2) / 2 :=
      (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ ↦
          (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ ↦
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hpoint i j k)))
    _ ≤ _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      linarith only [hleft, hright]

/-- With one zero edge, the bound by the nonzero energy also holds
for the unmasked cycle. -/
theorem two_nonzero_cycle_energy_le {ι : Type*} [Fintype ι] (K J : ι → ι → ℂ) {D : ℝ}
    (hrow : ∀ i, (∑ j, ‖K i j‖) ≤ D) (hcol : ∀ j, (∑ i, ‖K i j‖) ≤ D) :
    ‖∑ i, ∑ j, ∑ k, K i j * (J j k * J k i)‖ ≤ D * ∑ i, ∑ j, ‖J i j‖ ^ 2 := by
  simpa only [ite_true] using two_nonzero_masked_cycle_le K J (fun _ _ _ ↦ true) hrow hcol

/-- A finite triple sum is invariant under cyclic rotation of its indices. -/
private theorem sum_cycle_rotate {ι : Type*} [Fintype ι] (f : ι → ι → ι → ℂ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ i, ∑ j, ∑ k, f k i j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Sum the three placements of a single zero-frequency edge in a cubic cycle.
A cyclically invariant mask permits all three placements to use the same energy estimate. -/
theorem two_nonzero_cycle_group_le {ι : Type*} [Fintype ι] (K J : ι → ι → ℂ) (p : ι → ι → ι → Bool)
    (hp : ∀ i j k, p k i j = p i j k) {D : ℝ} (hrow : ∀ i, (∑ j, ‖K i j‖) ≤ D)
    (hcol : ∀ j, (∑ i, ‖K i j‖) ≤ D) :
    ‖∑ i,
          ∑ j,
            ∑ k,
              if p i j k then
                K i j * (J j k * J k i) + J i j * (K j k * J k i) + J i j * (J j k * K k i)
              else 0‖ ≤
      3 * (D * ∑ i, ∑ j, ‖J i j‖ ^ 2) := by
  let f (i j k : ι) := if p i j k then K i j * (J j k * J k i) else 0
  have he (i j k : ι) :
    (if p i j k then K i j * (J j k * J k i) + J i j * (K j k * J k i) + J i j * (J j k * K k i)
      else 0) =
      f i j k + f j k i + f k i j := by
    dsimp only [f]
    have hj := (hp k i j).trans (hp i j k)
    by_cases h : p i j k = true
    · simp only [ite_eq_left h, ite_eq_left (hj.trans h), ite_eq_left ((hp i j k).trans h)]
      ring
    · simp only [ite_eq_right h, ite_eq_right (fun hn ↦ h (hj.symm.trans hn)),
        ite_eq_right (fun hn ↦ h ((hp i j k).symm.trans hn)), add_zero]
  have h₁ := sum_cycle_rotate f
  have h₂ := sum_cycle_rotate (fun i j k ↦ f k i j)
  simp only [he, Finset.sum_add_distrib, ← h₂, ← h₁]
  have h := two_nonzero_masked_cycle_le K J p hrow hcol
  change ‖∑ i, ∑ j, ∑ k, f i j k‖ ≤ _ at h
  have ht (z : ℂ) : z + z + z = (3 : ℂ) * z := by ring
  rw [ht, norm_mul]
  simp only [show ‖(3 : ℂ)‖ = (3 : ℝ) by exact (Complex.norm_natCast 3)]
  exact mul_le_mul_of_nonneg_left h (by norm_num only)

/-- The sum of the cycles with two nonzero-frequency edges, with the equal-index triples
removed, is bounded by three times the zero kernel's row and column bound times the energy. -/
theorem two_nonzero_off_diagonal_le {ι : Type*} [Fintype ι] [DecidableEq ι] (K J : ι → ι → ℂ)
    {D : ℝ} (hrow : ∀ i, (∑ j, ‖K i j‖) ≤ D) (hcol : ∀ j, (∑ i, ‖K i j‖) ≤ D) :
    ‖∑ i,
          ∑ j,
            ∑ k,
              if i ≠ j ∨ j ≠ k then
                K i j * (J j k * J k i) + J i j * (K j k * J k i) + J i j * (J j k * K k i)
              else 0‖ ≤
      3 * (D * ∑ i, ∑ j, ‖J i j‖ ^ 2) := by
  have hp (i j k : ι) : decide (k ≠ i ∨ i ≠ j) = decide (i ≠ j ∨ j ≠ k) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      exact
        h.elim
          (fun hki ↦
            or_iff_not_imp_left.mpr fun hij hjk ↦ hki (hjk.symm.trans (not_ne_iff.mp hij).symm))
          Or.inl
    · intro h
      exact
        h.elim Or.inr
          (fun hjk ↦
            or_iff_not_imp_left.mpr fun hki hij ↦ hjk (hij.symm.trans (not_ne_iff.mp hki).symm))
  simpa only [decide_eq_true_eq] using
    two_nonzero_cycle_group_le K J (fun i j k ↦ decide (i ≠ j ∨ j ≠ k)) hp hrow hcol

/-- The last two powers obtained from the cubic estimate in CGL §11.2
are each bounded by one of the principal powers. The active comparison
changes at length `P^(5/6)`. -/
theorem cgl_extra_powers_le {P L σ : ℝ} (hP : 1 ≤ P) (hL : 1 ≤ L) (hσ : 7 / 10 ≤ σ) :
    P * L ^ (9 / 2 - 7 * σ) + P ^ (18 / 19 : ℝ) * L ^ ((72 - 112 * σ) / 19) ≤
      2 * (P ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ) + P ^ (4 / 3 : ℝ) * L ^ (2 - 4 * σ)) := by
  have hp := zero_lt_one.trans_le hP
  have hl := zero_lt_one.trans_le hL
  have hn := mul_nonneg (sub_nonneg.mpr hσ) (Real.log_nonneg hL)
  let U := P ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ)
  let V := P ^ (4 / 3 : ℝ) * L ^ (2 - 4 * σ)
  have hlog (a b : ℝ) : Real.log (P ^ a * L ^ b) = a * Real.log P + b * Real.log L := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hp a).ne' (Real.rpow_pos_of_pos hl b).ne',
      Real.log_rpow hp, Real.log_rpow hl]
  have hfirst : Real.log (P * L ^ (9 / 2 - 7 * σ)) = Real.log P + (9 / 2 - 7 * σ) * Real.log L := by
    rw [Real.log_mul hp.ne' (Real.rpow_pos_of_pos hl _).ne', Real.log_rpow hl]
  have hprod (a b : ℝ) := mul_pos (Real.rpow_pos_of_pos hp a) (Real.rpow_pos_of_pos hl b)
  have hU : 0 < U := hprod _ _
  have hV : 0 < V := hprod _ _
  have hPL := mul_pos hp (Real.rpow_pos_of_pos hl (9 / 2 - 7 * σ))
  by_cases h : L ≤ P ^ (5 / 6 : ℝ)
  · have hc := Real.log_le_log hl h
    rw [Real.log_rpow hp] at hc
    have ha : P * L ^ (9 / 2 - 7 * σ) ≤ V := by
      apply (Real.log_le_log_iff hPL hV).mp
      rw [hfirst, show Real.log V = _ from hlog _ _]
      linarith only [hc, hn]
    have hb : P ^ (18 / 19 : ℝ) * L ^ ((72 - 112 * σ) / 19) ≤ V := by
      apply (Real.log_le_log_iff (hprod _ _) hV).mp
      rw [hlog, show Real.log V = _ from hlog _ _]
      linarith only [hc, hn]
    change _ ≤ 2 * (U + V)
    linarith only [ha, hb, hU.le]
  · have hc := Real.log_le_log (Real.rpow_pos_of_pos hp _) (le_of_not_ge h)
    rw [Real.log_rpow hp] at hc
    have ha : P * L ^ (9 / 2 - 7 * σ) ≤ U := by
      apply (Real.log_le_log_iff hPL hU).mp
      rw [hfirst, show Real.log U = _ from hlog _ _]
      linarith only [hc, hn]
    have hb : P ^ (18 / 19 : ℝ) * L ^ ((72 - 112 * σ) / 19) ≤ U := by
      apply (Real.log_le_log_iff (hprod _ _) hU).mp
      rw [hlog, show Real.log U = _ from hlog _ _]
      linarith only [hc, hn]
    change _ ≤ 2 * (U + V)
    linarith only [ha, hb, hV.le]

/-- The five-power large-value estimate reduces to the three local powers
needed for smooth-modulus subdivision. -/
theorem cgl_three_terms_of_five {P L σ C V : ℝ} (hP : 1 ≤ P) (hL : 1 ≤ L) (hσ : 7 / 10 ≤ σ)
    (hC : 0 ≤ C)
    (h :
      V ≤
        C *
          (L ^ (2 - 2 * σ) + P ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ) + P ^ (4 / 3 : ℝ) * L ^ (2 - 4 * σ) +
            P * L ^ (9 / 2 - 7 * σ) +
            P ^ (18 / 19 : ℝ) * L ^ ((72 - 112 * σ) / 19))) :
    V ≤
      (3 * C) *
        (L ^ (2 - 2 * σ) + P ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ) +
          P ^ (4 / 3 : ℝ) * L ^ (2 - 4 * σ)) := by
  refine h.trans ?_
  rw [mul_comm 3 C, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  linarith only [cgl_extra_powers_le hP hL hσ, Real.rpow_nonneg (zero_le_one.trans hL) (2 - 2 * σ)]

/-- Extract a linear bound from a finite cubic inequality whose individual
terms have at least one power of their scale independent of the count. -/
theorem cubic_count_le_sum {ι : Type*} (U : Finset ι) (A β : ι → ℝ) {V C : ℝ} (hV : 0 ≤ V)
    (hC : 0 ≤ C) (hA : ∀ i ∈ U, 0 ≤ A i) (hβ : ∀ i ∈ U, β i ≤ 2)
    (h : V ^ 3 ≤ C * ∑ i ∈ U, V ^ β i * (A i) ^ (3 - β i)) :
    V ≤ (1 + C * U.card) * ∑ i ∈ U, A i := by
  classical
  let K : ℝ := 1 + C * U.card
  have hK : 1 ≤ K := le_add_of_nonneg_right (mul_nonneg hC (Nat.cast_nonneg _))
  have hK₀ := zero_lt_one.trans_le hK
  by_contra! hv
  have hv₀ : 0 < V := lt_of_le_of_lt (mul_nonneg hK₀.le (Finset.sum_nonneg hA)) hv
  have hpoint (i : ι) (hi : i ∈ U) : V ^ β i * (A i) ^ (3 - β i) ≤ V ^ 3 / K := by
    have hδ : 1 ≤ 3 - β i := by linarith only [hβ i hi]
    have ha :=
      (Finset.single_le_sum hA hi).trans ((le_div_iff₀ hK₀).2 ((mul_comm _ K).trans_le hv.le))
    have he : K ≤ K ^ (3 - β i) :=
      (Real.rpow_one K).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hK hδ)
    calc
      _ ≤ V ^ β i * (V / K) ^ (3 - β i) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hA i hi) ha (zero_le_one.trans hδ))
          (Real.rpow_nonneg hV _)
      _ = V ^ 3 / K ^ (3 - β i) := by
        rw [Real.div_rpow hV hK₀.le, ← mul_div_assoc, ← Real.rpow_add hv₀, add_sub_cancel,
          Real.rpow_ofNat]
      _ ≤ _ := div_le_div_of_nonneg_left (pow_nonneg hV _) hK₀ he
  have hsum := h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpoint) hC)
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hsum
  have hlt : C * U.card < K := by
    dsimp only [K]; linarith only
  have he := (mul_lt_mul_of_pos_right hlt (div_pos (pow_pos hv₀ 3) hK₀))
  rw [← mul_div_assoc K, mul_div_cancel_left₀ _ hK₀.ne'] at he
  exact (not_lt_of_ge hsum) he

/-- The normalized five-term cubic inequality yields the three local
large-value powers with an explicit common multiplier. -/
theorem cgl_three_terms_of_normalized_cube {P L σ C V : ℝ} (hP : 1 ≤ P) (hL : 1 ≤ L)
    (hσ : 7 / 10 ≤ σ) (hC : 0 ≤ C) (hV : 0 ≤ V) :
    let A : Fin 5 → ℝ :=
      ![L ^ (2 - 2 * σ), P ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ), P ^ (4 / 3 : ℝ) * L ^ (2 - 4 * σ),
        P * L ^ (9 / 2 - 7 * σ), P ^ (18 / 19 : ℝ) * L ^ ((72 - 112 * σ) / 19)]
    let β : Fin 5 → ℝ := ![0, 1, 3 / 2, 2, 29 / 16]
    V ^ 3 ≤ C * ∑ i, V ^ β i * (A i) ^ (3 - β i) →
      V ≤
        (3 * (1 + 5 * C)) *
          (L ^ (2 - 2 * σ) + P ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ) +
            P ^ (4 / 3 : ℝ) * L ^ (2 - 4 * σ)) := by
  intro A β h
  have hp := zero_le_one.trans hP
  have hl := zero_le_one.trans hL
  have hA (i : Fin 5) : 0 ≤ A i := by
    fin_cases i
    · exact Real.rpow_nonneg hl _
    · exact mul_nonneg (Real.rpow_nonneg hp _) (Real.rpow_nonneg hl _)
    · exact mul_nonneg (Real.rpow_nonneg hp _) (Real.rpow_nonneg hl _)
    · exact mul_nonneg hp (Real.rpow_nonneg hl _)
    · exact mul_nonneg (Real.rpow_nonneg hp _) (Real.rpow_nonneg hl _)
  have hβ (i : Fin 5) : β i ≤ 2 := by
    fin_cases i
    · exact (by norm_num only : (0 : ℝ) ≤ 2)
    · exact (by norm_num only : (1 : ℝ) ≤ 2)
    · exact (by norm_num only : (3 / 2 : ℝ) ≤ 2)
    · exact le_rfl
    · exact (by norm_num only : (29 / 16 : ℝ) ≤ 2)
  have hc := cubic_count_le_sum Finset.univ A β hV hC (fun i _ ↦ hA i) (fun i _ ↦ hβ i) h
  have hc' :
    V ≤
      (1 + 5 * C) *
        (L ^ (2 - 2 * σ) + P ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ) + P ^ (4 / 3 : ℝ) * L ^ (2 - 4 * σ) +
          P * L ^ (9 / 2 - 7 * σ) +
          P ^ (18 / 19 : ℝ) * L ^ ((72 - 112 * σ) / 19)) := by
    convert hc using 1
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_succ,
      Fin.sum_univ_zero, A, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
    ring
  exact
    cgl_three_terms_of_five hP hL hσ (add_nonneg zero_le_one (mul_nonneg (by norm_num only) hC)) hc'

/-- Convert the cubic trace budget in CGL §11.2 directly to its local
three-term large-value bound. The five powers are normalized by
`L^(6σ-3)` and then absorbed by the three principal terms. -/
theorem cgl_three_terms_of_cube {P L σ C V : ℝ} (hP : 1 ≤ P) (hL : 1 ≤ L) (hσ : 7 / 10 ≤ σ)
    (hC : 0 ≤ C) (hV : 0 ≤ V)
    (h :
      V ^ 3 * L ^ (6 * σ - 3) ≤
        C *
          (L ^ 3 + P * V * L ^ (3 - 2 * σ) + P ^ 2 * V ^ (3 / 2 : ℝ) + P * V ^ 2 * L ^ (3 / 2 - σ) +
            P ^ (9 / 8 : ℝ) * V ^ (29 / 16 : ℝ) * L ^ (3 / 2 - σ))) :
    V ≤
      (3 * (1 + 5 * C)) *
        (L ^ (2 - 2 * σ) + P ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ) +
          P ^ (4 / 3 : ℝ) * L ^ (2 - 4 * σ)) := by
  let A : Fin 5 → ℝ :=
    ![L ^ (2 - 2 * σ), P ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ), P ^ (4 / 3 : ℝ) * L ^ (2 - 4 * σ),
      P * L ^ (9 / 2 - 7 * σ), P ^ (18 / 19 : ℝ) * L ^ ((72 - 112 * σ) / 19)]
  let β : Fin 5 → ℝ := ![0, 1, 3 / 2, 2, 29 / 16]
  have hp := zero_lt_one.trans_le hP
  have hl := zero_lt_one.trans_le hL
  have hf (a b e : ℝ) :
    (P ^ a * L ^ b) ^ e * L ^ (6 * σ - 3) = P ^ (a * e) * L ^ (b * e + (6 * σ - 3)) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hp.le a) (Real.rpow_nonneg hl.le b), ← Real.rpow_mul hp.le,
      ← Real.rpow_mul hl.le, mul_assoc, ← Real.rpow_add hl]
  have h0 : (A 0) ^ (3 - β 0) * L ^ (6 * σ - 3) = L ^ 3 := by
    change (L ^ (2 - 2 * σ)) ^ (3 - 0 : ℝ) * L ^ (6 * σ - 3) = _
    rw [← Real.rpow_mul hl.le, ← Real.rpow_add hl,
      show (2 - 2 * σ) * (3 - 0) + (6 * σ - 3) = 3 by ring, Real.rpow_ofNat]
  have h1 : (A 1) ^ (3 - β 1) * L ^ (6 * σ - 3) = P * L ^ (3 - 2 * σ) := by
    change (P ^ (1 / 2 : ℝ) * L ^ (3 - 4 * σ)) ^ (3 - 1 : ℝ) * _ = _
    rw [hf, show (1 / 2 : ℝ) * (3 - 1) = 1 by norm_num only, Real.rpow_one,
      show (3 - 4 * σ) * (3 - 1) + (6 * σ - 3) = 3 - 2 * σ by ring]
  have h2 : (A 2) ^ (3 - β 2) * L ^ (6 * σ - 3) = P ^ 2 := by
    change (P ^ (4 / 3 : ℝ) * L ^ (2 - 4 * σ)) ^ (3 - 3 / 2 : ℝ) * _ = _
    rw [hf, show (4 / 3 : ℝ) * (3 - 3 / 2) = 2 by norm_num only, Real.rpow_two,
      show (2 - 4 * σ) * (3 - 3 / 2) + (6 * σ - 3) = 0 by ring, Real.rpow_zero, mul_one]
  have h3 : (A 3) ^ (3 - β 3) * L ^ (6 * σ - 3) = P * L ^ (3 / 2 - σ) := by
    change (P * L ^ (9 / 2 - 7 * σ)) ^ (3 - 2 : ℝ) * _ = _
    rw [show (3 - 2 : ℝ) = 1 by norm_num only, Real.rpow_one, mul_assoc, ← Real.rpow_add hl,
      show 9 / 2 - 7 * σ + (6 * σ - 3) = 3 / 2 - σ by ring]
  have h4 : (A 4) ^ (3 - β 4) * L ^ (6 * σ - 3) = P ^ (9 / 8 : ℝ) * L ^ (3 / 2 - σ) := by
    change (P ^ (18 / 19 : ℝ) * L ^ ((72 - 112 * σ) / 19)) ^ (3 - 29 / 16 : ℝ) * _ = _
    rw [hf, show (18 / 19 : ℝ) * (3 - 29 / 16) = 9 / 8 by norm_num only,
      show (72 - 112 * σ) / 19 * (3 - 29 / 16) + (6 * σ - 3) = 3 / 2 - σ by ring]
  apply cgl_three_terms_of_normalized_cube hP hL hσ hC hV
  change V ^ 3 ≤ C * ∑ i, V ^ β i * A i ^ (3 - β i)
  apply (le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hl (6 * σ - 3)))
  rw [mul_assoc, Finset.sum_mul]
  have he :
    (∑ i : Fin 5, V ^ β i * A i ^ (3 - β i) * L ^ (6 * σ - 3)) =
      L ^ 3 + P * V * L ^ (3 - 2 * σ) + P ^ 2 * V ^ (3 / 2 : ℝ) + P * V ^ 2 * L ^ (3 / 2 - σ) +
        P ^ (9 / 8 : ℝ) * V ^ (29 / 16 : ℝ) * L ^ (3 / 2 - σ) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, mul_assoc]
    change
      V ^ β 0 * (A 0 ^ (3 - β 0) * L ^ (6 * σ - 3)) +
          (V ^ β 1 * (A 1 ^ (3 - β 1) * L ^ (6 * σ - 3)) +
            (V ^ β 2 * (A 2 ^ (3 - β 2) * L ^ (6 * σ - 3)) +
              (V ^ β 3 * (A 3 ^ (3 - β 3) * L ^ (6 * σ - 3)) +
                V ^ β 4 * (A 4 ^ (3 - β 4) * L ^ (6 * σ - 3))))) =
        _
    rw [h0, h1, h2, h3, h4]
    change
      V ^ (0 : ℝ) * _ +
          (V ^ (1 : ℝ) * _ + (V ^ (3 / 2 : ℝ) * _ + (V ^ (2 : ℝ) * _ + V ^ (29 / 16 : ℝ) * _))) =
        _
    rw [Real.rpow_zero, Real.rpow_one, Real.rpow_two]
    ring
  rwa [he]

/-- Subtract the cube of the mean eigenvalue from the cubic trace.
The remaining budget controls the cube of every upward deviation. -/
theorem cube_deviation_le {ι : Type*} [Fintype ι] (eig : ι → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (heig : ∀ i, 0 ≤ eig i) (hmean : ∑ i, eig i = (Fintype.card ι : ℝ) * a) (i : ι) :
    (eig i - a) ^ 3 ≤ (∑ j, eig j ^ 3) - (Fintype.card ι : ℝ) * a ^ 3 := by
  let R (j : ι) := (eig j - a) ^ 2 * (eig j + 2 * a)
  have hR (j : ι) : 0 ≤ R j :=
    mul_nonneg (sq_nonneg _) (add_nonneg (heig j) (mul_nonneg zero_le_two ha))
  have hsingle : (eig i - a) ^ 3 ≤ R i := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by linarith only [ha]) (sq_nonneg _)
  have hfactor (j : ι) : R j = eig j ^ 3 - a ^ 3 - 3 * a ^ 2 * (eig j - a) := by
    dsimp only [R]
    ring
  calc
    _ ≤ ∑ j, R j := hsingle.trans (Finset.single_le_sum (fun j _ ↦ hR j) (Finset.mem_univ i))
    _ = _ := by
      simp only [hfactor, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, hmean, sub_self, mul_zero, sub_zero]

/-- The corrected cubic trace bounds every eigenvalue of a Hermitian
matrix with nonnegative spectrum by the mean plus the cube-error scale. -/
theorem eigenvalue_le_of_corrected_cube {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ}
    (hG : G.IsHermitian) (hn : ∀ i, 0 ≤ hG.eigenvalues i) {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hmean : G.trace.re = (Fintype.card ι : ℝ) * a)
    (htrace : (Matrix.trace (G ^ 3)).re - (Fintype.card ι : ℝ) * a ^ 3 ≤ B ^ 3) (i : ι) :
    hG.eigenvalues i ≤ a + B := by
  have hsum := hermitian_trace_pow_re hG 1
  rw [pow_one] at hsum
  simp only [pow_one] at hsum
  by_contra! hb
  have hc := cube_deviation_le hG.eigenvalues ha hn (hsum.symm.trans hmean) i
  rw [← hermitian_trace_pow_re hG] at hc
  have he : B < hG.eigenvalues i - a := by linarith only [hb]
  exact (not_lt_of_ge (hc.trans htrace)) (pow_lt_pow_left₀ he hB (by decide))

/-- If the diagonal is constant, the corrected cubic trace is precisely
the cycle sum with triples of identical samples removed. -/
theorem corrected_cube_eq_off_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ)
    (a : ℝ) (hdiag : ∀ i, G i i = a) :
    (Matrix.trace (G ^ 3)).re - (Fintype.card ι : ℝ) * a ^ 3 =
      (∑ i, ∑ j, ∑ k, if i ≠ j ∨ j ≠ k then G i j * (G j k * G k i) else 0).re := by
  let T (i j k : ι) := G i j * (G j k * G k i)
  have he (i j k : ι) :
    T i j k =
      (if i ≠ j ∨ j ≠ k then T i j k else 0) +
        (if i = j then if j = k then ((a : ℂ) ^ 3) else 0 else 0) := by
    by_cases hij : i = j
    · subst j
      by_cases hik : i = k
      · subst k
        rw [ite_eq_right (show ¬(i ≠ i ∨ i ≠ i) from fun h ↦ h.elim (· rfl) (· rfl)),
          ite_eq_left rfl, zero_add]
        simp only [T, ite_true]
        rw [hdiag]
        ring
      · rw [ite_eq_left (Or.inr hik : i ≠ i ∨ i ≠ k), ite_eq_left rfl, ite_eq_right hik, add_zero]
    · simp only [ite_eq_left (Or.inl hij : i ≠ j ∨ j ≠ k), ite_eq_right hij, add_zero]
  have hs :
    (∑ i : ι, ∑ j : ι, ∑ k : ι, if i = j then if j = k then ((a : ℂ) ^ 3) else 0 else 0) =
      (Fintype.card ι : ℂ) * (a : ℂ) ^ 3 := by
    simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ, mul_zero]
  have ht :
    (∑ i, ∑ j, ∑ k, T i j k) =
      ∑ i,
        ∑ j,
          ∑ k,
            ((if i ≠ j ∨ j ≠ k then T i j k else 0) +
              (if i = j then if j = k then ((a : ℂ) ^ 3) else 0 else 0)) :=
    Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ he i j k
  rw [trace_cube_eq_cycle_sum]
  change (∑ i, ∑ j, ∑ k, T i j k).re - _ = _
  rw [ht]
  simp only [Finset.sum_add_distrib]
  rw [hs, Complex.add_re, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.ofReal_re, add_sub_cancel_right]

/-- For a row Gram matrix with constant diagonal, an upper bound on the cycles involving
at least two different rows controls each eigenvalue above the common diagonal value. -/
theorem gram_eigenvalue_le_of_cycles {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : Matrix ι κ ℂ) {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hdiag : ∀ i, (M * Matrix.conjTranspose M) i i = (a : ℂ))
    (hcycles :
      let G := M * Matrix.conjTranspose M
      (∑ i, ∑ j, ∑ k, if i ≠ j ∨ j ≠ k then G i j * (G j k * G k i) else 0).re ≤ B ^ 3)
    (i : ι) : (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues i ≤ a + B := by
  refine
    eigenvalue_le_of_corrected_cube _ (Matrix.eigenvalues_self_mul_conjTranspose_nonneg M) ha hB ?_
      ?_ i
  · simp only [Matrix.trace, Matrix.diag_apply, hdiag, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rwa [corrected_cube_eq_off_diagonal _ a hdiag]

/-- For finite Dirichlet samples with equal diagonal correlations, the nonconstant
sample cycles bound every row Gram eigenvalue above that common diagonal value. -/
theorem dirichlet_eigenvalue_le_of_cycles {q : ℕ} (S : Finset ℕ)
    (W : Finset (DirichletCharacter ℂ q × ℝ)) [DecidableEq ↥W] (w : ℕ → ℂ) {a B : ℝ} (ha : 0 ≤ a)
    (hB : 0 ≤ B) (hdiag : ∀ i : W, dirichletCorrelation S w i.val i.val = (a : ℂ))
    (hcycles :
      (∑ i : W,
            ∑ j : W,
              ∑ k : W,
                if i ≠ j ∨ j ≠ k then
                  dirichletCorrelation S w i.val j.val *
                    (dirichletCorrelation S w j.val k.val * dirichletCorrelation S w k.val i.val)
                else 0).re ≤
        B ^ 3)
    (i : W) :
    (Matrix.isHermitian_mul_conjTranspose_self (dirichletSampleMatrix S W w)).eigenvalues i ≤
      a + B := by
  refine gram_eigenvalue_le_of_cycles (dirichletSampleMatrix S W w) ha hB ?_ ?_ i
  · intro j
    exact (dirichlet_gram_entry S W w j j).trans (hdiag j)
  · simpa only [dirichlet_gram_entry] using hcycles

/-- The diagonal correlation is the squared weight mass on unit residues.
Character orthogonality is unnecessary because each character has norm one on units. -/
theorem dirichlet_diagonal_correlation {q : ℕ} (S : Finset ℕ) (w : ℕ → ℂ)
    (v : DirichletCharacter ℂ q × ℝ) :
    dirichletCorrelation S w v v =
      Complex.ofReal (∑ n ∈ S, if n.Coprime q then ‖w n‖ ^ 2 else 0) := by
  classical
  simp only [dirichletCorrelation, hybridDirichletPoly, sub_self, zero_mul, neg_zero,
    Complex.ofReal_zero, Complex.exp_zero, mul_one, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases h : IsUnit (n : ZMod q)
  · have hn : ‖v.1 (n : ZMod q)‖ = 1 := by
      rw [← h.unit_spec]
      exact DirichletCharacter.unit_norm_eq_one v.1 h.unit
    simp only [ite_eq_left ((ZMod.isUnit_iff_coprime n q).mp h), Complex.star_def,
      Complex.mul_conj', hn, one_pow, Complex.ofReal_one, mul_one]
  · simp only [ite_eq_right (fun hc ↦ h ((ZMod.isUnit_iff_coprime n q).mpr hc)),
      MulChar.map_nonunit _ h, zero_mul, mul_zero, Complex.ofReal_zero]

/-- Bound a Dirichlet sample eigenvalue by the weight mass on unit residues
plus the cube-error scale from the nonconstant sample cycles. -/
theorem dirichlet_eigenvalue_le_unit_mass {q : ℕ} (S : Finset ℕ)
    (W : Finset (DirichletCharacter ℂ q × ℝ)) [DecidableEq ↥W] (w : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hcycles :
      (∑ i : W,
            ∑ j : W,
              ∑ k : W,
                if i ≠ j ∨ j ≠ k then
                  dirichletCorrelation S w i.val j.val *
                    (dirichletCorrelation S w j.val k.val * dirichletCorrelation S w k.val i.val)
                else 0).re ≤
        B ^ 3)
    (i : W) :
    (Matrix.isHermitian_mul_conjTranspose_self (dirichletSampleMatrix S W w)).eigenvalues i ≤
      (∑ n ∈ S, if n.Coprime q then ‖w n‖ ^ 2 else 0) + B := by
  have ha : 0 ≤ ∑ n ∈ S, if n.Coprime q then ‖w n‖ ^ 2 else (0 : ℝ) :=
    Finset.sum_nonneg fun n _ ↦ by
      split
      · exact sq_nonneg _
      · exact le_rfl
  exact
    dirichlet_eigenvalue_le_of_cycles S W w ha hB (fun j ↦ dirichlet_diagonal_correlation S w j.val)
      hcycles i

/-- The off-diagonal cycle of three kernels omits triples with all indices equal. -/
noncomputable def offDiagonalCycle {ι : Type*} [Fintype ι] [DecidableEq ι] (A B C : ι → ι → ℂ) :
    ℂ :=
  ∑ i, ∑ j, ∑ k, if i ≠ j ∨ j ≠ k then A i j * (B j k * C k i) else 0

/-- The off-diagonal cycle is unchanged by rotating its three kernels.
This allows the mixed frequency terms to be collected with multiplicity three. -/
theorem offDiagonalCycle_rotate {ι : Type*} [Fintype ι] [DecidableEq ι] (A B C : ι → ι → ℂ) :
    offDiagonalCycle A B C = offDiagonalCycle B C A := by
  unfold offDiagonalCycle
  rw [sum_cycle_rotate (fun i j k ↦ if i ≠ j ∨ j ≠ k then A i j * (B j k * C k i) else 0)]
  refine
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hp : (k ≠ i ∨ i ≠ j) ↔ (i ≠ j ∨ j ≠ k) := by
    simp only [← not_and_or, ne_eq]
    constructor
    · intro h e
      exact h ⟨(e.1.trans e.2).symm, e.1⟩
    · intro h e
      exact h ⟨e.2, (e.1.trans e.2).symm⟩
  by_cases h : i ≠ j ∨ j ≠ k
  · simp only [ite_eq_left h, ite_eq_left (hp.mpr h)]
    ring
  · simp only [ite_eq_right h, ite_eq_right (fun hn ↦ h (hp.mp hn))]

/-- The complete off-diagonal cycle splits according to how many edges use
the second kernel. The mixed contributions each occur three times. -/
theorem offDiagonalCycle_add_cube {ι : Type*} [Fintype ι] [DecidableEq ι] (K J : ι → ι → ℂ) :
    offDiagonalCycle (K + J) (K + J) (K + J) =
      offDiagonalCycle K K K + 3 * offDiagonalCycle K K J + 3 * offDiagonalCycle K J J +
        offDiagonalCycle J J J := by
  have hpoint (i j k : ι) :
    (if i ≠ j ∨ j ≠ k then (K + J) i j * ((K + J) j k * (K + J) k i) else 0) =
      (if i ≠ j ∨ j ≠ k then K i j * (K j k * K k i) else 0) +
        (if i ≠ j ∨ j ≠ k then K i j * (K j k * J k i) else 0) +
        (if i ≠ j ∨ j ≠ k then K i j * (J j k * K k i) else 0) +
        (if i ≠ j ∨ j ≠ k then J i j * (K j k * K k i) else 0) +
        (if i ≠ j ∨ j ≠ k then K i j * (J j k * J k i) else 0) +
        (if i ≠ j ∨ j ≠ k then J i j * (K j k * J k i) else 0) +
        (if i ≠ j ∨ j ≠ k then J i j * (J j k * K k i) else 0) +
        (if i ≠ j ∨ j ≠ k then J i j * (J j k * J k i) else 0) := by
    by_cases h : i ≠ j ∨ j ≠ k
    · simp only [ite_eq_left h, Pi.add_apply]
      ring
    · simp only [ite_eq_right h, add_zero]
  conv_lhs =>
    unfold offDiagonalCycle
    simp only [hpoint, Finset.sum_add_distrib]
  change
    offDiagonalCycle K K K + offDiagonalCycle K K J + offDiagonalCycle K J K +
        offDiagonalCycle J K K +
        offDiagonalCycle K J J +
        offDiagonalCycle J K J +
        offDiagonalCycle J J K +
        offDiagonalCycle J J J =
      _
  simp only [offDiagonalCycle_rotate K J K, offDiagonalCycle_rotate J K K,
    offDiagonalCycle_rotate J J K, offDiagonalCycle_rotate J K J]
  ring

/-- Combine four frequency bounds into the cube-error hypothesis used for the
Dirichlet sample Gram matrix. The weight mass is supplied by its diagonal formula. -/
theorem dirichlet_eigenvalue_le_of_split {q : ℕ} (S : Finset ℕ)
    (W : Finset (DirichletCharacter ℂ q × ℝ)) [DecidableEq ↥W] (w : ℕ → ℂ) (K J : W → W → ℂ)
    (hs : ∀ i j, dirichletCorrelation S w i.val j.val = K i j + J i j) {B E₀ E₁ E₂ E₃ : ℝ}
    (hB : 0 ≤ B) (hbudget : E₀ + 3 * E₁ + 3 * E₂ + E₃ ≤ B ^ 3)
    (h₀ : (offDiagonalCycle K K K).re ≤ E₀) (h₁ : (offDiagonalCycle K K J).re ≤ E₁)
    (h₂ : (offDiagonalCycle K J J).re ≤ E₂) (h₃ : (offDiagonalCycle J J J).re ≤ E₃) (i : W) :
    (Matrix.isHermitian_mul_conjTranspose_self (dirichletSampleMatrix S W w)).eigenvalues i ≤
      (∑ n ∈ S, if n.Coprime q then ‖w n‖ ^ 2 else 0) + B := by
  apply dirichlet_eigenvalue_le_unit_mass S W w hB _ i
  simp only [hs]
  change (offDiagonalCycle (K + J) (K + J) (K + J)).re ≤ B ^ 3
  rw [offDiagonalCycle_add_cube]
  simp only [Complex.add_re, Complex.mul_re, show (3 : ℂ).re = 3 from rfl,
    show (3 : ℂ).im = 0 from rfl, zero_mul, sub_zero]
  linarith only [hbudget, h₀, h₁, h₂, h₃]

/-- For a finite kernel, the absolute off-diagonal cubic cycle is bounded by
the three-halves power of its squared Frobenius norm. -/
theorem offDiagonalCycle_cube_energy {ι : Type*} [Fintype ι] [DecidableEq ι] (J : ι → ι → ℂ) :
    ‖offDiagonalCycle J J J‖ ≤ (∑ i, ∑ j, ‖J i j‖ ^ 2) * Real.sqrt (∑ i, ∑ j, ‖J i j‖ ^ 2) := by
  let R (i : ι) := ∑ j, ‖J i j‖ ^ 2
  let C (i : ι) := ∑ j, ‖J j i‖ ^ 2
  have hR (i : ι) : 0 ≤ R i := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hC (i : ι) : 0 ≤ C i := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have he : (∑ i, C i) = ∑ i, R i := Finset.sum_comm
  have hin (i j : ι) :
    (∑ k, ‖if i ≠ j ∨ j ≠ k then J i j * (J j k * J k i) else 0‖) ≤
      ‖J i j‖ * (Real.sqrt (R j) * Real.sqrt (C i)) := by
    calc
      _ ≤ ∑ k, ‖J i j‖ * (‖J j k‖ * ‖J k i‖) :=
        Finset.sum_le_sum fun k _ ↦ by
          by_cases h : i ≠ j ∨ j ≠ k
          · rw [ite_eq_left h, norm_mul, norm_mul]
          · rw [ite_eq_right h, norm_zero]
            exact mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact
          mul_le_mul_of_nonneg_left
            (Real.sum_mul_le_sqrt_mul_sqrt _ (fun k ↦ ‖J j k‖) (fun k ↦ ‖J k i‖)) (norm_nonneg _)
  have hout (i : ι) :
    (∑ j, ‖J i j‖ * (Real.sqrt (R j) * Real.sqrt (C i))) ≤
      Real.sqrt (R i) * Real.sqrt (C i) * Real.sqrt (∑ j, R j) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j ↦ ‖J i j‖) (fun j ↦ Real.sqrt (R j))
    simp only [Real.sq_sqrt (hR _)] at h
    calc
      _ = (∑ j, ‖J i j‖ * Real.sqrt (R j)) * Real.sqrt (C i) := by
        simp only [Finset.sum_mul, mul_assoc]
      _ ≤ _ := (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans_eq (mul_right_comm _ _ _)
  unfold offDiagonalCycle
  calc
    _ ≤ ∑ i, ∑ j, ∑ k, ‖if i ≠ j ∨ j ≠ k then J i j * (J j k * J k i) else 0‖ :=
      (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _))
    _ ≤ ∑ i, Real.sqrt (R i) * Real.sqrt (C i) * Real.sqrt (∑ j, R j) :=
      Finset.sum_le_sum fun i _ ↦ (Finset.sum_le_sum fun j _ ↦ hin i j).trans (hout i)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      have h :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ Real.sqrt (R i))
          (fun i ↦ Real.sqrt (C i))
      simp only [Real.sq_sqrt (hR _), Real.sq_sqrt (hC _), he, ← pow_two,
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ hR i)] at h
      exact h

/-- Use one squared-energy estimate for both the two-edge and the three-edge
nonzero-frequency terms in the Dirichlet Gram eigenvalue bound. -/
theorem dirichlet_eigenvalue_le_of_energy {q : ℕ} (S : Finset ℕ)
    (W : Finset (DirichletCharacter ℂ q × ℝ)) [DecidableEq ↥W] (w : ℕ → ℂ) (K J : W → W → ℂ)
    (hs : ∀ i j, dirichletCorrelation S w i.val j.val = K i j + J i j) {B E₀ E₁ D E : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hrow : ∀ i, (∑ j, ‖K i j‖) ≤ D) (hcol : ∀ j, (∑ i, ‖K i j‖) ≤ D)
    (hE : (∑ i, ∑ j, ‖J i j‖ ^ 2) ≤ E)
    (hbudget : E₀ + 3 * E₁ + 3 * (D * E) + E * Real.sqrt E ≤ B ^ 3)
    (h₀ : (offDiagonalCycle K K K).re ≤ E₀) (h₁ : (offDiagonalCycle K K J).re ≤ E₁) (i : W) :
    (Matrix.isHermitian_mul_conjTranspose_self (dirichletSampleMatrix S W w)).eigenvalues i ≤
      (∑ n ∈ S, if n.Coprime q then ‖w n‖ ^ 2 else 0) + B := by
  refine dirichlet_eigenvalue_le_of_split S W w K J hs hB hbudget h₀ h₁ ?_ ?_ i
  · have h := two_nonzero_masked_cycle_le K J (fun i j k ↦ decide (i ≠ j ∨ j ≠ k)) hrow hcol
    have hk : ‖offDiagonalCycle K J J‖ ≤ D * ∑ i, ∑ j, ‖J i j‖ ^ 2 := by
      simpa only [offDiagonalCycle, decide_eq_true_eq] using h
    exact (Complex.re_le_norm _).trans (hk.trans (mul_le_mul_of_nonneg_left hE hD))
  · exact
      (Complex.re_le_norm _).trans
        ((offDiagonalCycle_cube_energy J).trans
          (mul_le_mul hE (Real.sqrt_le_sqrt hE) (Real.sqrt_nonneg _)
            ((Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hE)))

/-- Pointwise error bounded by δ increases the square root of the squared
kernel energy by at most the number of samples times δ. -/
theorem kernel_energy_le_of_approximation {ι : Type*} [Fintype ι] (J A : ι → ι → ℂ) {δ E : ℝ}
    (hδ : 0 ≤ δ) (hE : (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤ E) (herr : ∀ i j, ‖J i j - A i j‖ ≤ δ) :
    (∑ i, ∑ j, ‖J i j‖ ^ 2) ≤ (Real.sqrt E + (Fintype.card ι : ℝ) * δ) ^ 2 := by
  let N : ℝ := Fintype.card ι
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hmass : (∑ i, ∑ j, ‖A i j‖) ≤ N * Real.sqrt E := by
    have h :=
      Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (ι × ι)) (fun x ↦ ‖A x.1 x.2‖) (fun _ ↦ 1)
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_prod, ← pow_two, Nat.cast_pow] at h
    rw [Real.sqrt_sq (Nat.cast_nonneg (Fintype.card ι))] at h
    rw [← Finset.univ_product_univ] at h
    simp only [Finset.sum_product] at h
    rw [mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) hN)
  have hp (i j : ι) : ‖J i j‖ ^ 2 ≤ ‖A i j‖ ^ 2 + 2 * δ * ‖A i j‖ + δ ^ 2 := by
    have h := (norm_add_le (J i j - A i j) (A i j)).trans (add_le_add_left (herr i j) ‖A i j‖)
    rw [sub_add_cancel] at h
    calc
      _ ≤ (δ + ‖A i j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = _ := by ring
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hp i j).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ]
  have hm := mul_le_mul_of_nonneg_left hmass (mul_nonneg zero_le_two hδ)
  have he : 0 ≤ E := (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hE
  have hs := Real.sq_sqrt he
  change _ + 2 * δ * _ + N * (N * δ ^ 2) ≤ (Real.sqrt E + N * δ) ^ 2
  nlinarith only [hE, hm, hs]

/-- Apply the energy bound using a finite approximation to the nonzero-frequency kernel.
The pointwise error is measured on the original Dirichlet correlation. -/
theorem dirichlet_eigenvalue_le_of_truncation {q : ℕ} (S : Finset ℕ)
    (W : Finset (DirichletCharacter ℂ q × ℝ)) [DecidableEq ↥W] (w : ℕ → ℂ) (K A : W → W → ℂ)
    {B E₀ E₁ D E δ : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hrow : ∀ i, (∑ j, ‖K i j‖) ≤ D)
    (hcol : ∀ j, (∑ i, ‖K i j‖) ≤ D) (hE : (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤ E)
    (herr : ∀ i j, ‖dirichletCorrelation S w i.val j.val - (K i j + A i j)‖ ≤ δ)
    (hbudget :
      let T := (Real.sqrt E + (Fintype.card ↥W : ℝ) * δ) ^ 2
      E₀ + 3 * E₁ + 3 * (D * T) + T * Real.sqrt T ≤ B ^ 3)
    (h₀ : (offDiagonalCycle K K K).re ≤ E₀)
    (h₁ : (offDiagonalCycle K K (fun i j ↦ dirichletCorrelation S w i.val j.val - K i j)).re ≤ E₁)
    (i : W) :
    (Matrix.isHermitian_mul_conjTranspose_self (dirichletSampleMatrix S W w)).eigenvalues i ≤
      (∑ n ∈ S, if n.Coprime q then ‖w n‖ ^ 2 else 0) + B := by
  let J (i j : W) := dirichletCorrelation S w i.val j.val - K i j
  have hs (i j : W) : dirichletCorrelation S w i.val j.val = K i j + J i j :=
    (add_sub_cancel _ _).symm
  have he :=
    kernel_energy_le_of_approximation J A hδ hE fun i j ↦ by simpa only [J, sub_sub] using herr i j
  exact dirichlet_eigenvalue_le_of_energy S W w K J hs hB hD hrow hcol he hbudget h₀ h₁ i

/-- For a squarefree modulus, a finite Poisson block is bounded by the weighted Fourier
mass with weights given by the gcd with the complementary conductor. -/
theorem squarefree_poisson_block_norm_le {q : ℕ} [NeZero q] (hq : Squarefree q)
    (χ ψ : DirichletCharacter ℂ q) (f : SchwartzMap ℝ ℂ) (U : Finset ℤ) :
    let d := (χ * ψ⁻¹).conductor
    ‖∑ k ∈ U,
          ((q : ℝ)⁻¹ : ℝ) •
            ((FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / q) *
              gaussSum (χ * ψ⁻¹) (ZMod.stdAddChar.mulShift (k : ZMod q)))‖ ≤
      ((q : ℝ)⁻¹ * Real.sqrt d) *
        ∑ k ∈ U,
          ‖(FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / q)‖ *
            ((q / d).gcd (k : ZMod q).val : ℝ) := by
  intro d
  have hq' : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg q)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let g := gaussSum (χ * ψ⁻¹) (ZMod.stdAddChar.mulShift (k : ZMod q))
  let r : ℝ := (q / d).gcd (k : ZMod q).val
  have hg₀ : Complex.normSq g ≤ (d : ℝ) * r ^ 2 :=
    squarefree_gauss_normSq_le hq (χ * ψ⁻¹) (k : ZMod q)
  have hg : ‖g‖ ≤ Real.sqrt d * r := by
    have h := Real.sqrt_le_sqrt hg₀
    rwa [← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg d),
      Real.sqrt_sq (Nat.cast_nonneg ((q / d).gcd (k : ZMod q).val))] at h
  rw [norm_smul, Real.norm_of_nonneg hq', norm_mul]
  calc
    _ ≤ (q : ℝ)⁻¹ * (‖(FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / q)‖ * (Real.sqrt d * r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (norm_nonneg _)) hq'
    _ = _ := by ring

/-- Sum the squared bounds for the finite Poisson blocks over pairs of samples.
The conductor factors stay inside the sum to permit averaging by conductor. -/
theorem squarefree_poisson_block_energy {q : ℕ} [NeZero q] (hq : Squarefree q) {ι : Type*}
    [Fintype ι] (χ : ι → DirichletCharacter ℂ q) (f : ι → ι → SchwartzMap ℝ ℂ) (U : Finset ℤ) :
    let d (i j : ι) := (χ i * (χ j)⁻¹).conductor
    let A (i j : ι) :=
      ∑ k ∈ U,
        ((q : ℝ)⁻¹ : ℝ) •
          ((FourierTransform.fourier (f i j) : ℝ → ℂ) ((k : ℝ) / q) *
            gaussSum (χ i * (χ j)⁻¹) (ZMod.stdAddChar.mulShift (k : ZMod q)))
    (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤
      (q : ℝ)⁻¹ ^ 2 *
        ∑ i,
          ∑ j,
            (d i j : ℝ) *
              (∑ k ∈ U,
                  ‖(FourierTransform.fourier (f i j) : ℝ → ℂ) ((k : ℝ) / q)‖ *
                    ((q / d i j).gcd (k : ZMod q).val : ℝ)) ^
                2 := by
  intro d A
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have h :=
    pow_le_pow_left₀ (norm_nonneg _) (squarefree_poisson_block_norm_le hq (χ i) (χ j) (f i j) U) 2
  simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h
  exact h.trans_eq (mul_assoc _ _ _)

/-- Group an arbitrary weighted sum over pairs of characters by the conductor of
their quotient. All conductor values lie among the positive divisors of the modulus. -/
theorem sum_by_quotient_conductor {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (χ : ι → DirichletCharacter ℂ q) (F : ι × ι → ℝ) :
    let d (x : ι × ι) := (χ x.1 * (χ x.2)⁻¹).conductor
    (∑ i, ∑ j, F (i, j)) =
      ∑ a ∈ q.divisors, ∑ x ∈ (Finset.univ : Finset (ι × ι)).filter (fun x ↦ d x = a), F x := by
  intro d
  have hm : ∀ x ∈ (Finset.univ : Finset (ι × ι)), d x ∈ q.divisors := fun x _ ↦
    Nat.mem_divisors.mpr ⟨(χ x.1 * (χ x.2)⁻¹).conductor_dvd_level, NeZero.ne q⟩
  calc
    _ = ∑ x : ι × ι, F x := by rw [← Finset.univ_product_univ, Finset.sum_product]
    _ = _ := (Finset.sum_fiberwise_of_maps_to hm F).symm

/-- Bounds for the weighted Fourier mass of each conductor give a finite
Poisson energy bound weighted by the number of sample pairs at that conductor. -/
theorem squarefree_poisson_energy_by_cond {q : ℕ} [NeZero q] (hq : Squarefree q) {ι : Type*}
    [Fintype ι] (χ : ι → DirichletCharacter ℂ q) (f : ι → ι → SchwartzMap ℝ ℂ) (U : Finset ℤ)
    (B : ℕ → ℝ) :
    let d (x : ι × ι) := (χ x.1 * (χ x.2)⁻¹).conductor
    let A (i j : ι) :=
      ∑ k ∈ U,
        ((q : ℝ)⁻¹ : ℝ) •
          ((FourierTransform.fourier (f i j) : ℝ → ℂ) ((k : ℝ) / q) *
            gaussSum (χ i * (χ j)⁻¹) (ZMod.stdAddChar.mulShift (k : ZMod q)))
    (∀ i j,
        (∑ k ∈ U,
            ‖(FourierTransform.fourier (f i j) : ℝ → ℂ) ((k : ℝ) / q)‖ *
              ((q / d (i, j)).gcd (k : ZMod q).val : ℝ)) ≤
          B (d (i, j))) →
      (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤
        (q : ℝ)⁻¹ ^ 2 *
          ∑ a ∈ q.divisors,
            ((Finset.univ : Finset (ι × ι)).filter (fun x ↦ d x = a)).card *
              ((a : ℝ) * B a ^ 2) := by
  intro d A hB
  refine (squarefree_poisson_block_energy hq χ f U).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h (i j : ι) :
    (∑ k ∈ U,
          ‖(FourierTransform.fourier (f i j) : ℝ → ℂ) ((k : ℝ) / q)‖ *
            ((q / d (i, j)).gcd (k : ZMod q).val : ℝ)) ^
        2 ≤
      B (d (i, j)) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun k _ ↦ mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
      (hB i j) 2
  refine
    (Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h i j) (Nat.cast_nonneg _)).trans
      ?_
  rw [sum_by_quotient_conductor χ (fun x ↦ (d x : ℝ) * B (d x) ^ 2)]
  refine le_of_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]

/-- If each sample is identified by its character and one of H labels, at most
card(ι) times H times φ(d) ordered sample pairs have quotient conductor d.
The injection records the first sample, the descended quotient, and the second label. -/
theorem quotient_conductor_pair_card_le {d q H : ℕ} [NeZero q] (hd : d ∣ q) {ι : Type*} [Fintype ι]
    (χ : ι → DirichletCharacter ℂ q) (label : ι → Fin H)
    (hinj : Function.Injective (fun i ↦ (χ i, label i))) :
    ((Finset.univ : Finset (ι × ι)).filter (fun x ↦ (χ x.1 * (χ x.2)⁻¹).conductor = d)).card ≤
      Fintype.card ι * (d.totient * H) := by
  classical
  let S := (Finset.univ : Finset (ι × ι)).filter (fun x ↦ (χ x.1 * (χ x.2)⁻¹).conductor = d)
  have h (x : S) :
    ∃ ψ : DirichletCharacter ℂ d,
      DirichletCharacter.changeLevel hd ψ = χ x.val.1 * (χ x.val.2)⁻¹ := by
    let ρ := χ x.val.1 * (χ x.val.2)⁻¹
    have he : ρ.conductor = d := (Finset.mem_filter.mp x.property).2
    have hm := (DirichletCharacter.mem_conductorSet_iff_conductor_dvd ρ hd).mpr (dvd_of_eq he)
    exact ⟨hm.choose_spec.choose, hm.choose_spec.choose_spec.symm⟩
  let g (x : S) := (x.val.1, (h x).choose, label x.val.2)
  have hg : Function.Injective g := by
    intro x y hxy
    have hfst := congrArg Prod.fst hxy
    have hψ := congrArg (fun z ↦ z.2.1) hxy
    have hl := congrArg (fun z ↦ z.2.2) hxy
    have hc :=
      ((h x).choose_spec.symm.trans (congrArg (DirichletCharacter.changeLevel hd) hψ)).trans
        (h y).choose_spec
    change x.val.1 = y.val.1 at hfst
    rw [hfst] at hc
    have hχ := inv_injective (mul_left_cancel hc)
    exact Subtype.ext (Prod.ext hfst (hinj (Prod.ext hχ hl)))
  let _ : NeZero d := ⟨fun h ↦ NeZero.ne q (Nat.eq_zero_of_zero_dvd (h ▸ hd))⟩
  have hb := Nat.card_le_card_of_injective g hg
  rwa [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := ι),
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, Nat.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_coe] at hb

/-- Bound the conductor-weighted sum in the Poisson energy estimate by the
totient of each conductor and the maximum sample multiplicity per character. -/
theorem quotient_conductor_weighted_le {q H : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (χ : ι → DirichletCharacter ℂ q) (label : ι → Fin H)
    (hinj : Function.Injective (fun i ↦ (χ i, label i))) (B : ℕ → ℝ) :
    (∑ a ∈ q.divisors,
        ((Finset.univ : Finset (ι × ι)).filter (fun x ↦ (χ x.1 * (χ x.2)⁻¹).conductor = a)).card *
          ((a : ℝ) * B a ^ 2)) ≤
      (Fintype.card ι * H : ℕ) * ∑ a ∈ q.divisors, (a.totient : ℝ) * ((a : ℝ) * B a ^ 2) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  have hc := quotient_conductor_pair_card_le (Nat.dvd_of_mem_divisors ha) χ label hinj
  calc
    _ ≤ ((Fintype.card ι * (a.totient * H) : ℕ) : ℝ) * ((a : ℝ) * B a ^ 2) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    _ = _ := by
      simp only [Nat.cast_mul]
      ring

/-- Heights in the interval from −T to T separated by u within each character
give injective character-height labels, using half-open bins of width u. -/
theorem exists_separated_height_labels {ι G : Type*} (χ : ι → G) (t : ι → ℝ) {T u : ℝ} (hu : 0 < u)
    (ht : ∀ i, |t i| ≤ T) (hsep : ∀ i j, χ i = χ j → i ≠ j → u ≤ |t i - t j|) :
    ∃ label : ι → Fin (⌊2 * T / u⌋₊ + 1), Function.Injective (fun i ↦ (χ i, label i)) := by
  let g (i : ι) := ⌊(t i + T) / u⌋₊
  have hb (i : ι) : g i < ⌊2 * T / u⌋₊ + 1 :=
    Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith only [(abs_le.mp (ht i)).2]) hu.le))
  have hw (i : ι) : (g i : ℝ) * u ≤ t i + T ∧ t i + T < ((g i : ℝ) + 1) * u := by
    have hpos : 0 ≤ (t i + T) / u := div_nonneg (by linarith only [(abs_le.mp (ht i)).1]) hu.le
    exact
      ⟨(le_div_iff₀ hu).mp (Nat.floor_le hpos),
        (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one ((t i + T) / u))⟩
  refine ⟨fun i ↦ ⟨g i, hb i⟩, ?_⟩
  intro i j hij
  by_contra hne
  have he : g i = g j := congrArg (fun x ↦ x.2.val) hij
  have hi := hw i
  have hj := hw j
  rw [he] at hi
  exact
    (not_lt_of_ge (hsep i j (congrArg Prod.fst hij) hne))
      (abs_lt.mpr ⟨by linarith only [hi.1, hj.2], by linarith only [hj.1, hi.2]⟩)

/-- For height-separated samples in the interval from −T to T, the weighted
conductor sum uses at most one sample per character in each bin of width u. -/
theorem separated_conductor_weighted_le {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (χ : ι → DirichletCharacter ℂ q) (t : ι → ℝ) {T u : ℝ} (hu : 0 < u) (ht : ∀ i, |t i| ≤ T)
    (hsep : ∀ i j, χ i = χ j → i ≠ j → u ≤ |t i - t j|) (B : ℕ → ℝ) :
    (∑ a ∈ q.divisors,
        ((Finset.univ : Finset (ι × ι)).filter (fun x ↦ (χ x.1 * (χ x.2)⁻¹).conductor = a)).card *
          ((a : ℝ) * B a ^ 2)) ≤
      (Fintype.card ι * (⌊2 * T / u⌋₊ + 1) : ℕ) *
        ∑ a ∈ q.divisors, (a.totient : ℝ) * ((a : ℝ) * B a ^ 2) := by
  obtain ⟨label, hinj⟩ := exists_separated_height_labels χ t hu ht hsep
  exact quotient_conductor_weighted_le χ label hinj B

/-- Count ordered sample pairs of a fixed quotient conductor whose height
difference is at most `H`. Height bins are centered at the first sample. -/
theorem local_conductor_pair_card_le {q d : ℕ} [NeZero q] {ι : Type*} [Fintype ι] (hd : d ∣ q)
    (χ : ι → DirichletCharacter ℂ q) (t : ι → ℝ) {H u : ℝ} (hu : 0 < u)
    (hsep : ∀ i j, χ i = χ j → i ≠ j → u ≤ |t i - t j|) :
    ((Finset.univ : Finset (ι × ι)).filter
          (fun p ↦ (χ p.1 * (χ p.2)⁻¹).conductor = d ∧ |t p.2 - t p.1| ≤ H)).card ≤
      Fintype.card ι * (d.totient * (⌊2 * H / u⌋₊ + 1)) := by
  classical
  let S :=
    (Finset.univ : Finset (ι × ι)).filter
      (fun p ↦ (χ p.1 * (χ p.2)⁻¹).conductor = d ∧ |t p.2 - t p.1| ≤ H)
  have hlabel (i : ι) :
    ∃ label : { j // |t j - t i| ≤ H } → Fin (⌊2 * H / u⌋₊ + 1),
      Function.Injective (fun j ↦ (χ j.val, label j)) := by
    apply
      exists_separated_height_labels (ι := { j // |t j - t i| ≤ H }) (T := H) (fun j ↦ χ j.val)
        (fun j ↦ t j.val - t i) hu
    · exact fun j ↦ j.property
    · intro j l hjl hne
      rw [sub_sub_sub_cancel_right]
      exact hsep j.val l.val hjl (fun he ↦ hne (Subtype.ext he))
  let label (i : ι) := (hlabel i).choose
  have h (x : S) :
    ∃ ψ : DirichletCharacter ℂ d,
      DirichletCharacter.changeLevel hd ψ = χ x.val.1 * (χ x.val.2)⁻¹ := by
    let ρ := χ x.val.1 * (χ x.val.2)⁻¹
    have he : ρ.conductor = d := (Finset.mem_filter.mp x.property).2.1
    have hm := (DirichletCharacter.mem_conductorSet_iff_conductor_dvd ρ hd).mpr (dvd_of_eq he)
    exact ⟨hm.choose_spec.choose, hm.choose_spec.choose_spec.symm⟩
  let j (x : S) : { j // |t j - t x.val.1| ≤ H } := ⟨x.val.2, (Finset.mem_filter.mp x.property).2.2⟩
  let g (x : S) := (x.val.1, (h x).choose, label x.val.1 (j x))
  have hg : Function.Injective g := by
    intro x y hxy
    rcases x with ⟨⟨i, k⟩, hk⟩
    rcases y with ⟨⟨i', l⟩, hl⟩
    have hfst := congrArg Prod.fst hxy
    change i = i' at hfst
    subst i'
    have hψ := congrArg (fun z ↦ z.2.1) hxy
    have hlabelEq := congrArg (fun z ↦ z.2.2) hxy
    let x : S := ⟨(i, k), hk⟩
    let y : S := ⟨(i, l), hl⟩
    have hc :=
      ((h x).choose_spec.symm.trans (congrArg (DirichletCharacter.changeLevel hd) hψ)).trans
        (h y).choose_spec
    have hχ := inv_injective (mul_left_cancel hc)
    have hEq : j x = j y := (hlabel i).choose_spec (Prod.ext hχ hlabelEq)
    exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val hEq))
  let _ : NeZero d := ⟨fun h ↦ NeZero.ne q (Nat.eq_zero_of_zero_dvd (h ▸ hd))⟩
  have hb := Nat.card_le_card_of_injective g hg
  rwa [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := ι),
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, Nat.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_coe] at hb

/-- Bound a nonnegative conductor-weighted sum over only the ordered pairs
with local height difference at most `H`. The bound uses the width `2H`. -/
theorem local_conductor_weighted_le {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (χ : ι → DirichletCharacter ℂ q) (t : ι → ℝ) {H u : ℝ} (hu : 0 < u)
    (hsep : ∀ i j, χ i = χ j → i ≠ j → u ≤ |t i - t j|) (E : ℕ → ℝ) (hE : ∀ a, 0 ≤ E a) :
    let P := (Finset.univ : Finset (ι × ι)).filter (fun p ↦ |t p.2 - t p.1| ≤ H)
    let c (p : ι × ι) := (χ p.1 * (χ p.2)⁻¹).conductor
    (∑ p ∈ P, E (c p)) ≤
      (Fintype.card ι * (⌊2 * H / u⌋₊ + 1) : ℕ) * ∑ a ∈ q.divisors, (a.totient : ℝ) * E a := by
  intro P c
  have hmap (p : ι × ι) (_ : p ∈ P) : c p ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨(χ p.1 * (χ p.2)⁻¹).conductor_dvd_level, NeZero.ne q⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  have hi :
    P.filter (fun p ↦ c p = a) =
      (Finset.univ : Finset (ι × ι)).filter (fun p ↦ c p = a ∧ |t p.2 - t p.1| ≤ H) := by
    dsimp only [P]
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun p _ ↦ and_comm
  have hc := local_conductor_pair_card_le (Nat.dvd_of_mem_divisors ha) χ t (H := H) hu hsep
  calc
    _ = ((P.filter (fun p ↦ c p = a)).card : ℝ) * E a := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun p hp ↦ congrArg E (Finset.mem_filter.mp hp).2
    _ ≤ ((Fintype.card ι * (a.totient * (⌊2 * H / u⌋₊ + 1)) : ℕ) : ℝ) * E a :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hi ▸ hc)) (hE a)
    _ = _ := by
      simp only [Nat.cast_mul]; ring

/-- For squarefree moduli and separated sample heights, bound the squared Poisson block
energy by a divisor sum of the conductor-dependent weighted Fourier bounds. -/
theorem separated_poisson_block_energy {q : ℕ} [NeZero q] (hq : Squarefree q) {ι : Type*}
    [Fintype ι] (χ : ι → DirichletCharacter ℂ q) (t : ι → ℝ) {T u : ℝ} (hu : 0 < u)
    (ht : ∀ i, |t i| ≤ T) (hsep : ∀ i j, χ i = χ j → i ≠ j → u ≤ |t i - t j|)
    (f : ι → ι → SchwartzMap ℝ ℂ) (U : Finset ℤ) (B : ℕ → ℝ) :
    let d (i j : ι) := (χ i * (χ j)⁻¹).conductor
    let A (i j : ι) :=
      ∑ k ∈ U,
        ((q : ℝ)⁻¹ : ℝ) •
          ((FourierTransform.fourier (f i j) : ℝ → ℂ) ((k : ℝ) / q) *
            gaussSum (χ i * (χ j)⁻¹) (ZMod.stdAddChar.mulShift (k : ZMod q)))
    (∀ i j,
        (∑ k ∈ U,
            ‖(FourierTransform.fourier (f i j) : ℝ → ℂ) ((k : ℝ) / q)‖ *
              ((q / d i j).gcd (k : ZMod q).val : ℝ)) ≤
          B (d i j)) →
      (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤
        (q : ℝ)⁻¹ ^ 2 *
          ((Fintype.card ι * (⌊2 * T / u⌋₊ + 1) : ℕ) *
            ∑ a ∈ q.divisors, (a.totient : ℝ) * ((a : ℝ) * B a ^ 2)) := by
  intro d A hB
  exact
    (squarefree_poisson_energy_by_cond hq χ f U B hB).trans
      (mul_le_mul_of_nonneg_left (separated_conductor_weighted_le χ t hu ht hsep B) (sq_nonneg _))

/-- Reducing a signed frequency modulo q preserves its gcd with each divisor r of q.
This lets the residue weights be counted on positive and negative integer blocks. -/
theorem gcd_frequency_residue {q r : ℕ} [NeZero q] (hr : r ∣ q) (k : ℤ) :
    r.gcd (k : ZMod q).val = r.gcd k.natAbs := by
  change Int.gcd (r : ℤ) ((k : ZMod q).val : ℤ) = Int.gcd (r : ℤ) k
  rw [ZMod.val_intCast]
  have hmod : (k % (q : ℤ)) % (r : ℤ) = k % (r : ℤ) :=
    Int.emod_emod_of_dvd k (Int.natCast_dvd_natCast.mpr hr)
  calc
    _ = (k % (q : ℤ)).gcd (r : ℤ) := Int.gcd_comm _ _
    _ = ((k % (q : ℤ)) % (r : ℤ)).gcd (r : ℤ) := (Int.gcd_emod _ _).symm
    _ = k.gcd (r : ℤ) := hmod ▸ Int.gcd_emod _ _
    _ = _ := Int.gcd_comm _ _

/-- There are at most twice the floor of `M / d` nonzero signed multiples
of a positive `d` within absolute radius `M`. -/
theorem signed_frequency_multiples_card {M d : ℕ} (hd : 0 < d) (U : Finset ℤ)
    (hU : ∀ k ∈ U, k ≠ 0 ∧ k.natAbs ≤ M ∧ d ∣ k.natAbs) : U.card ≤ 2 * (M / d) := by
  let P := (Finset.Ioc 0 (M / d)).image (fun n : ℕ ↦ (n : ℤ) * d)
  let N := (Finset.Ioc 0 (M / d)).image (fun n : ℕ ↦ -((n : ℤ) * d))
  have hsub : U ⊆ P ∪ N := by
    intro k hk
    obtain ⟨hk₀, hkM, hkd⟩ := hU k hk
    obtain ⟨n, he⟩ := hkd
    have hm : n ∈ Finset.Ioc 0 (M / d) := by
      apply Finset.mem_Ioc.mpr
      refine ⟨Nat.pos_of_ne_zero fun hn ↦ hk₀ (Int.natAbs_eq_zero.mp ?_), ?_⟩
      · rw [he, hn, mul_zero]
      · exact (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm n, ← he])
    have hcast : (n : ℤ) * d = (k.natAbs : ℤ) := by rw [he, Nat.cast_mul, mul_comm]
    rcases Int.natAbs_eq k with h | h
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨n, hm, hcast.trans h.symm⟩))
    · exact
        Finset.mem_union.mpr
          (Or.inr (Finset.mem_image.mpr ⟨n, hm, (congrArg Neg.neg hcast).trans h.symm⟩))
  calc
    U.card ≤ (P ∪ N).card := Finset.card_le_card hsub
    _ ≤ P.card + N.card := Finset.card_union_le _ _
    _ ≤ (Finset.Ioc 0 (M / d)).card + (Finset.Ioc 0 (M / d)).card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = _ := by rw [Nat.card_Ioc, Nat.sub_zero, two_mul]

/-- The total gcd weight of any nonzero signed frequency block of radius M is
at most twice the one-sided divisor-count bound. -/
theorem signed_frequency_gcd_sum_le {q r M : ℕ} [NeZero q] (hr : r ∣ q) (U : Finset ℤ)
    (hU : ∀ k ∈ U, k ≠ 0 ∧ k.natAbs ≤ M) :
    (∑ k ∈ U, r.gcd (k : ZMod q).val) ≤ 2 * (M * r.divisors.card) := by
  let P := (Finset.range M).image (fun n : ℕ ↦ (n : ℤ) + 1)
  let N := (Finset.range M).image (fun n : ℕ ↦ -((n : ℤ) + 1))
  have hp : Function.Injective (fun n : ℕ ↦ (n : ℤ) + 1) := fun _ _ h ↦
    Int.ofNat_inj.mp (add_right_cancel h)
  have hn : Function.Injective (fun n : ℕ ↦ -((n : ℤ) + 1)) := fun _ _ h ↦ hp (neg_injective h)
  have hsub : U ⊆ P ∪ N := by
    intro k hk
    obtain ⟨hk₀, hkM⟩ := hU k hk
    have hpos : 0 < k.natAbs := Nat.pos_of_ne_zero (fun h ↦ hk₀ (Int.natAbs_eq_zero.mp h))
    obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hnM := Finset.mem_range.mpr (Nat.lt_of_succ_le (he ▸ hkM))
    rcases Int.natAbs_eq k with h | h
    · exact
        Finset.mem_union.mpr
          (Or.inl
            (Finset.mem_image.mpr
              ⟨n, hnM, (by rw [← Int.natCast_succ, ← he] : (n : ℤ) + 1 = ↑k.natAbs).trans h.symm⟩))
    · exact
        Finset.mem_union.mpr
          (Or.inr
            (Finset.mem_image.mpr
              ⟨n, hnM,
                (by rw [← Int.natCast_succ, ← he] : -((n : ℤ) + 1) = -↑k.natAbs).trans h.symm⟩))
  have hd : Disjoint P N := by
    apply Finset.disjoint_left.mpr
    intro k hkP hkN
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hkP
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hkN
    linarith only [hi, hj, Int.natCast_nonneg i, Int.natCast_nonneg j]
  calc
    _ ≤ ∑ k ∈ P ∪ N, r.gcd k.natAbs := by
      simp only [gcd_frequency_residue hr]
      exact Finset.sum_le_sum_of_subset hsub
    _ = 2 * ∑ n ∈ Finset.range M, r.gcd (n + 1) := by
      rw [Finset.sum_union hd]
      dsimp only [P, N]
      rw [Finset.sum_image hp.injOn, Finset.sum_image hn.injOn, two_mul]
      simp only [Int.natAbs_neg, ← Int.natCast_succ, Int.natAbs_natCast]
    _ ≤ _ :=
      Nat.mul_le_mul_left 2
        (sum_frequency_gcd_le r M (Nat.pos_of_dvd_of_pos hr (Nat.pos_of_ne_zero (NeZero.ne q))))

/-- A uniform bound on the Fourier coefficients over a nonzero signed frequency
block bounds the weighted Fourier sum that enters the Poisson energy estimate. -/
theorem signed_weighted_fourier_sum_le {q r M : ℕ} [NeZero q] (hr : r ∣ q) (f : SchwartzMap ℝ ℂ)
    (U : Finset ℤ) (hU : ∀ k ∈ U, k ≠ 0 ∧ k.natAbs ≤ M) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ k ∈ U, ‖(FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / q)‖ ≤ B) :
    (∑ k ∈ U, ‖(FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / q)‖ * (r.gcd (k : ZMod q).val : ℝ)) ≤
      B * (2 * (M * r.divisors.card) : ℕ) := by
  calc
    _ ≤ ∑ k ∈ U, B * (r.gcd (k : ZMod q).val : ℝ) :=
      Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hf k hk) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (signed_frequency_gcd_sum_le hr U hU)) hB

/-- For a signed block bounded away from zero, Fourier derivative decay can be
combined with the gcd weight count while keeping the inner radius in the denominator. -/
theorem weighted_fourier_annulus_le {q r M : ℕ} [NeZero q] (hr : r ∣ q) (f : SchwartzMap ℝ ℂ)
    (U : Finset ℤ) {L R C : ℝ} (hL : 0 < L) (hR : 0 < R) (hC : 0 ≤ C) (m : ℕ)
    (hU : ∀ k ∈ U, R ≤ |(k : ℝ)| ∧ k.natAbs ≤ M)
    (hf :
      ∀ ξ : ℝ, ξ ≠ 0 → ‖(FourierTransform.fourier f : ℝ → ℂ) ξ‖ ≤ C / (2 * Real.pi * |ξ| * L) ^ m) :
    (∑ k ∈ U, ‖(FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / q)‖ * (r.gcd (k : ZMod q).val : ℝ)) ≤
      (C / (2 * Real.pi * (R / q) * L) ^ m) * (2 * (M * r.divisors.card) : ℕ) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hp : 0 < 2 * Real.pi * (R / q) * L :=
    mul_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) (div_pos hR hq)) hL
  have hk (k : ℤ) (hkU : k ∈ U) : k ≠ 0 := fun h ↦ by
    have hh := (hU k hkU).1
    rw [h, Int.cast_zero, abs_zero] at hh
    exact (not_le_of_gt hR) hh
  refine
    signed_weighted_fourier_sum_le hr f U (fun k hkU ↦ ⟨hk k hkU, (hU k hkU).2⟩)
      (div_nonneg hC (pow_nonneg hp.le _)) ?_
  intro k hkU
  have hd : R / q ≤ |(k : ℝ) / q| := by
    rw [abs_div, abs_of_pos hq]
    exact div_le_div_of_nonneg_right (hU k hkU).1 hq.le
  refine (hf _ (div_ne_zero (Int.cast_ne_zero.mpr (hk k hkU)) hq.ne')).trans ?_
  exact
    div_le_div_of_nonneg_left hC (pow_pos hp _)
      (pow_le_pow_left₀ hp.le
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd (mul_nonneg zero_le_two Real.pi_pos.le)) hL.le)
        m)

/-- Bound the squared Poisson energy of a signed annulus using height separation
and a conductor-dependent numerator in the Fourier decay bound. -/
theorem separated_poisson_annulus_energy {q M : ℕ} [NeZero q] (hq : Squarefree q) {ι : Type*}
    [Fintype ι] (χ : ι → DirichletCharacter ℂ q) (t : ι → ℝ) {T u L R : ℝ} (hu : 0 < u)
    (ht : ∀ i, |t i| ≤ T) (hsep : ∀ i j, χ i = χ j → i ≠ j → u ≤ |t i - t j|) (hL : 0 < L)
    (hR : 0 < R) (m : ℕ) (f : ι → ι → SchwartzMap ℝ ℂ) (U : Finset ℤ)
    (hU : ∀ k ∈ U, R ≤ |(k : ℝ)| ∧ k.natAbs ≤ M) (C : ℕ → ℝ) (hC : ∀ a, 0 ≤ C a) :
    let d (i j : ι) := (χ i * (χ j)⁻¹).conductor
    let A (i j : ι) :=
      ∑ k ∈ U,
        ((q : ℝ)⁻¹ : ℝ) •
          ((FourierTransform.fourier (f i j) : ℝ → ℂ) ((k : ℝ) / q) *
            gaussSum (χ i * (χ j)⁻¹) (ZMod.stdAddChar.mulShift (k : ZMod q)))
    let B (a : ℕ) := (C a / (2 * Real.pi * (R / q) * L) ^ m) * (2 * (M * (q / a).divisors.card) : ℕ)
    (∀ i j (ξ : ℝ),
        ξ ≠ 0 →
          ‖(FourierTransform.fourier (f i j) : ℝ → ℂ) ξ‖ ≤
            C (d i j) / (2 * Real.pi * |ξ| * L) ^ m) →
      (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤
        (q : ℝ)⁻¹ ^ 2 *
          ((Fintype.card ι * (⌊2 * T / u⌋₊ + 1) : ℕ) *
            ∑ a ∈ q.divisors, (a.totient : ℝ) * ((a : ℝ) * B a ^ 2)) := by
  intro d A B hf
  refine separated_poisson_block_energy hq χ t hu ht hsep f U B fun i j ↦ ?_
  exact
    weighted_fourier_annulus_le (Nat.div_dvd_of_dvd (χ i * (χ j)⁻¹).conductor_dvd_level) (f i j) U
      hL hR (hC _) m hU (hf i j)

/-- Construct the scaled log-phase family for pairs of heights in [−T,T].
The Fourier decay numerator then depends only on the cutoff, T, and the scale L. -/
theorem exists_scaled_height_fourier {ι : Type*} (w : ℝ → ℝ) (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w)
    (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) (t : ι → ℝ) {T L : ℝ} (hT : 0 ≤ T) (ht : ∀ i, |t i| ≤ T)
    (hL : 0 < L) (m : ℕ) :
    ∃ (f : ι → ι → SchwartzMap ℝ ℂ) (C : ℝ),
      0 ≤ C ∧
        (∀ i j x,
          f i j x =
            (w (x / L) ^ 2 : ℝ) * Complex.exp ((-((t i - t j) * Real.log x) : ℝ) * Complex.I)) ∧
        ∀ i j (ξ : ℝ),
          ξ ≠ 0 →
            ‖(FourierTransform.fourier (f i j) : ℝ → ℂ) ξ‖ ≤ C / (2 * Real.pi * |ξ| * L) ^ m := by
  classical
  obtain ⟨A, hA, hphase⟩ := exists_scaled_log_phase_fourier w hw hz
  let f (i j : ι) := (hphase hL (t i - t j)).choose
  let C := L * ∑ a ∈ Finset.range (m + 1), (m.choose a : ℝ) * A a * (2 * T + (m - a : ℕ)) ^ (m - a)
  refine ⟨f, C, ?_, fun i j ↦ (hphase hL (t i - t j)).choose_spec.1, ?_⟩
  · exact
      mul_nonneg hL.le
        (Finset.sum_nonneg fun a _ ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA a))
            (pow_nonneg (add_nonneg (mul_nonneg zero_le_two hT) (Nat.cast_nonneg _)) _))
  · intro i j ξ hξ
    refine ((hphase hL (t i - t j)).choose_spec.2 m hξ).trans ?_
    apply
      div_le_div_of_nonneg_right _
        (pow_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (abs_nonneg _)) hL.le) _)
    apply mul_le_mul_of_nonneg_left _ hL.le
    have hh : |t i - t j| ≤ 2 * T := (abs_sub _ _).trans (by linarith only [ht i, ht j])
    exact
      Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) (add_le_add_left hh _)
            _)
          (mul_nonneg (Nat.cast_nonneg _) (hA a))

/-- For a smooth cutoff supported on [1,2], the actual scaled log-phase blocks
obey the separated annulus energy estimate with a uniform Fourier numerator. -/
theorem exists_scaled_poisson_annulus_energy {q M : ℕ} [NeZero q] (hq : Squarefree q) {ι : Type*}
    [Fintype ι] (χ : ι → DirichletCharacter ℂ q) (t : ι → ℝ) {T u L R : ℝ} (hT : 0 ≤ T) (hu : 0 < u)
    (ht : ∀ i, |t i| ≤ T) (hsep : ∀ i j, χ i = χ j → i ≠ j → u ≤ |t i - t j|) (hL : 0 < L)
    (hR : 0 < R) (m : ℕ) (U : Finset ℤ) (hU : ∀ k ∈ U, R ≤ |(k : ℝ)| ∧ k.natAbs ≤ M) (w : ℝ → ℝ)
    (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w) (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) :
    ∃ (f : ι → ι → SchwartzMap ℝ ℂ) (C : ℝ),
      0 ≤ C ∧
        (∀ i j x,
            f i j x =
              (w (x / L) ^ 2 : ℝ) * Complex.exp ((-((t i - t j) * Real.log x) : ℝ) * Complex.I)) ∧
          let A (i j : ι) :=
            ∑ k ∈ U,
              ((q : ℝ)⁻¹ : ℝ) •
                ((FourierTransform.fourier (f i j) : ℝ → ℂ) ((k : ℝ) / q) *
                  gaussSum (χ i * (χ j)⁻¹) (ZMod.stdAddChar.mulShift (k : ZMod q)))
          let B (a : ℕ) :=
            C / (2 * Real.pi * (R / q) * L) ^ m * (2 * (M * (q / a).divisors.card) : ℕ)
          (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤
            (q : ℝ)⁻¹ ^ 2 *
              ((Fintype.card ι * (⌊2 * T / u⌋₊ + 1) : ℕ) *
                ∑ a ∈ q.divisors, (a.totient : ℝ) * ((a : ℝ) * B a ^ 2)) := by
  obtain ⟨f, C, hC, hf, hfourier⟩ := exists_scaled_height_fourier w hw hz t hT ht hL m
  exact
    ⟨f, C, hC, hf,
      separated_poisson_annulus_energy hq χ t hu ht hsep hL hR m f U hU (fun _ ↦ C) (fun _ ↦ hC)
        hfourier⟩

/-- The real phase in the Fourier transform of a rescaled logarithmic phase.
The variable y is measured in units of the cutoff scale, and v is the rescaled frequency. -/
noncomputable def logFourierPhase (t v y : ℝ) : ℝ :=
  -(t * Real.log y) - 2 * Real.pi * v * y

/-- Differentiate the rescaled phase at positive y, where the logarithm is smooth. -/
theorem hasDerivAt_logFourierPhase (t v : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (logFourierPhase t v) (-(t * y⁻¹) - 2 * Real.pi * v) y := by
  have hlog := ((Real.hasDerivAt_log hy.ne').const_mul t).neg
  have hlin := (hasDerivAt_id y).const_mul (2 * Real.pi * v)
  have he :
    ((-(fun x : ℝ ↦ t * Real.log x)) - (fun x ↦ 2 * Real.pi * v * x)) = logFourierPhase t v := rfl
  simpa only [mul_one, id_eq, he] using hlog.sub hlin

/-- The second derivative of the rescaled phase is independent of the frequency. -/
theorem hasDerivAt_logFourierSlope (t v : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x : ℝ ↦ -(t * x⁻¹) - 2 * Real.pi * v) (t / y ^ 2) y := by
  have h := (((hasDerivAt_inv hy.ne').const_mul t).neg).sub_const (2 * Real.pi * v)
  convert h using 1
  ring

/-- On the cutoff interval, the absolute second derivative is at least |t|/4.
This lower bound holds throughout the interval, including at a stationary point. -/
theorem logFourier_curvature_lower (t v : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (1 : ℝ) 2) :
    |t| / 4 ≤ |deriv (deriv (logFourierPhase t v)) y| := by
  have hy₀ : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
  have he : deriv (deriv (logFourierPhase t v)) y = t / y ^ 2 := by
    refine ((hasDerivAt_logFourierSlope t v hy₀).congr_of_eventuallyEq ?_).deriv
    filter_upwards [lt_mem_nhds hy₀] with x hx using (hasDerivAt_logFourierPhase t v hx).deriv
  rw [he, abs_div, abs_of_pos (pow_pos hy₀ _)]
  exact
    div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hy₀ _)
      ((pow_le_pow_left₀ hy₀.le hy.2 2).trans_eq (by ring))

/-- A stationary point on the cutoff interval can occur only in the frequency band
where the magnitude of the linear slope is between half and all of the height difference. -/
theorem logFourier_stationary_band (t v : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (1 : ℝ) 2)
    (hstat : deriv (logFourierPhase t v) y = 0) :
    |t| / 2 ≤ |2 * Real.pi * v| ∧ |2 * Real.pi * v| ≤ |t| := by
  have hy₀ : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
  rw [(hasDerivAt_logFourierPhase t v hy₀).deriv] at hstat
  have he : 2 * Real.pi * v = -(t / y) := by
    rw [div_eq_mul_inv]
    exact (sub_eq_zero.mp hstat).symm
  rw [he, abs_neg, abs_div, abs_of_pos hy₀]
  exact ⟨div_le_div_of_nonneg_left (abs_nonneg _) hy₀ hy.2, div_le_self (abs_nonneg _) hy.1⟩

/-- The slope separates any two points of the cutoff interval at a rate at
least |t|/4. The linear Fourier term cancels from the slope difference. -/
theorem logFourier_slope_separation (t v : ℝ) {a b : ℝ} (ha : a ∈ Set.Icc (1 : ℝ) 2)
    (hb : b ∈ Set.Icc (1 : ℝ) 2) :
    |t| * |b - a| / 4 ≤ |deriv (logFourierPhase t v) b - deriv (logFourierPhase t v) a| := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha.1
  have hb₀ : 0 < b := zero_lt_one.trans_le hb.1
  rw [(hasDerivAt_logFourierPhase t v ha₀).deriv, (hasDerivAt_logFourierPhase t v hb₀).deriv]
  have he :
    -(t * b⁻¹) - 2 * Real.pi * v - (-(t * a⁻¹) - 2 * Real.pi * v) = t * (b - a) / (a * b) := by
    apply (eq_div_iff (mul_ne_zero ha₀.ne' hb₀.ne')).mpr
    calc
      _ = t * (b * (a⁻¹ * a) - a * (b⁻¹ * b)) := by ring
      _ = _ := by simp only [inv_mul_cancel₀ ha₀.ne', inv_mul_cancel₀ hb₀.ne', mul_one]
  rw [he, abs_div, abs_mul, abs_of_pos (mul_pos ha₀ hb₀)]
  apply div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_pos ha₀ hb₀)
  exact (mul_le_mul ha.2 hb.2 hb₀.le zero_le_two).trans_eq (by ring)

/-- Any two points where the slope has magnitude at most ε lie within
distance 8ε/|t|. This is the width bound for the near-stationary part. -/
theorem logFourier_small_slope_width {t v ε a b : ℝ} (ht : t ≠ 0) (ha : a ∈ Set.Icc (1 : ℝ) 2)
    (hb : b ∈ Set.Icc (1 : ℝ) 2) (hsa : |deriv (logFourierPhase t v) a| ≤ ε)
    (hsb : |deriv (logFourierPhase t v) b| ≤ ε) : |b - a| ≤ 8 * ε / |t| := by
  apply (le_div_iff₀ (abs_pos.mpr ht)).mpr
  have hs :=
    (logFourier_slope_separation t v ha hb).trans ((abs_sub _ _).trans (add_le_add hsb hsa))
  rw [mul_comm |t|] at hs
  linarith only [hs]

/-- The portion of the oscillatory integral between two small-slope endpoints
has norm bounded by the amplitude bound times the near-stationary width. -/
theorem logFourier_near_integral_le {t v ε a b C : ℝ} (ht : t ≠ 0) (ha : a ∈ Set.Icc (1 : ℝ) 2)
    (hb : b ∈ Set.Icc (1 : ℝ) 2) (hsa : |deriv (logFourierPhase t v) a| ≤ ε)
    (hsb : |deriv (logFourierPhase t v) b| ≤ ε) (w : ℝ → ℂ) (hC : 0 ≤ C)
    (hw : ∀ x ∈ Set.uIcc a b, ‖w x‖ ≤ C) :
    ‖∫ x in a..b, w x * Complex.exp ((logFourierPhase t v x : ℂ) * Complex.I)‖ ≤
      C * (8 * ε / |t|) := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun x hx ↦ ?_).trans ?_
  · rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_im, Complex.I_re, mul_zero,
      zero_mul, sub_zero, Real.exp_zero, mul_one]
    exact hw x (Set.uIoc_subset_uIcc hx)
  · exact mul_le_mul_of_nonneg_left (logFourier_small_slope_width ht ha hb hsa hsb) hC

/-- The exponential of the log-Fourier phase differentiates to itself multiplied
by the imaginary unit and the real phase slope. -/
theorem hasDerivAt_logFourierExp (t v : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y ↦ Complex.exp ((logFourierPhase t v y : ℂ) * Complex.I))
      (Complex.exp ((logFourierPhase t v x : ℂ) * Complex.I) *
        (Complex.ofReal (deriv (logFourierPhase t v) x) * Complex.I))
      x := by
  have h := hasDerivAt_logFourierPhase t v hx
  rw [h.deriv]
  exact (Complex.hasDerivAt_exp _).comp x (h.ofReal_comp.mul_const Complex.I)

/-- Where the phase slope is nonzero, integrate by parts using the amplitude
divided by the complex phase derivative. The correction involves its derivative. -/
theorem logFourier_integral_parts {t v a b : ℝ} (hx : ∀ x ∈ Set.uIcc a b, 0 < x)
    (hn : ∀ x ∈ Set.uIcc a b, deriv (logFourierPhase t v) x ≠ 0) (w z' : ℝ → ℂ) :
    let e (x : ℝ) := Complex.exp ((logFourierPhase t v x : ℂ) * Complex.I)
    let z (x : ℝ) := w x / (Complex.ofReal (deriv (logFourierPhase t v) x) * Complex.I)
    (∀ x ∈ Set.uIcc a b, HasDerivAt z (z' x) x) →
      IntervalIntegrable (fun x ↦ z' x * e x) MeasureTheory.volume a b →
      IntervalIntegrable (fun x ↦ w x * e x) MeasureTheory.volume a b →
      (∫ x in a..b, w x * e x) = z b * e b - z a * e a - ∫ x in a..b, z' x * e x := by
  intro e z hz hze hwe
  have he (x : ℝ) (h : x ∈ Set.uIcc a b) :
    HasDerivAt (fun y ↦ z y * e y) (z' x * e x + w x * e x) x := by
    have hmul := (hz x h).mul (hasDerivAt_logFourierExp t v (hx x h))
    have hne : Complex.ofReal (deriv (logFourierPhase t v) x) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (hn x h)) Complex.I_ne_zero
    convert hmul using 1
    dsimp only [z, e]
    rw [add_right_inj, div_mul_eq_mul_div]
    exact (eq_div_iff hne).mpr (by ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt he (hze.add hwe)
  rw [intervalIntegral.integral_add hze hwe] at h
  exact eq_sub_of_add_eq (by rwa [add_comm])

/-- On an ordered interval with nonzero phase slope, the integral norm is
bounded by the two endpoint quotients plus the integral of the quotient derivative norm. -/
theorem logFourier_far_integral_le {t v a b : ℝ} (hab : a ≤ b) (hx : ∀ x ∈ Set.uIcc a b, 0 < x)
    (hn : ∀ x ∈ Set.uIcc a b, deriv (logFourierPhase t v) x ≠ 0) (w z' : ℝ → ℂ) :
    let e (x : ℝ) := Complex.exp ((logFourierPhase t v x : ℂ) * Complex.I)
    let z (x : ℝ) := w x / (Complex.ofReal (deriv (logFourierPhase t v) x) * Complex.I)
    (∀ x ∈ Set.uIcc a b, HasDerivAt z (z' x) x) →
      IntervalIntegrable (fun x ↦ z' x * e x) MeasureTheory.volume a b →
      IntervalIntegrable (fun x ↦ w x * e x) MeasureTheory.volume a b →
      ‖∫ x in a..b, w x * e x‖ ≤
        ‖w b‖ / |deriv (logFourierPhase t v) b| + ‖w a‖ / |deriv (logFourierPhase t v) a| +
          ∫ x in a..b, ‖z' x‖ := by
  intro e z hz hze hwe
  have he (x : ℝ) : ‖e x‖ = 1 := by
    simp only [e, Complex.norm_exp, Complex.mul_re, Complex.ofReal_im, Complex.I_re, mul_zero,
      zero_mul, sub_zero, Real.exp_zero]
  rw [logFourier_integral_parts hx hn w z' hz hze hwe]
  change ‖z b * e b - z a * e a - (∫ x in a..b, z' x * e x)‖ ≤ _
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans_eq ?_) ?_)
  · simp only [norm_mul, he, mul_one, z, norm_div, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs]
  · have h :=
      intervalIntegral.norm_integral_le_integral_norm (f := fun x ↦ z' x * e x) (μ :=
        MeasureTheory.volume) hab
    simpa only [norm_mul, he, mul_one] using h

/-- The reciprocal slope is differentiable wherever the log-Fourier slope is nonzero. -/
theorem hasDerivAt_inv_logFourierSlope {t v x : ℝ} (hx : 0 < x)
    (hn : deriv (logFourierPhase t v) x ≠ 0) :
    HasDerivAt (fun y ↦ (deriv (logFourierPhase t v) y)⁻¹)
      (-(t / x ^ 2) / deriv (logFourierPhase t v) x ^ 2) x := by
  have h :=
    (hasDerivAt_logFourierSlope t v hx).congr_of_eventuallyEq
      (by filter_upwards [lt_mem_nhds hx] with y hy using (hasDerivAt_logFourierPhase t v hy).deriv)
  exact h.inv hn

/-- A continuous nonzero function on the interval between two points has
the same sign at both endpoints. Its endpoint magnitudes plus its signed
increment are therefore bounded by twice the uniform bound. -/
private theorem endpoint_increment_le {f : ℝ → ℝ} {a b M : ℝ} (hc : ContinuousOn f (Set.uIcc a b))
    (hn : ∀ x ∈ Set.uIcc a b, f x ≠ 0) (ha : |f a| ≤ M) (hb : |f b| ≤ M) :
    |f a| + |f b| + (f b - f a) ≤ 2 * M := by
  have hzero : (0 : ℝ) ∉ Set.uIcc (f a) (f b) := by
    intro hz
    obtain ⟨x, hx, he⟩ := intermediate_value_uIcc hc hz
    exact hn x hx he
  rcases le_total 0 (f a) with h | h
  · have h' := le_of_not_ge fun h' ↦ hzero (Set.mem_uIcc.mpr (Or.inr ⟨h', h⟩))
    rw [abs_of_nonneg h, abs_of_nonneg h']
    linarith only [le_abs_self (f b), hb]
  · have h' := le_of_not_ge fun h' ↦ hzero (Set.mem_uIcc.mpr (Or.inl ⟨h, h'⟩))
    rw [abs_of_nonpos h, abs_of_nonpos h']
    linarith only [neg_abs_le (f a), ha]

/-- On a positive interval with slope magnitude at least ε, the two
reciprocal endpoint magnitudes and the integral of the absolute derivative
together cost at most 2/ε. The signed reciprocal never crosses zero. -/
theorem logFourier_inv_slope_integral_le {t v a b ε : ℝ} (hε : 0 < ε)
    (hx : ∀ x ∈ Set.uIcc a b, 0 < x)
    (hs : ∀ x ∈ Set.uIcc a b, ε ≤ |deriv (logFourierPhase t v) x|) :
    1 / |deriv (logFourierPhase t v) a| + 1 / |deriv (logFourierPhase t v) b| +
        (∫ x in a..b, |t| / x ^ 2 / deriv (logFourierPhase t v) x ^ 2) ≤
      2 / ε := by
  let s := if 0 ≤ t then (-1 : ℝ) else 1
  let g (x : ℝ) := (deriv (logFourierPhase t v) x)⁻¹
  let H (x : ℝ) := |t| / x ^ 2 / deriv (logFourierPhase t v) x ^ 2
  have hn (x : ℝ) (h : x ∈ Set.uIcc a b) : deriv (logFourierPhase t v) x ≠ 0 :=
    abs_pos.mp (hε.trans_le (hs x h))
  have he (x : ℝ) (h : x ∈ Set.uIcc a b) : HasDerivAt (fun y ↦ s * g y) (H x) x := by
    have hder := (hasDerivAt_inv_logFourierSlope (hx x h) (hn x h)).const_mul s
    convert hder using 1
    by_cases ht : 0 ≤ t
    · simp only [H, s, ite_eq_left ht, abs_of_nonneg ht, neg_one_mul, neg_div, neg_neg]
    · simp only [H, s, ite_eq_right ht, abs_of_neg (lt_of_not_ge ht), one_mul, neg_div]
  have hc : ContinuousOn H (Set.uIcc a b) := by
    intro x h
    have hsl :=
      (hasDerivAt_logFourierSlope t v (hx x h)).congr_of_eventuallyEq
        (by
          filter_upwards [lt_mem_nhds (hx x h)] with y hy using
            (hasDerivAt_logFourierPhase t v hy).deriv)
    exact
      ((continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ (hx x h).ne')).div
          (hsl.continuousAt.pow 2) (pow_ne_zero _ (hn x h))).continuousWithinAt
  have hsign : |s| = 1 := by
    dsimp only [s]
    split
    · rw [abs_neg, abs_one]
    · exact abs_one
  have hg (x : ℝ) : |s * g x| = 1 / |deriv (logFourierPhase t v) x| := by
    rw [abs_mul, hsign, one_mul, one_div, abs_inv]
  have hb (x : ℝ) (h : x ∈ Set.uIcc a b) : |s * g x| ≤ 1 / ε := by
    rw [hg]
    exact div_le_div_of_nonneg_left zero_le_one hε (hs x h)
  have hs : s ≠ 0 := abs_pos.mp (hsign.symm ▸ zero_lt_one)
  have hne (x : ℝ) (h : x ∈ Set.uIcc a b) : s * g x ≠ 0 := mul_ne_zero hs (inv_ne_zero (hn x h))
  rw [← hg, ← hg, intervalIntegral.integral_eq_sub_of_hasDerivAt he hc.intervalIntegrable]
  exact
    (endpoint_increment_le (f := fun x ↦ s * g x)
          (fun x h ↦ (he x h).continuousAt.continuousWithinAt) hne (hb a Set.left_mem_uIcc)
          (hb b Set.right_mem_uIcc)).trans_eq
      (by ring)

/-- The derivative of the integration-by-parts amplitude consists of a weight
derivative term and a reciprocal-slope derivative term. -/
theorem hasDerivAt_logFourierAmplitude {t v x : ℝ} {w : ℝ → ℂ} {w' : ℂ} (hx : 0 < x)
    (hn : deriv (logFourierPhase t v) x ≠ 0) (hw : HasDerivAt w w' x) :
    let g (y : ℝ) := (deriv (logFourierPhase t v) y)⁻¹
    let g' := -(t / x ^ 2) / deriv (logFourierPhase t v) x ^ 2
    HasDerivAt (fun y ↦ w y / (Complex.ofReal (deriv (logFourierPhase t v) y) * Complex.I))
      ((w' * (g x : ℂ) + w x * (g' : ℂ)) * Complex.I⁻¹) x := by
  intro g g'
  have h := (hw.mul (hasDerivAt_inv_logFourierSlope hx hn).ofReal_comp).mul_const Complex.I⁻¹
  convert h using 1
  ext y
  simp only [Pi.mul_apply, div_eq_mul_inv, mul_inv_rev, Complex.ofReal_inv]
  ring

/-- On an interval where the slope has magnitude at least ε, bounded amplitude
and amplitude derivative give an inverse-slope bound for the oscillatory integral. -/
theorem logFourier_far_bound {t v a b ε C D : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hx : ∀ x ∈ Set.Icc a b, 0 < x) (hs : ∀ x ∈ Set.Icc a b, ε ≤ |deriv (logFourierPhase t v) x|)
    (w w' : ℝ → ℂ) (hw : ∀ x ∈ Set.Icc a b, HasDerivAt w (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc a b)) (hC : 0 ≤ C) (hamp : ∀ x ∈ Set.Icc a b, ‖w x‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc a b, ‖w' x‖ ≤ D) :
    ‖∫ x in a..b, w x * Complex.exp ((logFourierPhase t v x : ℂ) * Complex.I)‖ ≤
      (2 * C + D * (b - a)) / ε := by
  rw [← Set.uIcc_of_le hab] at hx hs hw hw' hamp hder
  let p := deriv (logFourierPhase t v)
  let H (x : ℝ) := |t| / x ^ 2 / p x ^ 2
  let z' (x : ℝ) :=
    (w' x * Complex.ofReal ((p x)⁻¹) + w x * Complex.ofReal (-(t / x ^ 2) / p x ^ 2)) * Complex.I⁻¹
  let e (x : ℝ) := Complex.exp ((logFourierPhase t v x : ℂ) * Complex.I)
  have hn (x : ℝ) (h : x ∈ Set.uIcc a b) : p x ≠ 0 := abs_pos.mp (hε.trans_le (hs x h))
  have hp (x : ℝ) (h : x ∈ Set.uIcc a b) : ContinuousAt p x :=
    ((hasDerivAt_logFourierSlope t v (hx x h)).congr_of_eventuallyEq
        (by
          filter_upwards [lt_mem_nhds (hx x h)] with y hy using
            (hasDerivAt_logFourierPhase t v hy).deriv)).continuousAt
  have hc : ContinuousOn w (Set.uIcc a b) := fun x h ↦ (hw x h).continuousAt.continuousWithinAt
  have he : ContinuousOn e (Set.uIcc a b) := fun x h ↦
    (hasDerivAt_logFourierExp t v (hx x h)).continuousAt.continuousWithinAt
  have hg : ContinuousOn (fun x ↦ -t / x ^ 2 / p x ^ 2) (Set.uIcc a b) := fun x h ↦
    ((continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ (hx x h).ne')).div
        ((hp x h).pow 2) (pow_ne_zero _ (hn x h))).continuousWithinAt
  have hH : ContinuousOn H (Set.uIcc a b) := fun x h ↦
    ((continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ (hx x h).ne')).div
        ((hp x h).pow 2) (pow_ne_zero _ (hn x h))).continuousWithinAt
  have hz : ContinuousOn z' (Set.uIcc a b) := by
    have hi : ContinuousOn (fun x ↦ (p x)⁻¹) (Set.uIcc a b) := fun x h ↦
      ((hp x h).inv₀ (hn x h)).continuousWithinAt
    exact
      ((hw'.mul (Complex.continuous_ofReal.comp_continuousOn hi)).add
            (hc.mul
              (Complex.continuous_ofReal.comp_continuousOn (by simpa only [neg_div] using hg)))).mul
        continuousOn_const
  have hpt (x : ℝ) (h : x ∈ Set.uIcc a b) : ‖z' x‖ ≤ D / ε + C * H x := by
    simp only [z', norm_mul, norm_inv, Complex.norm_I, inv_one, mul_one]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, ← div_eq_mul_inv]
      exact
        (div_le_div_of_nonneg_right (hder x h) (abs_nonneg _)).trans
          (div_le_div_of_nonneg_left ((norm_nonneg _).trans (hder x h)) hε (hs x h))
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_div,
        abs_of_nonneg (sq_nonneg (p x)), abs_of_nonneg (sq_nonneg x)]
      exact
        mul_le_mul_of_nonneg_right (hamp x h)
          (div_nonneg (div_nonneg (abs_nonneg t) (sq_nonneg x)) (sq_nonneg _))
  have hI : (∫ x in a..b, ‖z' x‖) ≤ D / ε * (b - a) + C * (∫ x in a..b, H x) := by
    have h :=
      intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab hz.norm.intervalIntegrable
        (continuousOn_const.add (hH.const_mul C)).intervalIntegrable
        (fun x hx' ↦ hpt x (Set.uIcc_of_le hab ▸ hx'))
    simp only [Pi.add_apply] at h
    rw [intervalIntegral.integral_add intervalIntegrable_const (hH.const_mul C).intervalIntegrable,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at h
    exact h.trans_eq (by rw [mul_comm (b - a)])
  have hend (x : ℝ) (h : x ∈ Set.uIcc a b) : ‖w x‖ / |p x| ≤ C / |p x| :=
    div_le_div_of_nonneg_right (hamp x h) (abs_nonneg _)
  refine
    (logFourier_far_integral_le hab hx hn w z'
          (fun x h ↦ hasDerivAt_logFourierAmplitude (hx x h) (hn x h) (hw x h))
          (hz.mul he).intervalIntegrable (hc.mul he).intervalIntegrable).trans
      ?_
  have hcost : 1 / |p a| + 1 / |p b| + (∫ x in a..b, H x) ≤ 2 / ε :=
    logFourier_inv_slope_integral_le hε hx hs
  refine
    (add_le_add (add_le_add (hend b Set.right_mem_uIcc) (hend a Set.left_mem_uIcc)) hI).trans ?_
  calc
    _ = D / ε * (b - a) + C * (1 / |p a| + 1 / |p b| + (∫ x in a..b, H x)) := by ring
    _ ≤ D / ε * (b - a) + C * (2 / ε) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hcost hC)
    _ = _ := by ring

/-- A nonempty sublevel set on a compact interval supplies the two cut points
for splitting an integral into a central piece and two outer pieces. -/
private theorem sublevel_outer_intervals {f : ℝ → ℝ} {a b ε : ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (h : (Set.Icc a b ∩ f ⁻¹' Set.Iic ε).Nonempty) :
    ∃ c d,
      c ∈ Set.Icc a b ∧
        d ∈ Set.Icc a b ∧
        c ≤ d ∧
        f c ≤ ε ∧
        f d ≤ ε ∧ (a < c → ∀ x ∈ Set.Icc a c, ε ≤ f x) ∧ (d < b → ∀ x ∈ Set.Icc d b, ε ≤ f x) := by
  let S := Set.Icc a b ∩ f ⁻¹' Set.Iic ε
  have hc : IsCompact S :=
    isCompact_Icc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      Set.inter_subset_left
  have hmin := hc.sInf_mem h
  have hmax := hc.sSup_mem h
  have hab := hmin.1.1.trans hmin.1.2
  refine ⟨sInf S, sSup S, hmin.1, hmax.1, le_csSup hc.bddAbove hmin, hmin.2, hmax.2, ?_, ?_⟩
  · intro hl x hx
    by_contra! hbad
    have ha : ε < f a :=
      lt_of_not_ge fun h₁ ↦ (not_le_of_gt hl) (csInf_le hc.bddBelow ⟨⟨le_rfl, hab⟩, h₁⟩)
    have hsub : Set.Icc a x ⊆ Set.Icc a b := fun y hy ↦ ⟨hy.1, hy.2.trans (hx.2.trans hmin.1.2)⟩
    obtain ⟨y, hy, hey⟩ := intermediate_value_Icc' hx.1 (hf.mono hsub) ⟨hbad.le, ha.le⟩
    have hylt := lt_of_le_of_ne hy.2 (fun he ↦ (ne_of_lt hbad) (he ▸ hey))
    exact (not_lt_of_ge (csInf_le hc.bddBelow ⟨hsub hy, hey.le⟩)) (hylt.trans_le hx.2)
  · intro hr x hx
    by_contra! hbad
    have hb : ε < f b :=
      lt_of_not_ge fun h₂ ↦ (not_le_of_gt hr) (le_csSup hc.bddAbove ⟨⟨hab, le_rfl⟩, h₂⟩)
    have hsub : Set.Icc x b ⊆ Set.Icc a b := fun y hy ↦ ⟨hmax.1.1.trans (hx.1.trans hy.1), hy.2⟩
    obtain ⟨y, hy, hey⟩ := intermediate_value_Icc hx.2 (hf.mono hsub) ⟨hbad.le, hb.le⟩
    have hylt := lt_of_le_of_ne hy.1 (fun he ↦ (ne_of_lt hbad) (he.symm ▸ hey))
    exact (not_lt_of_ge (le_csSup hc.bddAbove ⟨hsub hy, hey.le⟩)) (hx.1.trans_lt hylt)

/-- Split the cutoff interval at the extreme points with small phase slope.
The far pieces use integration by parts and the central piece uses its width. -/
theorem logFourier_integral_split_bound {t v ε C D : ℝ} (ht : t ≠ 0) (hε : 0 < ε) (w w' : ℝ → ℂ)
    (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt w (w' x) x) (hw' : ContinuousOn w' (Set.Icc 1 2))
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hamp : ∀ x ∈ Set.Icc 1 2, ‖w x‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    ‖∫ x in (1 : ℝ)..2, w x * Complex.exp ((logFourierPhase t v x : ℂ) * Complex.I)‖ ≤
      (4 * C + D) / ε + C * (8 * ε / |t|) := by
  let f (x : ℝ) := |deriv (logFourierPhase t v) x|
  let g (x : ℝ) := w x * Complex.exp ((logFourierPhase t v x : ℂ) * Complex.I)
  have hp (x : ℝ) (hx : x ∈ Set.Icc (1 : ℝ) 2) : 0 < x := zero_lt_one.trans_le hx.1
  have hf : ContinuousOn f (Set.Icc 1 2) := by
    intro x hx
    have h :=
      (hasDerivAt_logFourierSlope t v (hp x hx)).congr_of_eventuallyEq
        (by
          filter_upwards [lt_mem_nhds (hp x hx)] with y hy using
            (hasDerivAt_logFourierPhase t v hy).deriv)
    exact h.continuousAt.abs.continuousWithinAt
  have hg : ContinuousOn g (Set.Icc 1 2) := fun x hx ↦
    ((hw x hx).mul (hasDerivAt_logFourierExp t v (hp x hx))).continuousAt.continuousWithinAt
  have hfar {a b : ℝ} (ha : 1 ≤ a) (hb : b ≤ 2) (hab : a ≤ b)
    (hs : a < b → ∀ x ∈ Set.Icc a b, ε ≤ f x) : ‖∫ x in a..b, g x‖ ≤ (2 * C + D * (b - a)) / ε := by
    obtain he | hl := hab.eq_or_lt
    · subst b
      rw [intervalIntegral.integral_same, norm_zero]
      exact
        div_nonneg (add_nonneg (mul_nonneg zero_le_two hC) (mul_nonneg hD (sub_nonneg.mpr le_rfl)))
          hε.le
    · have hsub : Set.Icc a b ⊆ Set.Icc (1 : ℝ) 2 := fun x hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩
      exact
        logFourier_far_bound hab hε (fun x hx ↦ hp x (hsub hx)) (hs hl) w w'
          (fun x hx ↦ hw x (hsub hx)) (hw'.mono hsub) hC (fun x hx ↦ hamp x (hsub hx))
          (fun x hx ↦ hder x (hsub hx))
  by_cases hs : (Set.Icc (1 : ℝ) 2 ∩ f ⁻¹' Set.Iic ε).Nonempty
  · obtain ⟨c, d, hc, hd, hcd, hfc, hfd, hleft, hright⟩ := sublevel_outer_intervals hf hs
    have hi {a b : ℝ} (ha : 1 ≤ a) (hb : b ≤ 2) (hab : a ≤ b) :
      IntervalIntegrable g MeasureTheory.volume a b := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hab]
      exact hg.mono fun _ hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩
    have hmid :=
      logFourier_near_integral_le ht hc hd hfc hfd w hC
        (fun x hx ↦ by
          rw [Set.uIcc_of_le hcd] at hx
          exact hamp x ⟨hc.1.trans hx.1, hx.2.trans hd.2⟩)
    have hsum :=
      intervalIntegral.integral_add_adjacent_intervals (hi le_rfl hc.2 hc.1) (hi hc.1 hd.2 hcd)
    have hall :=
      intervalIntegral.integral_add_adjacent_intervals (hi le_rfl hd.2 hd.1) (hi hd.1 le_rfl hd.2)
    change ‖∫ x in (1 : ℝ)..2, g x‖ ≤ _
    rw [← hall, ← hsum]
    have he :=
      (norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add (hfar le_rfl hc.2 hc.1 hleft) hmid))
          (hfar hd.1 le_rfl hd.2 hright))
    apply he.trans
    have hlen : 2 * C + D * (c - 1) + (2 * C + D * (2 - d)) ≤ 4 * C + D := by
      linarith only [mul_le_mul_of_nonneg_left hcd hD]
    rw [add_right_comm, ← add_div]
    exact add_le_add (div_le_div_of_nonneg_right hlen hε.le) le_rfl
  · apply (hfar le_rfl le_rfl one_le_two (fun _ x hx ↦ ?_)).trans
    · apply le_add_of_le_of_nonneg
      · exact div_le_div_of_nonneg_right (by linarith only [hC]) hε.le
      · exact mul_nonneg hC (div_nonneg (mul_nonneg (by norm_num only) hε.le) (abs_nonneg _))
    · exact le_of_not_ge (fun h ↦ hs ⟨x, hx, h⟩)

/-- Choosing the slope threshold as the square root of the absolute height
difference gives square-root decay, uniformly in the linear Fourier frequency. -/
theorem logFourier_integral_sqrt_bound {t v C D : ℝ} (ht : t ≠ 0) (w w' : ℝ → ℂ)
    (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt w (w' x) x) (hw' : ContinuousOn w' (Set.Icc 1 2))
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hamp : ∀ x ∈ Set.Icc 1 2, ‖w x‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    ‖∫ x in (1 : ℝ)..2, w x * Complex.exp ((logFourierPhase t v x : ℂ) * Complex.I)‖ ≤
      (12 * C + D) / Real.sqrt |t| := by
  have hp := Real.sqrt_pos.2 (abs_pos.mpr ht)
  have he : 8 * Real.sqrt |t| / |t| = 8 / Real.sqrt |t| := by
    apply (div_eq_div_iff (abs_pos.mpr ht).ne' hp.ne').2
    rw [mul_assoc, Real.mul_self_sqrt (abs_nonneg t)]
  refine (logFourier_integral_split_bound ht hp w w' hw hw' hC hD hamp hder).trans_eq ?_
  rw [he]
  ring

/-- Rescale the Fourier integral to the support [1,2]. The transformation contributes
a factor L and a constant phase of unit modulus, and replaces ξ by Lξ. -/
theorem scaled_phase_fourier_integral (w : ℝ → ℝ) (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) {L : ℝ}
    (hL : 0 < L) (t ξ : ℝ) (f : SchwartzMap ℝ ℂ)
    (hf : ∀ x : ℝ, f x = (w (x / L) ^ 2 : ℝ) * Complex.exp ((-(t * Real.log x) : ℝ) * Complex.I)) :
    (FourierTransform.fourier f : ℝ → ℂ) ξ =
      (L : ℂ) * Complex.exp ((-(t * Real.log L) : ℝ) * Complex.I) *
        ∫ y in (1 : ℝ)..2,
          (w y ^ 2 : ℝ) * Complex.exp ((logFourierPhase t (L * ξ) y : ℂ) * Complex.I) := by
  let g (x : ℝ) := Complex.exp ((-2 * Real.pi * x * ξ) * Complex.I) * f x
  let p := Complex.exp ((-(t * Real.log L) : ℝ) * Complex.I)
  have hs : (∫ x : ℝ, g x) = (L : ℂ) * ∫ y : ℝ, g (L * y) := by
    rw [MeasureTheory.Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hL),
      Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hL.ne',
      Complex.ofReal_one, one_mul]
  have hz' (y : ℝ) (hy : y ∉ Set.Icc (1 : ℝ) 2) : g (L * y) = 0 := by
    simp only [g, hf, mul_div_cancel_left₀ _ hL.ne', hz y hy, zero_pow (by decide : (2 : ℕ) ≠ 0),
      Complex.ofReal_zero, zero_mul, mul_zero]
  rw [hybrid_fourier_exp]
  change (∫ x : ℝ, g x) = _
  rw [hs, ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hz', mul_assoc,
    intervalIntegral.integral_of_le one_le_two, ← MeasureTheory.integral_Icc_eq_integral_Ioc, ←
    MeasureTheory.integral_const_mul p]
  apply congrArg ((L : ℂ) * ·)
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
  intro y hy
  have hy₀ : 0 < y := zero_lt_one.trans_le hy.1
  simp only [g, p, hf, mul_div_cancel_left₀ _ hL.ne', Real.log_mul hL.ne' hy₀.ne', logFourierPhase]
  have he :
    (-2 * (Real.pi : ℂ) * ↑(L * y) * ↑ξ) * Complex.I +
        (-(t * (Real.log L + Real.log y)) : ℝ) * Complex.I =
      (-(t * Real.log L) : ℝ) * Complex.I +
        (-(t * Real.log y) - 2 * Real.pi * (L * ξ) * y : ℝ) * Complex.I := by
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
      Complex.ofReal_add]
    ring
  calc
    _ =
        (w y ^ 2 : ℝ) *
          Complex.exp
            ((-2 * (Real.pi : ℂ) * ↑(L * y) * ↑ξ) * Complex.I +
              (-(t * (Real.log L + Real.log y)) : ℝ) * Complex.I) :=
      by
      rw [Complex.exp_add]
      ring
    _ = _ := by
      rw [he, Complex.exp_add]
      ring

/-- The Fourier transform of the scaled cutoff phase has square-root decay in
the nonzero height difference, with a factor L for the original cutoff length. -/
theorem scaled_phase_fourier_sqrt_le (w : ℝ → ℝ) (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0)
    {L t C D : ℝ} (hL : 0 < L) (ht : t ≠ 0) (ξ : ℝ) (f : SchwartzMap ℝ ℂ)
    (hf : ∀ x : ℝ, f x = (w (x / L) ^ 2 : ℝ) * Complex.exp ((-(t * Real.log x) : ℝ) * Complex.I))
    (w' : ℝ → ℂ) (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt (fun y ↦ Complex.ofReal (w y ^ 2)) (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc 1 2)) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖Complex.ofReal (w x ^ 2)‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    ‖(FourierTransform.fourier f : ℝ → ℂ) ξ‖ ≤ L * ((12 * C + D) / Real.sqrt |t|) := by
  rw [scaled_phase_fourier_integral w hz hL t ξ f hf]
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero, Real.exp_zero,
    mul_one]
  exact
    mul_le_mul_of_nonneg_left (logFourier_integral_sqrt_bound ht _ w' hw hw' hC hD hamp hder) hL.le

/-- For a nonzero height difference, the Fourier mass weighted by the complementary
modulus gcd inherits the square-root decay on any bounded nonzero frequency block. -/
theorem scaled_weighted_fourier_sqrt_le {q r M : ℕ} [NeZero q] (hr : r ∣ q) (w : ℝ → ℝ)
    (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) {L t C D : ℝ} (hL : 0 < L) (ht : t ≠ 0)
    (f : SchwartzMap ℝ ℂ)
    (hf : ∀ x : ℝ, f x = (w (x / L) ^ 2 : ℝ) * Complex.exp ((-(t * Real.log x) : ℝ) * Complex.I))
    (w' : ℝ → ℂ) (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt (fun y ↦ Complex.ofReal (w y ^ 2)) (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc 1 2)) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖Complex.ofReal (w x ^ 2)‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) (U : Finset ℤ) (hU : ∀ k ∈ U, k ≠ 0 ∧ k.natAbs ≤ M) :
    (∑ k ∈ U, ‖(FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / q)‖ * (r.gcd (k : ZMod q).val : ℝ)) ≤
      (L * ((12 * C + D) / Real.sqrt |t|)) * (2 * (M * r.divisors.card) : ℕ) := by
  refine
    signed_weighted_fourier_sum_le hr f U hU
      (mul_nonneg hL.le
        (div_nonneg (add_nonneg (mul_nonneg (by norm_num only) hC) hD) (Real.sqrt_nonneg _)))
      fun k _ ↦ ?_
  exact scaled_phase_fourier_sqrt_le w hz hL ht ((k : ℝ) / q) f hf w' hw hw' hC hD hamp hder

/-- Combine the amplitude estimate at small height differences with square-root
decay at large differences, using max(1, |t|) so that t may also be zero. -/
theorem scaled_phase_fourier_height_le (w : ℝ → ℝ) (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0)
    {L C D : ℝ} (hL : 0 < L) (t ξ : ℝ) (f : SchwartzMap ℝ ℂ)
    (hf : ∀ x : ℝ, f x = (w (x / L) ^ 2 : ℝ) * Complex.exp ((-(t * Real.log x) : ℝ) * Complex.I))
    (w' : ℝ → ℂ) (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt (fun y ↦ Complex.ofReal (w y ^ 2)) (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc 1 2)) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖Complex.ofReal (w x ^ 2)‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    ‖(FourierTransform.fourier f : ℝ → ℂ) ξ‖ ≤ L * ((12 * C + D) / Real.sqrt (max 1 |t|)) := by
  by_cases ht : |t| ≤ 1
  · rw [max_eq_left ht, Real.sqrt_one, div_one, scaled_phase_fourier_integral w hz hL t ξ f hf]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le, Complex.norm_exp,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero, Real.exp_zero,
      mul_one]
    apply mul_le_mul_of_nonneg_left _ hL.le
    have hi :=
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := 2) (C := C) (f := fun y ↦
        Complex.ofReal (w y ^ 2) * Complex.exp ((logFourierPhase t (L * ξ) y : ℂ) * Complex.I))
        (fun y hy ↦ by
          simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
            mul_zero, zero_mul, sub_zero, Real.exp_zero, mul_one]
          have hm := Set.uIoc_subset_uIcc hy
          rw [Set.uIcc_of_le (one_le_two : (1 : ℝ) ≤ 2)] at hm
          exact hamp y hm)
    rw [show (2 : ℝ) - 1 = 1 by ring, abs_one, mul_one] at hi
    exact hi.trans (by linarith only [hC, hD])
  · rw [max_eq_right (le_of_lt (lt_of_not_ge ht))]
    exact
      scaled_phase_fourier_sqrt_le w hz hL (abs_pos.mp (zero_lt_one.trans (lt_of_not_ge ht))) ξ f hf
        w' hw hw' hC hD hamp hder

/-- Frequencies with the same sign as the height difference cannot be
stationary on the cutoff. Their slopes dominate both frequency and height. -/
theorem cgl_logFourier_same_sign_slope {t v y : ℝ} (hy : y ∈ Set.Icc (1 : ℝ) 2) (hsgn : 0 ≤ t * v) :
    |t| / 2 + |2 * Real.pi * v| ≤ |deriv (logFourierPhase t v) y| := by
  have hy₀ := zero_lt_one.trans_le hy.1
  rw [(hasDerivAt_logFourierPhase t v hy₀).deriv, ← neg_add', abs_neg]
  have hp : 0 ≤ 2 * Real.pi := mul_nonneg zero_le_two Real.pi_pos.le
  have ha : |t * y⁻¹ + 2 * Real.pi * v| = |t * y⁻¹| + |2 * Real.pi * v| := by
    apply (abs_add_eq_add_abs_iff _ _).2
    rcases mul_nonneg_iff.mp hsgn with h | h
    · exact Or.inl ⟨mul_nonneg h.1 (inv_nonneg.mpr hy₀.le), mul_nonneg hp h.2⟩
    · exact
        Or.inr
          ⟨mul_nonpos_of_nonpos_of_nonneg h.1 (inv_nonneg.mpr hy₀.le),
            mul_nonpos_of_nonneg_of_nonpos hp h.2⟩
  rw [ha, ← div_eq_mul_inv, abs_div, abs_of_pos hy₀]
  exact add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hy₀ hy.2) le_rfl

/-- On the same-sign frequencies, one integration by parts gives inverse
decay in the sum of the height difference and the Fourier slope. -/
theorem cgl_logFourier_same_sign_le {t v C D : ℝ} (hsgn : 0 ≤ t * v)
    (hpos : 0 < |t| / 2 + |2 * Real.pi * v|) (w w' : ℝ → ℂ)
    (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt w (w' x) x) (hw' : ContinuousOn w' (Set.Icc 1 2))
    (hC : 0 ≤ C) (hamp : ∀ x ∈ Set.Icc 1 2, ‖w x‖ ≤ C) (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    ‖∫ x in (1 : ℝ)..2, w x * Complex.exp ((logFourierPhase t v x : ℂ) * Complex.I)‖ ≤
      (2 * C + D) / (|t| / 2 + |2 * Real.pi * v|) := by
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num only, mul_one] using
    logFourier_far_bound (by norm_num only : (1 : ℝ) ≤ 2) hpos
      (fun _ hx ↦ zero_lt_one.trans_le hx.1) (fun _ hx ↦ cgl_logFourier_same_sign_slope hx hsgn) w
      w' hw hw' hC hamp hder

/-- The scaled Fourier coefficient has inverse-slope decay at nonzero
frequencies of the same sign as the height difference. -/
theorem cgl_scaled_fourier_same_sign_le (w : ℝ → ℝ) (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0)
    {L C D t ξ : ℝ} (hL : 0 < L) (hsgn : 0 ≤ t * ξ) (hξ : ξ ≠ 0) (f : SchwartzMap ℝ ℂ)
    (hf : ∀ x : ℝ, f x = (w (x / L) ^ 2 : ℝ) * Complex.exp ((-(t * Real.log x) : ℝ) * Complex.I))
    (w' : ℝ → ℂ) (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt (fun y ↦ Complex.ofReal (w y ^ 2)) (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc 1 2)) (hC : 0 ≤ C)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖Complex.ofReal (w x ^ 2)‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    ‖(FourierTransform.fourier f : ℝ → ℂ) ξ‖ ≤
      L * ((2 * C + D) / (|t| / 2 + |2 * Real.pi * (L * ξ)|)) := by
  have hs : 0 ≤ t * (L * ξ) := by
    rw [mul_left_comm]
    exact mul_nonneg hL.le hsgn
  have hp : 0 < |t| / 2 + |2 * Real.pi * (L * ξ)| :=
    add_pos_of_nonneg_of_pos (div_nonneg (abs_nonneg _) zero_le_two)
      (abs_pos.mpr (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (mul_ne_zero hL.ne' hξ)))
  rw [scaled_phase_fourier_integral w hz hL t ξ f hf]
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero, Real.exp_zero,
    mul_one]
  exact mul_le_mul_of_nonneg_left (cgl_logFourier_same_sign_le hs hp _ w' hw hw' hC hamp hder) hL.le

/-- At a positive stationary center the rescaled phase has the
frequency-independent profile `t * (z - 1 - log z)`. -/
theorem cgl_phase_at_stationary_scale {t v y z : ℝ} (hy : 0 < y) (hz : 0 < z)
    (hstat : -(2 * Real.pi * v) * y = t) :
    logFourierPhase t v (y * z) = logFourierPhase t v y + t * (z - 1 - Real.log z) := by
  unfold logFourierPhase
  rw [Real.log_mul hy.ne' hz.ne']
  linear_combination (z - 1) * hstat

/-- At opposite nonzero slopes the stationary value separates the frequency
dependence into `t * log |v|` and a term depending only on the height. -/
theorem cgl_phase_stationary_value {t v : ℝ} (h : t * v < 0) :
    let y := -t / (2 * Real.pi * v)
    0 < y ∧
      -(2 * Real.pi * v) * y = t ∧
      logFourierPhase t v y = t * (1 - Real.log |t| + Real.log (2 * Real.pi) + Real.log |v|) := by
  intro y
  have hπ : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have ht : t ≠ 0 := left_ne_zero_of_mul h.ne
  have hv : v ≠ 0 := right_ne_zero_of_mul h.ne
  have hy : 0 < y := by
    rcases mul_neg_iff.mp h with h' | h'
    · exact div_pos_of_neg_of_neg (neg_neg_of_pos h'.1) (mul_neg_of_pos_of_neg hπ h'.2)
    · exact div_pos (neg_pos.mpr h'.1) (mul_pos hπ h'.2)
  have he : -(2 * Real.pi * v) * y = t := by
    dsimp only [y]
    rw [neg_mul, mul_div_cancel₀ _ (mul_ne_zero hπ.ne' hv), neg_neg]
  refine ⟨hy, he, ?_⟩
  have hratio : y = |t| / ((2 * Real.pi) * |v|) := by
    have he' : |y| = |t| / ((2 * Real.pi) * |v|) := by
      dsimp only [y]
      rw [abs_div, abs_neg, abs_mul (2 * Real.pi) v, abs_of_pos hπ]
    rwa [abs_of_pos hy] at he'
  have hl : Real.log y = Real.log |t| - (Real.log (2 * Real.pi) + Real.log |v|) := by
    rw [hratio, Real.log_div (abs_ne_zero.mpr ht) (mul_ne_zero hπ.ne' (abs_ne_zero.mpr hv)),
      Real.log_mul hπ.ne' (abs_ne_zero.mpr hv)]
  unfold logFourierPhase
  rw [hl]
  linear_combination he

/-- Factor the stationary value out of the cutoff integral. The remaining
phase is the universal profile evaluated at the ratio to the stationary center. -/
theorem cgl_stationary_integral_factor {t v : ℝ} (h : t * v < 0) (w : ℝ → ℂ) :
    let y := -t / (2 * Real.pi * v)
    let p := t * (1 - Real.log |t| + Real.log (2 * Real.pi) + Real.log |v|)
    (∫ x in (1 : ℝ)..2, w x * Complex.exp ((logFourierPhase t v x : ℂ) * Complex.I)) =
      Complex.exp ((p : ℂ) * Complex.I) *
        ∫ x in (1 : ℝ)..2,
          w x * Complex.exp (((t * (x / y - 1 - Real.log (x / y)) : ℝ) : ℂ) * Complex.I) := by
  intro y p
  obtain ⟨hy, hs, hp⟩ := cgl_phase_stationary_value h
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (show (1 : ℝ) ≤ 2 by norm_num only)] at hx
  have hx₀ := zero_lt_one.trans_le hx.1
  have he := cgl_phase_at_stationary_scale hy (div_pos hx₀ hy) hs
  rw [mul_div_cancel₀ _ hy.ne', hp] at he
  change logFourierPhase t v x = p + t * (x / y - 1 - Real.log (x / y)) at he
  dsimp only
  rw [he, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

/-- On the half-unit neighborhood of one, the stationary profile has a
quadratic term and a cubic error bounded by twice the cube of the displacement. -/
theorem cgl_stationary_profile_error {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |u - Real.log (1 + u) - u ^ 2 / 2| ≤ 2 * |u| ^ 3 := by
  have h :=
    Real.abs_log_sub_add_sum_range_le (x := -u)
      (by
        rw [abs_neg]; exact hu.trans_lt (by norm_num only))
      2
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    zero_add, one_add_one_eq_two, pow_one, div_one, neg_sq, sub_neg_eq_add, abs_neg] at h
  have he : u - Real.log (1 + u) - u ^ 2 / 2 = -(-u + u ^ 2 / 2 + Real.log (1 + u)) := by ring
  rw [he, abs_neg]
  refine h.trans ?_
  have hp : 0 < 1 - |u| := by linarith only [hu]
  apply (div_le_iff₀ hp).2
  have hden : 1 ≤ 2 * (1 - |u|) := by linarith only [hu]
  calc
    _ = |u| ^ 3 * 1 := by rw [mul_one]
    _ ≤ |u| ^ 3 * (2 * (1 - |u|)) := mul_le_mul_of_nonneg_left hden (pow_nonneg (abs_nonneg _) _)
    _ = _ := by ring

/-- Replace the centered exponential by its quadratic oscillation with
pointwise error at most twice the cubic displacement times the height. -/
theorem cgl_stationary_exp_error (t : ℝ) {u : ℝ} (hu : |u| ≤ 1 / 2) :
    ‖Complex.exp (Complex.I * (t * (u - Real.log (1 + u)) : ℝ)) -
          Complex.exp (Complex.I * (t * (u ^ 2 / 2) : ℝ))‖ ≤
      2 * |t| * |u| ^ 3 := by
  let a := t * (u - Real.log (1 + u))
  let b := t * (u ^ 2 / 2)
  have he :
    Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, Complex.ofReal_sub, ← mul_add, mul_one]
    congr 2
    ring
  change ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ _
  rw [he, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
    zero_mul, one_mul, sub_zero, Real.exp_zero, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)).trans ?_
  rw [Real.norm_eq_abs,
    show a - b = t * (u - Real.log (1 + u) - u ^ 2 / 2) by
      dsimp only [a, b]; ring,
    abs_mul]
  calc
    _ ≤ |t| * (2 * |u| ^ 3) :=
      mul_le_mul_of_nonneg_left (cgl_stationary_profile_error hu) (abs_nonneg _)
    _ = _ := by ring

/-- Integrate the quadratic approximation on a centered interval with bounded
amplitude. The error is proportional to the fourth power of its radius. -/
theorem cgl_stationary_integral_error (t : ℝ) {δ C : ℝ} (hδ : 0 ≤ δ) (hδ₂ : δ ≤ 1 / 2) (hC : 0 ≤ C)
    (w : ℝ → ℂ) (hw : Continuous w) (hamp : ∀ u ∈ Set.Icc (-δ) δ, ‖w u‖ ≤ C) :
    let a (u : ℝ) := w u * Complex.exp (Complex.I * (t * (u - Real.log (1 + u)) : ℝ))
    let b (u : ℝ) := w u * Complex.exp (Complex.I * (t * (u ^ 2 / 2) : ℝ))
    ‖(∫ u in (-δ)..δ, a u) - (∫ u in (-δ)..δ, b u)‖ ≤ 4 * C * |t| * δ ^ 4 := by
  intro a b
  have hab : -δ ≤ δ := neg_le_self hδ
  have hlog : ContinuousOn (fun u : ℝ ↦ Real.log (1 + u)) (Set.uIcc (-δ) δ) :=
    (continuous_const.add continuous_id).continuousOn.log
      (fun u hu ↦ by
        rw [Set.uIcc_of_le hab] at hu
        have h := hu.1
        change (1 : ℝ) + u ≠ 0
        linarith only [h, hδ₂])
  have ha : ContinuousOn a (Set.uIcc (-δ) δ) :=
    hw.continuousOn.mul
      (Complex.continuous_exp.continuousOn.comp
        (continuous_const.continuousOn.mul
          (Complex.continuous_ofReal.continuousOn.comp
            (continuous_const.continuousOn.mul (continuous_id.continuousOn.sub hlog))
            (Set.mapsTo_univ _ _)))
        (Set.mapsTo_univ _ _))
  have hb : Continuous b :=
    hw.mul
      (Complex.continuous_exp.comp
        (continuous_const.mul
          (Complex.continuous_ofReal.comp
            (continuous_const.mul ((continuous_id.pow 2).div_const 2)))))
  rw [← intervalIntegral.integral_sub ha.intervalIntegrable (hb.intervalIntegrable (-δ) δ)]
  have hbound (u : ℝ) (hu : u ∈ Set.uIoc (-δ) δ) : ‖a u - b u‖ ≤ C * (2 * |t| * δ ^ 3) := by
    have hu' := Set.uIoc_subset_uIcc hu
    rw [Set.uIcc_of_le hab] at hu'
    have huδ : |u| ≤ δ := abs_le.mpr hu'
    dsimp only [a, b]
    rw [← mul_sub, norm_mul]
    refine
      mul_le_mul (hamp u hu') ((cgl_stationary_exp_error t (huδ.trans hδ₂)).trans ?_)
        (norm_nonneg _) hC
    exact
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) huδ 3)
        (mul_nonneg zero_le_two (abs_nonneg _))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans_eq ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  ring

/-- On a cutoff subinterval at distance at least `δ` from the stationary
point, integration by parts bounds the integral by the inverse minimum slope. -/
theorem cgl_stationary_outer_le {t v y a b δ C D : ℝ} (hy : y ∈ Set.Icc (1 : ℝ) 2)
    (hs : deriv (logFourierPhase t v) y = 0) (ht : t ≠ 0) (hab : a ≤ b) (ha : 1 ≤ a) (hb : b ≤ 2)
    (hδ : 0 < δ) (hgap : ∀ x ∈ Set.Icc a b, δ ≤ |x - y|) (w w' : ℝ → ℂ)
    (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt w (w' x) x) (hw' : ContinuousOn w' (Set.Icc 1 2))
    (hC : 0 ≤ C) (hamp : ∀ x ∈ Set.Icc 1 2, ‖w x‖ ≤ C) (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    ‖∫ x in a..b, w x * Complex.exp ((logFourierPhase t v x : ℂ) * Complex.I)‖ ≤
      (2 * C + D * (b - a)) / (|t| * δ / 4) := by
  have hsub : Set.Icc a b ⊆ Set.Icc (1 : ℝ) 2 := fun _ hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩
  have hgrad (x : ℝ) (hx : x ∈ Set.Icc a b) : |t| * δ / 4 ≤ |deriv (logFourierPhase t v) x| := by
    have h := logFourier_slope_separation t v hy (hsub hx)
    rw [hs, sub_zero] at h
    exact
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hgap x hx) (abs_nonneg _))
            (by norm_num only)).trans
        h
  exact
    logFourier_far_bound hab (div_pos (mul_pos (abs_pos.mpr ht) hδ) (by norm_num only))
      (fun _ hx ↦ zero_lt_one.trans_le (hsub hx).1) hgrad w w' (fun x hx ↦ hw x (hsub hx))
      (hw'.mono hsub) hC (fun x hx ↦ hamp x (hsub hx)) (fun x hx ↦ hder x (hsub hx))

/-- Restrict a cutoff integral to the interval of radius `δ` about an
interior stationary point. The two omitted intervals are bounded together. -/
theorem cgl_stationary_neighborhood_le {t v y δ C D : ℝ} (h₁ : 1 ≤ y - δ) (h₂ : y + δ ≤ 2)
    (hδ : 0 < δ) (hs : deriv (logFourierPhase t v) y = 0) (ht : t ≠ 0) (w w' : ℝ → ℂ)
    (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt w (w' x) x) (hw' : ContinuousOn w' (Set.Icc 1 2))
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hamp : ∀ x ∈ Set.Icc 1 2, ‖w x‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    let F (x : ℝ) := w x * Complex.exp ((logFourierPhase t v x : ℂ) * Complex.I)
    ‖(∫ x in (1 : ℝ)..2, F x) - (∫ x in (y - δ)..(y + δ), F x)‖ ≤ (4 * C + D) / (|t| * δ / 4) := by
  intro F
  have hy : y ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith only [h₁, hδ], by linarith only [h₂, hδ]⟩
  have hl :=
    cgl_stationary_outer_le hy hs ht h₁ le_rfl (by linarith only [h₂, hδ]) hδ
      (fun x hx ↦ le_trans (by linarith only [hx.2] : δ ≤ -(x - y)) (neg_le_abs _)) w w' hw hw' hC
      hamp hder
  have hr :=
    cgl_stationary_outer_le hy hs ht h₂ (by linarith only [h₁, hδ]) le_rfl hδ
      (fun x hx ↦ le_trans (by linarith only [hx.1] : δ ≤ x - y) (le_abs_self _)) w w' hw hw' hC
      hamp hder
  have hc : ContinuousOn F (Set.Icc 1 2) := by
    refine (fun x hx ↦ ?_)
    have hx₀ : 0 < x := zero_lt_one.trans_le hx.1
    apply ContinuousAt.continuousWithinAt
    exact (hw x hx).continuousAt.mul (hasDerivAt_logFourierExp t v hx₀).continuousAt
  have hi {a b : ℝ} (hab : a ≤ b) (ha : 1 ≤ a) (hb : b ≤ 2) :
    IntervalIntegrable F MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hc.mono (fun _ hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩)
  have hm : y - δ ≤ y + δ := by linarith only [hδ]
  have hleft := hi h₁ le_rfl (hm.trans h₂)
  have hmid := hi hm h₁ h₂
  have hright := hi h₂ (h₁.trans hm) le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals (hleft.trans hmid) hright, ←
    intervalIntegral.integral_add_adjacent_intervals hleft hmid, add_right_comm,
    add_sub_cancel_right]
  refine (norm_add_le _ _).trans ((add_le_add hl hr).trans ?_)
  rw [← add_div]
  apply
    div_le_div_of_nonneg_right _ (div_nonneg (mul_nonneg (abs_nonneg t) hδ.le) (by norm_num only))
  have hlen : y - δ - 1 + (2 - (y + δ)) ≤ 1 := by linarith only [hδ]
  nlinarith only [mul_le_mul_of_nonneg_left hlen hD]

/-- Combine the quadratic approximation near an interior stationary point
with the inverse-slope bounds for the two outer intervals. -/
theorem cgl_stationary_quadratic_le {t v δ C D : ℝ} (h : t * v < 0) (hδ : 0 < δ) (hδ₂ : δ ≤ 1 / 2)
    (w w' : ℝ → ℂ) (hc : Continuous w) (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt w (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc 1 2)) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖w x‖ ≤ C) (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    let y := -t / (2 * Real.pi * v)
    let p := logFourierPhase t v y
    1 ≤ y - y * δ →
      y + y * δ ≤ 2 →
      ‖(∫ x in (1 : ℝ)..2, w x * Complex.exp ((logFourierPhase t v x : ℂ) * Complex.I)) -
            (y : ℂ) * Complex.exp ((p : ℂ) * Complex.I) *
              (∫ u in (-δ)..δ, w (y + y * u) * Complex.exp (Complex.I * (t * (u ^ 2 / 2) : ℝ)))‖ ≤
        (4 * C + D) / (|t| * (y * δ) / 4) + y * (4 * C * |t| * δ ^ 4) := by
  intro y p h₁ h₂
  obtain ⟨hy, hsy, _⟩ := cgl_phase_stationary_value h
  change 0 < y at hy
  change -(2 * Real.pi * v) * y = t at hsy
  have hs : deriv (logFourierPhase t v) y = 0 := by
    rw [(hasDerivAt_logFourierPhase t v hy).deriv, ← hsy]
    rw [neg_mul, neg_mul, neg_neg, mul_assoc, mul_inv_cancel₀ hy.ne', mul_one, sub_self]
  have ho :=
    cgl_stationary_neighborhood_le h₁ h₂ (mul_pos hy hδ) hs (left_ne_zero_of_mul h.ne) w w' hw hw'
      hC hD hamp hder
  let W (u : ℝ) := w (y + y * u)
  have hW : ∀ u ∈ Set.Icc (-δ) δ, ‖W u‖ ≤ C := by
    intro u hu
    exact
      hamp _
        ⟨by
          have hp := mul_le_mul_of_nonneg_left hu.1 hy.le
          linarith only [hp, h₁], by
          have hp := mul_le_mul_of_nonneg_left hu.2 hy.le
          linarith only [hp, h₂]⟩
  have hn :=
    cgl_stationary_integral_error t hδ.le hδ₂ hC W
      (hc.comp (continuous_const.add (continuous_const.mul continuous_id))) hW
  let F (x : ℝ) := w x * Complex.exp ((logFourierPhase t v x : ℂ) * Complex.I)
  let a (u : ℝ) := W u * Complex.exp (Complex.I * (t * (u - Real.log (1 + u)) : ℝ))
  have he :
    (∫ x in (y - y * δ)..(y + y * δ), F x) =
      (y : ℂ) * Complex.exp ((p : ℂ) * Complex.I) * ∫ u in (-δ)..δ, a u := by
    conv_lhs =>
      rw [show y - y * δ = y + y * (-δ) by ring, ← intervalIntegral.smul_integral_comp_add_mul,
        Complex.real_smul]
    rw [mul_assoc]
    apply congrArg (fun z : ℂ ↦ (y : ℂ) * z)
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le (neg_le_self hδ.le)] at hu
    have hu₀ : 0 < 1 + u := by linarith only [hu.1, hδ₂]
    have hphase := cgl_phase_at_stationary_scale hy hu₀ hsy
    rw [show y * (1 + u) = y + y * u by ring, show 1 + u - 1 = u by ring] at hphase
    change logFourierPhase t v (y + y * u) = p + t * (u - Real.log (1 + u)) at hphase
    dsimp only [F, a, W]
    rw [hphase, Complex.ofReal_add, add_mul, Complex.exp_add, mul_left_comm,
      mul_comm (↑(t * (u - Real.log (1 + u))) : ℂ) Complex.I]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ x in (y - y * δ)..(y + y * δ), F x) _).trans ?_
  apply add_le_add ho
  rw [he, ← mul_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le,
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero,
    Real.exp_zero, mul_one]
  exact mul_le_mul_of_nonneg_left hn hy.le

/-- Freeze the amplitude of the centered quadratic oscillation at the
stationary point. The error is quadratic in the relative radius. -/
theorem cgl_quadratic_amplitude_error {t y δ D : ℝ} (hy : 0 < y) (hδ : 0 ≤ δ) (h₁ : 1 ≤ y - y * δ)
    (h₂ : y + y * δ ≤ 2) (hD : 0 ≤ D) (w w' : ℝ → ℂ) (hc : Continuous w)
    (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt w (w' x) x) (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    let e (u : ℝ) := Complex.exp (Complex.I * (t * (u ^ 2 / 2) : ℝ))
    ‖(∫ u in (-δ)..δ, w (y + y * u) * e u) - w y * (∫ u in (-δ)..δ, e u)‖ ≤ 2 * D * y * δ ^ 2 := by
  intro e
  have hab : -δ ≤ δ := neg_le_self hδ
  have hyδ : 0 ≤ y * δ := mul_nonneg hy.le hδ
  have hyI : y ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith only [h₁, hyδ], by linarith only [h₂, hyδ]⟩
  have he : Continuous e :=
    Complex.continuous_exp.comp
      (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul ((continuous_id.pow 2).div_const 2))))
  have ha : Continuous (fun u ↦ w (y + y * u) * e u) :=
    (hc.comp (continuous_const.add (continuous_const.mul continuous_id))).mul he
  have hb : Continuous (fun u ↦ w y * e u) := continuous_const.mul he
  rw [← intervalIntegral.integral_const_mul, ←
    intervalIntegral.integral_sub (ha.intervalIntegrable (-δ) δ) (hb.intervalIntegrable (-δ) δ)]
  have hpoint (u : ℝ) (hu : u ∈ Set.uIoc (-δ) δ) :
    ‖w (y + y * u) * e u - w y * e u‖ ≤ D * (y * δ) := by
    have hu' := Set.uIoc_subset_uIcc hu
    rw [Set.uIcc_of_le hab] at hu'
    have hx : y + y * u ∈ Set.Icc (1 : ℝ) 2 :=
      ⟨by
        have h := mul_le_mul_of_nonneg_left hu'.1 hy.le
        linarith only [h, h₁], by
        have h := mul_le_mul_of_nonneg_left hu'.2 hy.le
        linarith only [h, h₂]⟩
    have h :=
      (convex_Icc (1 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx ↦ (hw x hx).hasDerivWithinAt) hder hyI hx
    rw [← sub_mul, norm_mul]
    have hen : ‖e u‖ = 1 := by
      simp only [e, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.ofReal_im, zero_mul,
        mul_zero, sub_zero, Real.exp_zero]
    rw [hen, mul_one]
    refine h.trans ?_
    rw [add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_of_pos hy]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_le.mpr hu') hy.le) hD
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hpoint).trans_eq ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  ring

/-- Approximate the cutoff integral by the stationary phase times the
amplitude at the stationary center and a truncated Fresnel integral. -/
theorem cgl_stationary_fresnel_le {t v δ C D : ℝ} (h : t * v < 0) (hδ : 0 < δ) (hδ₂ : δ ≤ 1 / 2)
    (w w' : ℝ → ℂ) (hc : Continuous w) (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt w (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc 1 2)) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖w x‖ ≤ C) (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    let y := -t / (2 * Real.pi * v)
    let p := logFourierPhase t v y
    1 ≤ y - y * δ →
      y + y * δ ≤ 2 →
      ‖(∫ x in (1 : ℝ)..2, w x * Complex.exp ((logFourierPhase t v x : ℂ) * Complex.I)) -
            (y : ℂ) * Complex.exp ((p : ℂ) * Complex.I) *
              (w y * ∫ u in (-δ)..δ, Complex.exp (Complex.I * (t * (u ^ 2 / 2) : ℝ)))‖ ≤
        (4 * C + D) / (|t| * (y * δ) / 4) + y * (4 * C * |t| * δ ^ 4) +
          y * (2 * D * y * δ ^ 2) := by
  intro y p h₁ h₂
  have hy : 0 < y := (cgl_phase_stationary_value h).1
  let e (u : ℝ) := Complex.exp (Complex.I * (t * (u ^ 2 / 2) : ℝ))
  let K : ℂ := (y : ℂ) * Complex.exp ((p : ℂ) * Complex.I)
  have hq := cgl_stationary_quadratic_le h hδ hδ₂ w w' hc hw hw' hC hD hamp hder h₁ h₂
  have hf := cgl_quadratic_amplitude_error (t := t) hy hδ.le h₁ h₂ hD w w' hc hw hder
  refine (norm_sub_le_norm_sub_add_norm_sub _ (K * ∫ u in (-δ)..δ, w (y + y * u) * e u) _).trans ?_
  apply add_le_add hq
  change ‖K * _ - K * _‖ ≤ _
  rw [← mul_sub, norm_mul]
  have hK : ‖K‖ = y := by
    simp only [K, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le, Complex.norm_exp,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero, Real.exp_zero,
      mul_one]
  rw [hK]
  exact mul_le_mul_of_nonneg_left hf hy.le

/-- The quadratic phase has derivative `i t x` times the oscillation. -/
private theorem cgl_hasDerivAt_quadratic_exp (t x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * (t * (u ^ 2 / 2) : ℝ)))
      (Complex.exp (Complex.I * (t * (x ^ 2 / 2) : ℝ)) * (Complex.I * ((t * x : ℝ) : ℂ))) x := by
  have h := (((hasDerivAt_pow 2 x).div_const 2).const_mul t).ofReal_comp.const_mul Complex.I
  convert (Complex.hasDerivAt_exp _).comp x h using 1 <;>
    norm_num only [Function.comp_def, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_div_cancel_left₀,
      two_ne_zero]

/-- Differentiate the complex quadratic exponential, including damping. -/
private theorem cgl_hasDerivAt_complex_quad (z : ℂ) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (z * (u ^ 2 / 2 : ℝ)))
      (Complex.exp (z * (x ^ 2 / 2 : ℝ)) * (z * (x : ℂ))) x := by
  have h := ((hasDerivAt_pow 2 x).div_const 2).ofReal_comp.const_mul z
  convert (Complex.hasDerivAt_exp _).comp x h using 1 <;>
    norm_num only [Function.comp_def, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_div_cancel_left₀,
      two_ne_zero]

/-- A nonpositive real part gives a uniform tail bound for the quadratic exponential. -/
theorem cgl_quadratic_tail_le {z : ℂ} {a b : ℝ} (hz : z ≠ 0) (hzr : z.re ≤ 0) (ha : 0 < a)
    (hab : a ≤ b) : ‖∫ x in a..b, Complex.exp (z * (x ^ 2 / 2 : ℝ))‖ ≤ 2 * ‖z‖⁻¹ * a⁻¹ := by
  let e (x : ℝ) := Complex.exp (z * (x ^ 2 / 2 : ℝ))
  let c := z⁻¹
  let z₀ (x : ℝ) := c * (x⁻¹ : ℝ)
  let g (x : ℝ) := c * ((x ^ 2)⁻¹ : ℝ) * e x
  have hx (x : ℝ) (hx : x ∈ Set.uIcc a b) : 0 < x := by
    rw [Set.uIcc_of_le hab] at hx
    exact ha.trans_le hx.1
  have he : Continuous e :=
    continuous_iff_continuousAt.mpr fun x ↦ (cgl_hasDerivAt_complex_quad z x).continuousAt
  have hg : ContinuousOn g (Set.uIcc a b) :=
    (continuous_const.continuousOn.mul
          (Complex.continuous_ofReal.continuousOn.comp
            ((continuous_id.pow 2).continuousOn.inv₀ (fun x h ↦ pow_ne_zero _ (hx x h).ne'))
            (Set.mapsTo_univ _ _))).mul
      he.continuousOn
  have hd (x : ℝ) (h : x ∈ Set.uIcc a b) : HasDerivAt (fun y ↦ z₀ y * e y) (e x - g x) x := by
    have hinv := (hasDerivAt_inv (hx x h).ne').ofReal_comp.const_mul c
    convert hinv.mul (cgl_hasDerivAt_complex_quad z x) using 1
    dsimp only [z₀, e, g, c]
    push_cast
    have hx' := Complex.ofReal_ne_zero.mpr (hx x h).ne'
    conv_rhs =>
      rhs
      rw [mul_comm _ (z * (x : ℂ)), ← mul_assoc, mul_mul_mul_comm, inv_mul_cancel₀ hz,
        inv_mul_cancel₀ hx']
    ring
  have hi :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((he.intervalIntegrable a b).sub hg.intervalIntegrable)
  rw [intervalIntegral.integral_sub (he.intervalIntegrable a b) hg.intervalIntegrable] at hi
  have hsum : (∫ x in a..b, e x) = z₀ b * e b - z₀ a * e a + ∫ x in a..b, g x := eq_add_of_sub_eq hi
  have hnorm (x : ℝ) : ‖e x‖ ≤ 1 := by
    rw [show e x = Complex.exp (z * (x ^ 2 / 2 : ℝ)) from rfl, Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← Real.exp_zero]
    exact
      Real.exp_le_exp.mpr
        (mul_nonpos_of_nonpos_of_nonneg hzr (div_nonneg (sq_nonneg _) zero_le_two))
  have hc : ‖c‖ = ‖z‖⁻¹ := norm_inv _
  have hends (x : ℝ) (hp : 0 < x) : ‖z₀ x * e x‖ ≤ ‖z‖⁻¹ * x⁻¹ := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (hnorm x) (norm_nonneg _)).trans_eq ?_
    dsimp only [z₀]
    rw [mul_one, norm_mul, hc, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  have hg' : (∫ x in a..b, ‖g x‖) ≤ ‖z‖⁻¹ * (a⁻¹ - b⁻¹) := by
    let k (x : ℝ) := ‖z‖⁻¹ * (x ^ 2)⁻¹
    have hki : ContinuousOn k (Set.uIcc a b) :=
      continuous_const.continuousOn.mul
        ((continuous_id.pow 2).continuousOn.inv₀ (fun x h ↦ pow_ne_zero _ (hx x h).ne'))
    have hgi (x : ℝ) (h : x ∈ Set.Icc a b) : ‖g x‖ ≤ k x := by
      dsimp only [g, k]
      rw [norm_mul, norm_mul, hc, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
      exact
        (mul_le_mul_of_nonneg_left (hnorm x)
              (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr (sq_nonneg _)))).trans_eq
          (mul_one _)
    refine
      (intervalIntegral.integral_mono_on hab hg.norm.intervalIntegrable hki.intervalIntegrable
            hgi).trans_eq
        ?_
    rw [show (∫ x in a..b, k x) = ∫ x in a..b, ‖z‖⁻¹ * (x ^ 2)⁻¹ from rfl,
      intervalIntegral.integral_const_mul]
    apply congrArg (fun v : ℝ ↦ ‖z‖⁻¹ * v)
    have h' :=
      integral_zpow (a := a) (b := b) (n := -2) (Or.inr ⟨by decide, fun h ↦ (lt_irrefl 0) (hx 0 h)⟩)
    norm_num only [Int.reduceNeg, Int.reduceAdd, Int.cast_neg, Int.cast_ofNat, zpow_neg,
      zpow_natCast, Nat.cast_ofNat, zpow_one, pow_one] at h'
    convert h' using 1
    · apply intervalIntegral.integral_congr
      intro x _
      norm_num only [zpow_ofNat]
    · ring
  change ‖∫ x in a..b, e x‖ ≤ _
  rw [hsum]
  refine
    (norm_add_le _ _).trans
      ((add_le_add (norm_sub_le _ _) (intervalIntegral.norm_integral_le_integral_norm hab)).trans
        ?_)
  refine (add_le_add (add_le_add (hends b (ha.trans_le hab)) (hends a ha)) hg').trans ?_
  linarith only

/-- For imaginary quadratic coefficient the general tail bound depends
only on the absolute height. -/
theorem cgl_fresnel_tail_le {t a b : ℝ} (ht : t ≠ 0) (ha : 0 < a) (hab : a ≤ b) :
    ‖∫ x in a..b, Complex.exp (Complex.I * (t * (x ^ 2 / 2) : ℝ))‖ ≤ 2 * |t|⁻¹ * a⁻¹ := by
  have h :=
    cgl_quadratic_tail_le (z := Complex.I * (t : ℂ))
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht))
      (by
        simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
          le_refl])
      ha hab
  simpa only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.ofReal_mul, mul_assoc] using h

/-- The one-sided improper Fresnel integral converges. Its difference
from the integral truncated at a positive endpoint satisfies the same tail bound. -/
theorem exists_cgl_fresnel_limit {t : ℝ} (ht : t ≠ 0) :
    let e (x : ℝ) := Complex.exp (Complex.I * (t * (x ^ 2 / 2) : ℝ))
    ∃ I : ℂ,
      Filter.Tendsto (fun b : ℝ ↦ ∫ x in (0 : ℝ)..b, e x) Filter.atTop (nhds I) ∧
        ∀ a > 0, ‖I - ∫ x in (0 : ℝ)..a, e x‖ ≤ 2 * |t|⁻¹ * a⁻¹ := by
  intro e
  let F (b : ℝ) := ∫ x in (0 : ℝ)..b, e x
  have he : Continuous e :=
    continuous_iff_continuousAt.mpr fun x ↦ (cgl_hasDerivAt_quadratic_exp t x).continuousAt
  have htail {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : ‖F b - F a‖ ≤ 2 * |t|⁻¹ * a⁻¹ := by
    have heq :=
      intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (he.intervalIntegrable 0 a) (he.intervalIntegrable a b)
    change F a + (∫ x in a..b, e x) = F b at heq
    rw [← heq, add_sub_cancel_left]
    exact cgl_fresnel_tail_le ht ha hab
  have hc : Cauchy (Filter.map F Filter.atTop) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
    intro ε hε
    have hsmall : Filter.Tendsto (fun a : ℝ ↦ 2 * |t|⁻¹ * a⁻¹) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (2 * |t|⁻¹)
    obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hsmall).2 ε hε)
    let B := max 1 A
    refine ⟨F '' Set.Ici B, ?_, ?_⟩
    · exact Filter.mem_map.mpr ((Filter.eventually_ge_atTop B).mono fun x hx ↦ ⟨x, hx, rfl⟩)
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      have ha₀ := zero_lt_one.trans_le ((le_max_left 1 A).trans ha)
      have hb₀ := zero_lt_one.trans_le ((le_max_left 1 A).trans hb)
      cases le_total a b with
      | inl hab =>
        rw [dist_comm, dist_eq_norm]
        exact (htail ha₀ hab).trans_lt (hA a ((le_max_right 1 A).trans ha))
      | inr hba =>
        rw [dist_eq_norm]
        exact (htail hb₀ hba).trans_lt (hA b ((le_max_right 1 A).trans hb))
  obtain ⟨I, hI⟩ := CompleteSpace.complete hc
  refine ⟨I, hI, fun a ha ↦ ?_⟩
  have hl : Filter.Tendsto (fun b ↦ ‖F b - F a‖) Filter.atTop (nhds ‖I - F a‖) :=
    ((show Filter.Tendsto F Filter.atTop (nhds I) from hI).sub tendsto_const_nhds).norm
  exact le_of_tendsto hl ((Filter.eventually_ge_atTop a).mono fun _ hab ↦ htail ha hab)

/-- The symmetric Fresnel limit has truncation error at most twice the
one-sided error, by evenness of the quadratic oscillation. -/
theorem exists_cgl_fresnel_symmetric_limit {t : ℝ} (ht : t ≠ 0) :
    let e (x : ℝ) := Complex.exp (Complex.I * (t * (x ^ 2 / 2) : ℝ))
    ∃ I : ℂ,
      Filter.Tendsto (fun b : ℝ ↦ ∫ x in (-b)..b, e x) Filter.atTop (nhds I) ∧
        ∀ a > 0, ‖I - ∫ x in (-a)..a, e x‖ ≤ 4 * |t|⁻¹ * a⁻¹ := by
  intro e
  obtain ⟨I, hI, htI⟩ := exists_cgl_fresnel_limit ht
  have he : Continuous e :=
    continuous_iff_continuousAt.mpr fun x ↦ (cgl_hasDerivAt_quadratic_exp t x).continuousAt
  have hs (b : ℝ) : (∫ x in (-b)..b, e x) = (2 : ℂ) * (∫ x in (0 : ℝ)..b, e x) := by
    have hn := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := b) e
    simp only [e, neg_sq, neg_zero] at hn
    rw [←
      intervalIntegral.integral_add_adjacent_intervals (he.intervalIntegrable (-b) 0)
        (he.intervalIntegrable 0 b)]
    rw [← hn, two_mul]
  refine ⟨2 * I, ?_, ?_⟩
  · simpa only [hs] using hI.const_mul (2 : ℂ)
  · intro a ha
    rw [hs, ← mul_sub, norm_mul, Complex.norm_ofNat]
    calc
      _ ≤ 2 * (2 * |t|⁻¹ * a⁻¹) := mul_le_mul_of_nonneg_left (htI a ha) zero_le_two
      _ = _ := by ring

/-- For a strictly damped quadratic exponential, its one-sided Gaussian
value differs from the truncated integral by the uniform quadratic tail. -/
theorem cgl_damped_gaussian_tail_le {z : ℂ} (hz : z.re < 0) {a : ℝ} (ha : 0 < a) :
    ‖((Real.pi : ℂ) / (-z / 2)) ^ (1 / 2 : ℂ) / 2 -
          ∫ x in (0 : ℝ)..a, Complex.exp (z * (x ^ 2 / 2 : ℝ))‖ ≤
      2 * ‖z‖⁻¹ * a⁻¹ := by
  let e (x : ℝ) := Complex.exp (z * (x ^ 2 / 2 : ℝ))
  have hb : 0 < (-z / 2).re := by
    rw [← Complex.ofReal_ofNat 2, Complex.div_ofReal_re, Complex.neg_re]
    linarith only [hz]
  have he (x : ℝ) : Complex.exp (-(-z / 2) * (x : ℂ) ^ 2) = e x := by
    dsimp only [e]
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
    congr 1
    ring
  have hInt : MeasureTheory.Integrable e MeasureTheory.volume := by
    simpa only [he] using integrable_cexp_neg_mul_sq hb
  have hValue : (∫ x in Set.Ioi (0 : ℝ), e x) = ((Real.pi : ℂ) / (-z / 2)) ^ (1 / 2 : ℂ) / 2 := by
    simpa only [he] using integral_gaussian_complex_Ioi hb
  have hlim :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hInt.integrableOn
      (Filter.tendsto_id : Filter.Tendsto (fun b : ℝ ↦ b) Filter.atTop Filter.atTop)
  rw [hValue] at hlim
  refine le_of_tendsto (hlim.sub tendsto_const_nhds).norm ?_
  filter_upwards [Filter.eventually_ge_atTop a] with b hab
  have hadd :=
    intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := a) (c := b)
      hInt.intervalIntegrable hInt.intervalIntegrable
  change ‖(∫ x in (0 : ℝ)..b, e x) - ∫ x in (0 : ℝ)..a, e x‖ ≤ _
  rw [← hadd, add_sub_cancel_left]
  exact cgl_quadratic_tail_le (fun h ↦ hz.ne (congrArg Complex.re h)) hz.le ha hab

/-- The damped Gaussian truncation bound is independent of the positive
damping parameter when the imaginary coefficient is fixed and nonzero. -/
theorem cgl_fresnel_damping_tail_le {t ε a : ℝ} (ht : t ≠ 0) (hε : 0 < ε) (ha : 0 < a) :
    let z := Complex.I * (t : ℂ) - (ε : ℂ)
    ‖((Real.pi : ℂ) / (-z / 2)) ^ (1 / 2 : ℂ) / 2 -
          ∫ x in (0 : ℝ)..a, Complex.exp (z * (x ^ 2 / 2 : ℝ))‖ ≤
      2 * |t|⁻¹ * a⁻¹ := by
  intro z
  have hzr : z.re < 0 := by
    simpa only [z, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, zero_sub, neg_lt_zero] using hε
  have hzi : z.im = t := by
    simp only [z, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, sub_zero]
  have hn := Complex.abs_im_le_norm z
  rw [hzi] at hn
  exact
    (cgl_damped_gaussian_tail_le hzr ha).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (inv_anti₀ (abs_pos.mpr ht) hn) zero_le_two)
        (inv_nonneg.mpr ha.le))

/-- The complex Gaussian formula extends continuously across any nonzero
purely imaginary quadratic coefficient. -/
private theorem cgl_gaussian_value_continuousAt {z : ℂ} (hz : z.im ≠ 0) :
    ContinuousAt (fun w : ℂ ↦ ((Real.pi : ℂ) / (-w / 2)) ^ (1 / 2 : ℂ) / 2) z := by
  let b (w : ℂ) := -w / 2
  have hbim : (b z).im ≠ 0 := by
    dsimp only [b]
    rw [← Complex.ofReal_ofNat 2, Complex.div_ofReal_im, Complex.neg_im]
    exact div_ne_zero (neg_ne_zero.mpr hz) two_ne_zero
  have hb₀ : b z ≠ 0 := fun h ↦ hbim (by rw [h, Complex.zero_im])
  have hslit : (Real.pi : ℂ) / b z ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    rw [Complex.div_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, zero_div, zero_sub]
    exact
      neg_ne_zero.mpr
        (div_ne_zero (mul_ne_zero Real.pi_ne_zero hbim) (fun h ↦ hb₀ (Complex.normSq_eq_zero.mp h)))
  have hb : Continuous b := (continuous_id (X := ℂ)).neg.div_const (2 : ℂ)
  let f (w : ℂ) := (Real.pi : ℂ) / b w
  have hf : ContinuousAt f z :=
    ContinuousAt.div (f := fun _ : ℂ ↦ (Real.pi : ℂ)) (g := b) continuousAt_const
      (hb.continuousAt (x := z)) hb₀
  have hg : ContinuousAt (fun w : ℂ ↦ (f w) ^ (1 / 2 : ℂ)) z :=
    (continuousAt_cpow_const (b := (1 / 2 : ℂ)) hslit).tendsto.comp hf.tendsto
  change ContinuousAt (fun w : ℂ ↦ (f w) ^ (1 / 2 : ℂ) / 2) z
  exact hg.div_const (2 : ℂ)

/-- The one-sided Fresnel limit is the boundary value of the complex
Gaussian integral as positive damping tends to zero. -/
theorem cgl_fresnel_limit_value {t : ℝ} (ht : t ≠ 0) :
    let G := ((Real.pi : ℂ) / (-(Complex.I * (t : ℂ)) / 2)) ^ (1 / 2 : ℂ) / 2
    Filter.Tendsto (fun b : ℝ ↦ ∫ x in (0 : ℝ)..b, Complex.exp (Complex.I * (t * (x ^ 2 / 2) : ℝ)))
      Filter.atTop (nhds G) := by
  intro G
  let z (ε : ℝ) := Complex.I * (t : ℂ) - (ε : ℂ)
  let H (ε : ℝ) := ((Real.pi : ℂ) / (-z ε / 2)) ^ (1 / 2 : ℂ) / 2
  let F (a ε : ℝ) := ∫ x in (0 : ℝ)..a, Complex.exp (z ε * (x ^ 2 / 2 : ℝ))
  have hz : Continuous z := continuous_const.sub Complex.continuous_ofReal
  have hz₀ : z 0 = Complex.I * (t : ℂ) := by simp only [z, Complex.ofReal_zero, sub_zero]
  have hzi : (z 0).im ≠ 0 := by
    rw [hz₀, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.ofReal_re,
      zero_mul, one_mul, zero_add]
    exact ht
  have hH : ContinuousAt H 0 :=
    (cgl_gaussian_value_continuousAt hzi).comp (hz.continuousAt (x := 0))
  have hF (a : ℝ) : Continuous (F a) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun ε x : ℝ ↦
      Complex.exp (z ε * (x ^ 2 / 2 : ℝ)))
      (Complex.continuous_exp.comp
        ((hz.comp continuous_fst).mul
          (Complex.continuous_ofReal.comp ((continuous_snd.pow 2).div_const 2))))
      0 a
  have hclose (a : ℝ) (ha : 0 < a) : ‖H 0 - F a 0‖ ≤ 2 * |t|⁻¹ * a⁻¹ := by
    have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    refine
      le_of_tendsto (x := nhdsWithin (0 : ℝ) (Set.Ioi 0))
        ((hH.sub (hF a).continuousAt).norm.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ε hε
    exact cgl_fresnel_damping_tail_le ht hε ha
  obtain ⟨I, hI, _⟩ := exists_cgl_fresnel_limit ht
  have hFi : Filter.Tendsto (fun a ↦ F a 0) Filter.atTop (nhds I) := by
    simpa only [F, hz₀, Complex.ofReal_mul, mul_assoc] using hI
  have hzero : ‖H 0 - I‖ ≤ 0 := by
    refine
      le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hFi).norm
        (by simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (2 * |t|⁻¹)) ?_
    exact (Filter.eventually_ge_atTop (1 : ℝ)).mono fun a ha ↦ hclose a (zero_lt_one.trans_le ha)
  have hEq : H 0 = I := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _)))
  have hG : H 0 = G := by
    dsimp only [H, G]; rw [hz₀]
  rwa [← hEq, hG] at hI

/-- The explicit one-sided value and its quantitative truncation bound. -/
theorem cgl_fresnel_value_tail_le {t a : ℝ} (ht : t ≠ 0) (ha : 0 < a) :
    ‖((Real.pi : ℂ) / (-(Complex.I * (t : ℂ)) / 2)) ^ (1 / 2 : ℂ) / 2 -
          ∫ x in (0 : ℝ)..a, Complex.exp (Complex.I * (t * (x ^ 2 / 2) : ℝ))‖ ≤
      2 * |t|⁻¹ * a⁻¹ := by
  obtain ⟨I, hI, htail⟩ := exists_cgl_fresnel_limit ht
  have he := tendsto_nhds_unique (cgl_fresnel_limit_value ht) hI
  rw [he]
  exact htail a ha

/-- The explicit symmetric Fresnel value approximates the integral on a
symmetric finite interval with the sum of the two one-sided tail bounds. -/
theorem cgl_fresnel_symmetric_tail_le {t a : ℝ} (ht : t ≠ 0) (ha : 0 < a) :
    ‖((Real.pi : ℂ) / (-(Complex.I * (t : ℂ)) / 2)) ^ (1 / 2 : ℂ) -
          ∫ x in (-a)..a, Complex.exp (Complex.I * (t * (x ^ 2 / 2) : ℝ))‖ ≤
      4 * |t|⁻¹ * a⁻¹ := by
  let e (x : ℝ) := Complex.exp (Complex.I * (t * (x ^ 2 / 2) : ℝ))
  have hc : Continuous e :=
    continuous_iff_continuousAt.mpr fun x ↦ (cgl_hasDerivAt_quadratic_exp t x).continuousAt
  have hs : (∫ x in (-a)..a, e x) = (2 : ℂ) * (∫ x in (0 : ℝ)..a, e x) := by
    have hn := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := a) e
    simp only [e, neg_sq, neg_zero] at hn
    rw [←
      intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-a) 0)
        (hc.intervalIntegrable 0 a),
      ← hn, two_mul]
  let G := ((Real.pi : ℂ) / (-(Complex.I * (t : ℂ)) / 2)) ^ (1 / 2 : ℂ)
  change ‖G - ∫ x in (-a)..a, e x‖ ≤ _
  rw [hs, show G - 2 * (∫ x in (0 : ℝ)..a, e x) = 2 * (G / 2 - ∫ x in (0 : ℝ)..a, e x) by ring,
    norm_mul, Complex.norm_ofNat]
  calc
    _ ≤ 2 * (2 * |t|⁻¹ * a⁻¹) :=
      mul_le_mul_of_nonneg_left (cgl_fresnel_value_tail_le ht ha) zero_le_two
    _ = _ := by ring

/-- Replace the truncated Fresnel integral in the interior stationary
phase estimate by its explicit complex Gaussian boundary value. -/
theorem cgl_stationary_main_term_le {t v δ C D : ℝ} (h : t * v < 0) (hδ : 0 < δ) (hδ₂ : δ ≤ 1 / 2)
    (w w' : ℝ → ℂ) (hc : Continuous w) (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt w (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc 1 2)) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖w x‖ ≤ C) (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    let y := -t / (2 * Real.pi * v)
    let p := logFourierPhase t v y
    let G := ((Real.pi : ℂ) / (-(Complex.I * (t : ℂ)) / 2)) ^ (1 / 2 : ℂ)
    1 ≤ y - y * δ →
      y + y * δ ≤ 2 →
      ‖(∫ x in (1 : ℝ)..2, w x * Complex.exp ((logFourierPhase t v x : ℂ) * Complex.I)) -
            (y : ℂ) * Complex.exp ((p : ℂ) * Complex.I) * (w y * G)‖ ≤
        (4 * C + D) / (|t| * (y * δ) / 4) + y * (4 * C * |t| * δ ^ 4) + y * (2 * D * y * δ ^ 2) +
          y * C * (4 * |t|⁻¹ * δ⁻¹) := by
  intro y p G h₁ h₂
  have hy : 0 < y := (cgl_phase_stationary_value h).1
  have hz : 0 ≤ y * δ := mul_nonneg hy.le hδ.le
  have hyI : y ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith only [h₁, hz], by linarith only [h₂, hz]⟩
  let K := (y : ℂ) * Complex.exp ((p : ℂ) * Complex.I)
  let I := ∫ u in (-δ)..δ, Complex.exp (Complex.I * (t * (u ^ 2 / 2) : ℝ))
  have hf := cgl_stationary_fresnel_le h hδ hδ₂ w w' hc hw hw' hC hD hamp hder h₁ h₂
  refine (norm_sub_le_norm_sub_add_norm_sub _ (K * (w y * I)) _).trans ?_
  apply add_le_add hf
  change ‖K * (w y * I) - K * (w y * G)‖ ≤ _
  rw [← mul_sub, ← mul_sub, norm_mul K, norm_mul (w y), norm_sub_rev I G]
  have hK : ‖K‖ = y := by
    simp only [K, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le, Complex.norm_exp,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero, Real.exp_zero,
      mul_one]
  rw [hK, ← mul_assoc]
  exact
    mul_le_mul (mul_le_mul_of_nonneg_left (hamp y hyI) hy.le)
      (cgl_fresnel_symmetric_tail_le (left_ne_zero_of_mul h.ne) hδ) (norm_nonneg _)
      (mul_nonneg hy.le hC)

/-- Near a zero of the cutoff amplitude, the first derivative controls the
oscillatory integral by the distance to the zero times the interval length. -/
private theorem cgl_cutoff_zero_integral_le {t v a b c R D : ℝ} (hab : a ≤ b) (ha : 1 ≤ a)
    (hb : b ≤ 2) (hc : c ∈ Set.Icc (1 : ℝ) 2) (hR : ∀ x ∈ Set.Icc a b, |x - c| ≤ R) (hD : 0 ≤ D)
    (w w' : ℝ → ℂ) (hzero : w c = 0) (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt w (w' x) x)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    ‖∫ x in a..b, w x * Complex.exp ((logFourierPhase t v x : ℂ) * Complex.I)‖ ≤
      D * R * (b - a) := by
  have hp (x : ℝ) (hx : x ∈ Set.uIoc a b) :
    ‖w x * Complex.exp ((logFourierPhase t v x : ℂ) * Complex.I)‖ ≤ D * R := by
    have hx' := Set.uIoc_subset_uIcc hx
    rw [Set.uIcc_of_le hab] at hx'
    have h :=
      (convex_Icc (1 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx ↦ (hw x hx).hasDerivWithinAt) hder hc ⟨ha.trans hx'.1, hx'.2.trans hb⟩
    rw [hzero, sub_zero, Real.norm_eq_abs] at h
    simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      mul_zero, zero_mul, sub_zero, Real.exp_zero, mul_one]
    exact h.trans (mul_le_mul_of_nonneg_left (hR x hx') hD)
  exact
    (intervalIntegral.norm_integral_le_of_norm_le_const hp).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.mpr hab)])

/-- The distance from a stationary center controls the slope at any positive
point, even if the center lies outside the cutoff. -/
theorem cgl_stationary_slope_eq {t v y x : ℝ} (hx : 0 < x) (hsy : -(2 * Real.pi * v) * y = t) :
    |deriv (logFourierPhase t v) x| = |2 * Real.pi * v| * |x - y| / x := by
  rw [(hasDerivAt_logFourierPhase t v hx).deriv]
  have he : -(t * x⁻¹) - 2 * Real.pi * v = -(2 * Real.pi * v * (x - y) / x) := by
    rw [← hsy]
    apply mul_right_cancel₀ hx.ne'
    rw [sub_mul, neg_mul, mul_assoc, inv_mul_cancel₀ hx.ne', neg_mul (_ / x),
      div_mul_cancel₀ _ hx.ne']
    ring
  rw [he, abs_neg, abs_div, abs_mul, abs_of_pos hx]

/-- A cutoff subinterval separated from the stationary center by `δ` has
inverse-slope decay. This applies to exterior as well as interior centers. -/
theorem cgl_stationary_distance_le {t v y a b δ C D : ℝ} (hsy : -(2 * Real.pi * v) * y = t)
    (hv : v ≠ 0) (hab : a ≤ b) (ha : 1 ≤ a) (hb : b ≤ 2) (hδ : 0 < δ)
    (hgap : ∀ x ∈ Set.Icc a b, δ ≤ |x - y|) (w w' : ℝ → ℂ)
    (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt w (w' x) x) (hw' : ContinuousOn w' (Set.Icc 1 2))
    (hC : 0 ≤ C) (hamp : ∀ x ∈ Set.Icc 1 2, ‖w x‖ ≤ C) (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    ‖∫ x in a..b, w x * Complex.exp ((logFourierPhase t v x : ℂ) * Complex.I)‖ ≤
      (2 * C + D * (b - a)) / (|2 * Real.pi * v| * δ / 2) := by
  have hsub : Set.Icc a b ⊆ Set.Icc (1 : ℝ) 2 := fun _ hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩
  have hx₀ (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 < x := zero_lt_one.trans_le (hsub hx).1
  have hgrad (x : ℝ) (hx : x ∈ Set.Icc a b) :
    |2 * Real.pi * v| * δ / 2 ≤ |deriv (logFourierPhase t v) x| := by
    rw [cgl_stationary_slope_eq (hx₀ x hx) hsy]
    calc
      _ ≤ |2 * Real.pi * v| * |x - y| / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hgap x hx) (abs_nonneg _))
          zero_le_two
      _ ≤ _ :=
        div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hx₀ x hx) (hsub hx).2
  have hs : 0 < |2 * Real.pi * v| :=
    abs_pos.mpr (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hv)
  exact
    logFourier_far_bound hab (div_pos (mul_pos hs hδ) zero_lt_two) hx₀ hgrad w w'
      (fun x hx ↦ hw x (hsub hx)) (hw'.mono hsub) hC (fun x hx ↦ hamp x (hsub hx))
      (fun x hx ↦ hder x (hsub hx))

/-- Bound the endpoint contribution for a stationary center near or beyond
an endpoint. The center may lie outside the support of the cutoff. -/
theorem cgl_stationary_edge_distance_le {t v y δ C D : ℝ} (hsy : -(2 * Real.pi * v) * y = t)
    (hv : v ≠ 0) (hδ : 0 < δ) (hδ₂ : δ ≤ 1 / 2) (hedge : y ≤ 1 + δ ∨ 2 - δ ≤ y) (w w' : ℝ → ℂ)
    (h₁ : w 1 = 0) (h₂ : w 2 = 0) (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt w (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc 1 2)) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖w x‖ ≤ C) (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    ‖∫ x in (1 : ℝ)..2, w x * Complex.exp ((logFourierPhase t v x : ℂ) * Complex.I)‖ ≤
      4 * D * δ ^ 2 + (2 * C + D) / (|2 * Real.pi * v| * δ / 2) := by
  let F (x : ℝ) := w x * Complex.exp ((logFourierPhase t v x : ℂ) * Complex.I)
  have hcont : ContinuousOn F (Set.Icc 1 2) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    exact
      (hw x hx).continuousAt.mul
        (hasDerivAt_logFourierExp t v (zero_lt_one.trans_le hx.1)).continuousAt
  have hsplit {b : ℝ} (hb : b ∈ Set.Icc (1 : ℝ) 2) :
    ‖∫ x in (1 : ℝ)..2, F x‖ ≤ ‖∫ x in (1 : ℝ)..b, F x‖ + ‖∫ x in b..2, F x‖ := by
    have hi₁ : IntervalIntegrable F MeasureTheory.volume 1 b := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hb.1]
      exact hcont.mono (fun _ hx ↦ ⟨hx.1, hx.2.trans hb.2⟩)
    have hi₂ : IntervalIntegrable F MeasureTheory.volume b 2 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hb.2]
      exact hcont.mono (fun _ hx ↦ ⟨hb.1.trans hx.1, hx.2⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
    exact norm_add_le _ _
  have hden : 0 ≤ |2 * Real.pi * v| * δ / 2 :=
    div_nonneg (mul_nonneg (abs_nonneg _) hδ.le) zero_le_two
  rcases hedge with hleft | hright
  · let b := 1 + 2 * δ
    have hb : b ∈ Set.Icc (1 : ℝ) 2 :=
      ⟨by
        dsimp only [b]; linarith only [hδ], by
        dsimp only [b]; linarith only [hδ₂]⟩
    have hn :=
      cgl_cutoff_zero_integral_le (t := t) (v := v) (R := 2 * δ) hb.1 le_rfl hb.2
        (show (1 : ℝ) ∈ Set.Icc 1 2 from ⟨le_rfl, by norm_num only⟩)
        (fun x hx ↦ by
          rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
          exact
            (sub_le_sub_right hx.2 1).trans_eq
              (by
                dsimp only [b]; ring))
        hD w w' h₁ hw hder
    have hf :=
      cgl_stationary_distance_le hsy hv hb.2 hb.1 le_rfl hδ
        (fun x hx ↦
          le_trans
            (by
              dsimp only [b] at hx; linarith only [hx.1, hleft])
            (le_abs_self _))
        w w' hw hw' hC hamp hder
    refine (hsplit hb).trans ((add_le_add hn hf).trans ?_)
    dsimp only [b]
    refine
      add_le_add
        (by
          ring_nf; rfl)
        (div_le_div_of_nonneg_right ?_ hden)
    nlinarith only [mul_nonneg hD hδ.le]
  · let b := 2 - 2 * δ
    have hb : b ∈ Set.Icc (1 : ℝ) 2 :=
      ⟨by
        dsimp only [b]; linarith only [hδ₂], by
        dsimp only [b]; linarith only [hδ]⟩
    have hn :=
      cgl_cutoff_zero_integral_le (t := t) (v := v) (R := 2 * δ) hb.2 hb.1 le_rfl
        (show (2 : ℝ) ∈ Set.Icc 1 2 from ⟨by norm_num only, le_rfl⟩)
        (fun x hx ↦ by
          rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
          dsimp only [b] at hx
          linarith only [hx.1])
        hD w w' h₂ hw hder
    have hf :=
      cgl_stationary_distance_le hsy hv hb.1 le_rfl hb.2 hδ
        (fun x hx ↦
          le_trans
            (by
              dsimp only [b] at hx; linarith only [hx.2, hright])
            (neg_le_abs _))
        w w' hw hw' hC hamp hder
    refine (hsplit hb).trans ((add_le_add hf hn).trans ?_)
    rw [add_comm]
    dsimp only [b]
    refine
      add_le_add
        (by
          ring_nf; rfl)
        (div_le_div_of_nonneg_right ?_ hden)
    nlinarith only [mul_nonneg hD hδ.le]

/-- When a stationary point lies within `δ` of either endpoint, use
the vanishing amplitude near that endpoint and a slope bound elsewhere. -/
theorem cgl_stationary_endpoint_le {t v y δ C D : ℝ} (hy : y ∈ Set.Icc (1 : ℝ) 2)
    (hs : deriv (logFourierPhase t v) y = 0) (ht : t ≠ 0) (hδ : 0 < δ) (hδ₂ : δ ≤ 1 / 2)
    (hedge : y ≤ 1 + δ ∨ 2 - δ ≤ y) (w w' : ℝ → ℂ) (h₁ : w 1 = 0) (h₂ : w 2 = 0)
    (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt w (w' x) x) (hw' : ContinuousOn w' (Set.Icc 1 2))
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hamp : ∀ x ∈ Set.Icc 1 2, ‖w x‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    ‖∫ x in (1 : ℝ)..2, w x * Complex.exp ((logFourierPhase t v x : ℂ) * Complex.I)‖ ≤
      4 * D * δ ^ 2 + (2 * C + D) / (|t| * δ / 4) := by
  have hy₀ : 0 < y := zero_lt_one.trans_le hy.1
  have hs' := hs
  rw [(hasDerivAt_logFourierPhase t v hy₀).deriv] at hs'
  have hsy : -(2 * Real.pi * v) * y = t := by
    have he : -(2 * Real.pi * v) = t * y⁻¹ := by linarith only [hs']
    rw [he, mul_assoc, inv_mul_cancel₀ hy₀.ne', mul_one]
  have hv : v ≠ 0 := fun h ↦
    ht
      (by
        rw [h, mul_zero, neg_zero, zero_mul] at hsy; exact hsy.symm)
  refine
    (cgl_stationary_edge_distance_le hsy hv hδ hδ₂ hedge w w' h₁ h₂ hw hw' hC hD hamp hder).trans ?_
  apply add_le_add le_rfl
  have hT : |t| ≤ |2 * Real.pi * v| * 2 := by
    rw [← hsy, abs_mul, abs_neg, abs_of_pos hy₀]
    exact mul_le_mul_of_nonneg_left hy.2 (abs_nonneg _)
  have hp : 0 < |t| * δ / 4 := div_pos (mul_pos (abs_pos.mpr ht) hδ) (by norm_num only)
  exact
    div_le_div_of_nonneg_left (add_nonneg (mul_nonneg (by norm_num only) hC) hD) hp
      (by nlinarith only [mul_le_mul_of_nonneg_right hT hδ.le])

/-- Bound the integral outside the stationary band using the endpoint estimate
for centers at most three and the phase slope for centers farther to the right. -/
theorem cgl_stationary_edge_height_le {t v y δ C D : ℝ} (hsy : -(2 * Real.pi * v) * y = t)
    (hv : v ≠ 0) (hy : 0 < y) (hδ : 0 < δ) (hδ₄ : δ ≤ 1 / 4) (hedge : y ≤ 1 + 2 * δ ∨ 2 - 2 * δ ≤ y)
    (w w' : ℝ → ℂ) (h₁ : w 1 = 0) (h₂ : w 2 = 0) (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt w (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc 1 2)) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖w x‖ ≤ C) (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    ‖∫ x in (1 : ℝ)..2, w x * Complex.exp ((logFourierPhase t v x : ℂ) * Complex.I)‖ ≤
      4 * D * (2 * δ) ^ 2 + (2 * C + D) / (|t| * δ / 3) := by
  have ht : |t| = |2 * Real.pi * v| * y := by rw [← hsy, abs_mul, abs_neg, abs_of_pos hy]
  have hs : 0 < |2 * Real.pi * v| :=
    abs_pos.mpr (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hv)
  have hp : 0 < |t| * δ / 3 := by
    rw [ht]
    exact div_pos (mul_pos (mul_pos hs hy) hδ) (by norm_num only)
  have hnum : 0 ≤ 2 * C + D := add_nonneg (mul_nonneg zero_le_two hC) hD
  by_cases hnear : y ≤ 3
  · refine
      (cgl_stationary_edge_distance_le hsy hv (mul_pos zero_lt_two hδ) (by linarith only [hδ₄])
            hedge w w' h₁ h₂ hw hw' hC hD hamp hder).trans
        ?_
    apply add_le_add le_rfl (div_le_div_of_nonneg_left hnum hp ?_)
    have h := mul_le_mul_of_nonneg_left hnear (mul_nonneg hs.le hδ.le)
    rw [ht]
    nlinarith only [h]
  · have hfar : ∀ x ∈ Set.Icc (1 : ℝ) 2, y / 3 ≤ |x - y| := by
      intro x hx
      exact (by linarith only [hx.2, lt_of_not_ge hnear] : y / 3 ≤ -(x - y)).trans (neg_le_abs _)
    have hf :=
      cgl_stationary_distance_le hsy hv (by norm_num only : (1 : ℝ) ≤ 2) le_rfl le_rfl
        (div_pos hy (by norm_num only)) hfar w w' hw hw' hC hamp hder
    rw [show (2 : ℝ) - 1 = 1 by norm_num only, mul_one] at hf
    refine hf.trans ((div_le_div_of_nonneg_left hnum hp ?_).trans ?_)
    · rw [ht]
      have hh :=
        mul_le_mul_of_nonneg_left (show δ ≤ 1 / 2 by linarith only [hδ₄]) (mul_nonneg hs.le hy.le)
      nlinarith only [hh]
    · exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num only) hD) (sq_nonneg _))

/-- On the stationary band, bound the local approximation error uniformly in the
center `y` using `1 ≤ y` and `y ≤ 2`. The parameter `s` is the absolute height. -/
theorem cgl_stationary_error_inside_le {s δ C D y : ℝ} (hs : 0 < s) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hy₁ : 1 ≤ y) (hy₂ : y ≤ 2) :
    (4 * C + D) / (s * (y * δ) / 4) + y * (4 * C * s * δ ^ 4) + y * (2 * D * y * δ ^ 2) +
        y * C * (4 * s⁻¹ * δ⁻¹) ≤
      (24 * C + 4 * D) / (s * δ) + 8 * C * s * δ ^ 4 + 8 * D * δ ^ 2 := by
  have hy : 0 ≤ y := (zero_le_one : (0 : ℝ) ≤ 1).trans hy₁
  have h₁ : (4 * C + D) / (s * (y * δ) / 4) ≤ 4 * (4 * C + D) / (s * δ) := by
    have hden : s * δ / 4 ≤ s * (y * δ) / 4 := by
      gcongr
      exact (one_mul δ).symm.le.trans (mul_le_mul_of_nonneg_right hy₁ hδ.le)
    calc
      _ ≤ (4 * C + D) / (s * δ / 4) :=
        div_le_div_of_nonneg_left (add_nonneg (mul_nonneg (by norm_num only) hC) hD)
          (div_pos (mul_pos hs hδ) (by norm_num only)) hden
      _ = _ := by rw [div_div_eq_mul_div, mul_comm (4 * C + D)]
  have h₂ : y * (4 * C * s * δ ^ 4) ≤ 2 * (4 * C * s * δ ^ 4) :=
    mul_le_mul_of_nonneg_right hy₂
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num only) hC) hs.le) (pow_nonneg hδ.le _))
  have h₃ : y * (2 * D * y * δ ^ 2) ≤ 2 * (2 * D * 2 * δ ^ 2) := by gcongr
  have h₄ : y * C * (4 * s⁻¹ * δ⁻¹) ≤ 8 * C / (s * δ) := by
    calc
      _ ≤ 2 * C * (4 * s⁻¹ * δ⁻¹) := by gcongr
      _ = _ := by
        rw [div_eq_mul_inv, mul_inv_rev]; ring
  refine (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans_eq ?_
  simp only [div_eq_mul_inv]
  ring

/-- Approximate every opposite-sign phase by the interior stationary main
term, set to zero outside the interior band. The bound includes both endpoint regimes. -/
theorem cgl_stationary_band_main_le {t v δ C D : ℝ} (h : t * v < 0) (hδ : 0 < δ) (hδ₄ : δ ≤ 1 / 4)
    (w w' : ℝ → ℂ) (hc : Continuous w) (h₁ : w 1 = 0) (h₂ : w 2 = 0)
    (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt w (w' x) x) (hw' : ContinuousOn w' (Set.Icc 1 2))
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hamp : ∀ x ∈ Set.Icc 1 2, ‖w x‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    let y := -t / (2 * Real.pi * v)
    let G := ((Real.pi : ℂ) / (-(Complex.I * (t : ℂ)) / 2)) ^ (1 / 2 : ℂ)
    let M :=
      if 1 + 2 * δ ≤ y ∧ y ≤ 2 - 2 * δ then
        (y : ℂ) * Complex.exp ((logFourierPhase t v y : ℂ) * Complex.I) * (w y * G)
      else 0
    let A := (24 * C + 4 * D) / (|t| * δ) + 8 * C * |t| * δ ^ 4 + 8 * D * δ ^ 2
    let B :=
      min (4 * D * (2 * δ) ^ 2 + (2 * C + D) / (|2 * Real.pi * v| * (2 * δ) / 2))
        (4 * D * (2 * δ) ^ 2 + (2 * C + D) / (|t| * δ / 3))
    ‖(∫ x in (1 : ℝ)..2, w x * Complex.exp ((logFourierPhase t v x : ℂ) * Complex.I)) - M‖ ≤
      if 1 + 2 * δ ≤ y ∧ y ≤ 2 - 2 * δ then A else B := by
  intro y G M A B
  obtain ⟨hy, hsy, _⟩ := cgl_phase_stationary_value h
  change 0 < y at hy
  change -(2 * Real.pi * v) * y = t at hsy
  by_cases hi : 1 + 2 * δ ≤ y ∧ y ≤ 2 - 2 * δ
  · have hy₂ : y ≤ 2 := by linarith only [hi.2, hδ]
    have hδy : y * δ ≤ 2 * δ := mul_le_mul_of_nonneg_right hy₂ hδ.le
    have hL : 1 ≤ y - y * δ := by linarith only [hi.1, hδy]
    have hR : y + y * δ ≤ 2 := by linarith only [hi.2, hδy]
    simp only [M, hi]
    refine
      (cgl_stationary_main_term_le h hδ (by linarith only [hδ₄, hδ]) w w' hc hw hw' hC hD hamp hder
            hL hR).trans
        ?_
    exact
      cgl_stationary_error_inside_le (abs_pos.mpr (left_ne_zero_of_mul h.ne)) hδ hC hD
        (by linarith only [hi.1, hδ]) hy₂
  · have hedge : y ≤ 1 + 2 * δ ∨ 2 - 2 * δ ≤ y := by
      by_cases hL : 1 + 2 * δ ≤ y
      · exact Or.inr (le_of_not_ge (fun hR ↦ hi ⟨hL, hR⟩))
      · exact Or.inl (le_of_not_ge hL)
    simp only [M, hi, ite_false, sub_zero]
    have hv := right_ne_zero_of_mul h.ne
    exact
      le_min
        (cgl_stationary_edge_distance_le hsy hv (mul_pos zero_lt_two hδ) (by linarith only [hδ₄])
          hedge w w' h₁ h₂ hw hw' hC hD hamp hder)
        (cgl_stationary_edge_height_le hsy hv hy hδ hδ₄ hedge w w' h₁ h₂ hw hw' hC hD hamp hder)

/-- Approximate a scaled cutoff Fourier coefficient by its stationary main
term on the interior band. The same-sign branch has zero main term. -/
theorem cgl_scaled_fourier_main_le (w : ℝ → ℝ) (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0)
    (hc : Continuous w) (h₁ : w 1 = 0) (h₂ : w 2 = 0) {L C D t ξ δ : ℝ} (hL : 0 < L) (hξ : ξ ≠ 0)
    (hδ : 0 < δ) (hδ₄ : δ ≤ 1 / 4) (f : SchwartzMap ℝ ℂ)
    (hf : ∀ x : ℝ, f x = (w (x / L) ^ 2 : ℝ) * Complex.exp ((-(t * Real.log x) : ℝ) * Complex.I))
    (w' : ℝ → ℂ) (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt (fun y ↦ Complex.ofReal (w y ^ 2)) (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc 1 2)) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖Complex.ofReal (w x ^ 2)‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    let v := L * ξ
    let y := -t / (2 * Real.pi * v)
    let G := ((Real.pi : ℂ) / (-(Complex.I * (t : ℂ)) / 2)) ^ (1 / 2 : ℂ)
    let M :=
      if t * ξ < 0 ∧ (1 + 2 * δ ≤ y ∧ y ≤ 2 - 2 * δ) then
        (y : ℂ) * Complex.exp ((logFourierPhase t v y : ℂ) * Complex.I) * ((w y ^ 2 : ℝ) * G)
      else 0
    let A := (24 * C + 4 * D) / (|t| * δ) + 8 * C * |t| * δ ^ 4 + 8 * D * δ ^ 2
    let B :=
      min (4 * D * (2 * δ) ^ 2 + (2 * C + D) / (|2 * Real.pi * v| * (2 * δ) / 2))
        (4 * D * (2 * δ) ^ 2 + (2 * C + D) / (|t| * δ / 3))
    let P := (L : ℂ) * Complex.exp ((-(t * Real.log L) : ℝ) * Complex.I)
    ‖(FourierTransform.fourier f : ℝ → ℂ) ξ - P * M‖ ≤
      if t * ξ < 0 then L * (if 1 + 2 * δ ≤ y ∧ y ≤ 2 - 2 * δ then A else B)
      else L * ((2 * C + D) / (|t| / 2 + |2 * Real.pi * v|)) := by
  intro v y G M A B P
  by_cases hs : t * ξ < 0
  · have htv : t * v < 0 := by
      dsimp only [v]
      rw [mul_left_comm]
      exact mul_neg_of_pos_of_neg hL hs
    have hm₁ : Complex.ofReal (w 1 ^ 2) = 0 := by
      rw [h₁, zero_pow (by decide : (2 : ℕ) ≠ 0), Complex.ofReal_zero]
    have hm₂ : Complex.ofReal (w 2 ^ 2) = 0 := by
      rw [h₂, zero_pow (by decide : (2 : ℕ) ≠ 0), Complex.ofReal_zero]
    have hm :=
      cgl_stationary_band_main_le htv hδ hδ₄ (fun x ↦ (w x ^ 2 : ℝ)) w'
        (Complex.continuous_ofReal.comp (hc.pow 2)) hm₁ hm₂ hw hw' hC hD hamp hder
    rw [ite_eq_left hs, scaled_phase_fourier_integral w hz hL t ξ f hf]
    change ‖P * _ - P * M‖ ≤ _
    rw [← mul_sub, norm_mul]
    have hP : ‖P‖ = L := by
      simp only [P, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le, Complex.norm_exp,
        Complex.mul_re, Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero,
        Real.exp_zero, mul_one]
    rw [hP]
    apply mul_le_mul_of_nonneg_left _ hL.le
    simpa only [M, hs, true_and] using hm
  · dsimp only [M]
    rw [ite_eq_right hs, ite_eq_right (fun h ↦ hs h.1), mul_zero, sub_zero]
    exact cgl_scaled_fourier_same_sign_le w hz hL (le_of_not_gt hs) hξ f hf w' hw hw' hC hamp hder

/-- The phase from rescaling the cutoff cancels the logarithm of the
length in the stationary value. Only `t * log |ξ|` varies with frequency. -/
theorem cgl_scaled_stationary_phase_eq {t ξ L : ℝ} (hL : 0 < L) (h : t * ξ < 0) :
    let y := -t / (2 * Real.pi * (L * ξ))
    (-(t * Real.log L)) + logFourierPhase t (L * ξ) y =
      t * (1 - Real.log |t| + Real.log (2 * Real.pi)) + t * Real.log |ξ| := by
  intro y
  have hξ : ξ ≠ 0 := right_ne_zero_of_mul h.ne
  have hv : t * (L * ξ) < 0 := by
    rw [mul_left_comm]
    exact mul_neg_of_pos_of_neg hL h
  have hp := (cgl_phase_stationary_value hv).2.2
  change logFourierPhase t (L * ξ) y = _ at hp
  rw [hp, abs_mul, abs_of_pos hL, Real.log_mul hL.ne' (abs_ne_zero.mpr hξ)]
  ring

/-- Separate the common height phase from the finite stationary-frequency
sum, keeping any complex Gauss or amplitude weights in the inner sum. -/
theorem cgl_stationary_sum_phase_eq (V : Finset ℤ) (a : ℤ → ℂ) (ξ : ℤ → ℝ) {t L : ℝ} (hL : 0 < L)
    (hV : ∀ k ∈ V, t * ξ k < 0) :
    let y (k : ℤ) := -t / (2 * Real.pi * (L * ξ k))
    let p := t * (1 - Real.log |t| + Real.log (2 * Real.pi))
    let P := Complex.exp ((-(t * Real.log L) : ℝ) * Complex.I)
    P * (∑ k ∈ V, a k * Complex.exp ((logFourierPhase t (L * ξ k) (y k) : ℂ) * Complex.I)) =
      Complex.exp ((p : ℂ) * Complex.I) *
        ∑ k ∈ V, a k * Complex.exp ((t * Real.log |ξ k| : ℝ) * Complex.I) := by
  intro y p P
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have he := cgl_scaled_stationary_phase_eq hL (hV k hk)
  change -(t * Real.log L) + logFourierPhase t (L * ξ k) (y k) = p + t * Real.log |ξ k| at he
  have hp :
    P * Complex.exp ((logFourierPhase t (L * ξ k) (y k) : ℂ) * Complex.I) =
      Complex.exp ((p : ℂ) * Complex.I) * Complex.exp ((t * Real.log |ξ k| : ℝ) * Complex.I) := by
    dsimp only [P]
    rw [← Complex.exp_add, ← Complex.exp_add, ← add_mul, ← add_mul, ← Complex.ofReal_add, ←
      Complex.ofReal_add, he]
  rw [mul_left_comm P, hp, ← mul_left_comm]

/-- For an opposite-sign frequency, membership of the stationary center
in a positive interval is equivalent to a reversed reciprocal frequency band. -/
theorem cgl_stationary_frequency_band {t ξ L a b : ℝ} (hL : 0 < L) (h : t * ξ < 0) (ha : 0 < a)
    (hb : 0 < b) :
    let y := -t / (2 * Real.pi * (L * ξ))
    (a ≤ y ∧ y ≤ b) ↔ |t| / (2 * Real.pi * L * b) ≤ |ξ| ∧ |ξ| ≤ |t| / (2 * Real.pi * L * a) := by
  intro y
  have hξ := right_ne_zero_of_mul h.ne
  have hv : t * (L * ξ) < 0 := by
    rw [mul_left_comm]
    exact mul_neg_of_pos_of_neg hL h
  have hy : 0 < y := (cgl_phase_stationary_value hv).1
  let T := 2 * Real.pi * L
  have hT : 0 < T := mul_pos (mul_pos zero_lt_two Real.pi_pos) hL
  have hy' : y = |t| / (T * |ξ|) := by
    rw [← abs_of_pos hy]
    dsimp only [y, T]
    rw [abs_div, abs_neg, ← mul_assoc, abs_mul (2 * Real.pi * L), abs_of_pos hT]
  rw [hy']
  have hden := mul_pos hT (abs_pos.mpr hξ)
  rw [le_div_iff₀ hden, div_le_iff₀ hden, div_le_iff₀ (mul_pos hT hb), le_div_iff₀ (mul_pos hT ha)]
  simp only [mul_comm, mul_left_comm, and_comm]

/-- Express the stationary band on integer Poisson indices, so that each
sign can be handled by an ordinary interval sum. -/
theorem cgl_poisson_frequency_band {q : ℕ} [NeZero q] {t L a b : ℝ} (k : ℤ) (hL : 0 < L)
    (h : t * ((k : ℝ) / q) < 0) (ha : 0 < a) (hb : 0 < b) :
    let y := -t / (2 * Real.pi * (L * ((k : ℝ) / q)))
    (a ≤ y ∧ y ≤ b) ↔
      (q : ℝ) * |t| / (2 * Real.pi * L * b) ≤ (k.natAbs : ℝ) ∧
        (k.natAbs : ℝ) ≤ (q : ℝ) * |t| / (2 * Real.pi * L * a) := by
  intro y
  refine (cgl_stationary_frequency_band hL h ha hb).trans ?_
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hk : (k.natAbs : ℝ) = |(k : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [abs_div, abs_of_pos hq, hk]
  rw [le_div_iff₀ hq, div_le_iff₀ hq, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm |t| (q : ℝ)]

/-- Lift the individual Fourier approximations to a finite nonzero Poisson sum.
The main term is a log-frequency sum on the interior stationary band. -/
theorem cgl_poisson_sum_main_le {q : ℕ} [NeZero q] (w : ℝ → ℝ)
    (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) (hc : Continuous w) (h₁ : w 1 = 0) (h₂ : w 2 = 0)
    {L C D t δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hδ₄ : δ ≤ 1 / 4) (f : SchwartzMap ℝ ℂ)
    (hf : ∀ x : ℝ, f x = (w (x / L) ^ 2 : ℝ) * Complex.exp ((-(t * Real.log x) : ℝ) * Complex.I))
    (w' : ℝ → ℂ) (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt (fun y ↦ Complex.ofReal (w y ^ 2)) (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc 1 2)) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖Complex.ofReal (w x ^ 2)‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) (V : Finset ℤ) (hV : ∀ k ∈ V, k ≠ 0)
    (χ : DirichletCharacter ℂ q) :
    let a (k : ℤ) := ((q : ℂ)⁻¹) * gaussSum χ (ZMod.stdAddChar.mulShift (k : ZMod q))
    let ξ (k : ℤ) := (k : ℝ) / q
    let v (k : ℤ) := L * ξ k
    let y (k : ℤ) := -t / (2 * Real.pi * v k)
    let G := ((Real.pi : ℂ) / (-(Complex.I * (t : ℂ)) / 2)) ^ (1 / 2 : ℂ)
    let A := (24 * C + 4 * D) / (|t| * δ) + 8 * C * |t| * δ ^ 4 + 8 * D * δ ^ 2
    let B (k : ℤ) :=
      min (4 * D * (2 * δ) ^ 2 + (2 * C + D) / (|2 * Real.pi * v k| * (2 * δ) / 2))
        (4 * D * (2 * δ) ^ 2 + (2 * C + D) / (|t| * δ / 3))
    let E (k : ℤ) :=
      if t * ξ k < 0 then L * (if 1 + 2 * δ ≤ y k ∧ y k ≤ 2 - 2 * δ then A else B k)
      else L * ((2 * C + D) / (|t| / 2 + |2 * Real.pi * v k|))
    let R :=
      V.filter
        (fun k ↦
          t * ξ k < 0 ∧
            (q : ℝ) * |t| / (2 * Real.pi * L * (2 - 2 * δ)) ≤ (k.natAbs : ℝ) ∧
            (k.natAbs : ℝ) ≤ (q : ℝ) * |t| / (2 * Real.pi * L * (1 + 2 * δ)))
    let c (k : ℤ) := a k * (y k : ℂ) * ((w (y k) ^ 2 : ℝ) * G)
    let p := t * (1 - Real.log |t| + Real.log (2 * Real.pi))
    ‖(∑ k ∈ V, a k * (FourierTransform.fourier f : ℝ → ℂ) (ξ k)) -
          (L : ℂ) * Complex.exp ((p : ℂ) * Complex.I) *
            (∑ k ∈ R, c k * Complex.exp ((t * Real.log |ξ k| : ℝ) * Complex.I))‖ ≤
      ∑ k ∈ V, ‖a k‖ * E k := by
  intro a ξ v y G A B E R c p
  let M (k : ℤ) :=
    if t * ξ k < 0 ∧ (1 + 2 * δ ≤ y k ∧ y k ≤ 2 - 2 * δ) then
      (y k : ℂ) * Complex.exp ((logFourierPhase t (v k) (y k) : ℂ) * Complex.I) *
        ((w (y k) ^ 2 : ℝ) * G)
    else 0
  let P := (L : ℂ) * Complex.exp ((-(t * Real.log L) : ℝ) * Complex.I)
  have hR : R = V.filter (fun k ↦ t * ξ k < 0 ∧ (1 + 2 * δ ≤ y k ∧ y k ≤ 2 - 2 * δ)) := by
    ext k
    by_cases h : t * ξ k < 0
    · have he :=
        cgl_poisson_frequency_band k hL h (by linarith only [hδ] : 0 < 1 + 2 * δ)
          (by linarith only [hδ₄] : 0 < 2 - 2 * δ)
      change (1 + 2 * δ ≤ y k ∧ y k ≤ 2 - 2 * δ) ↔ _ at he
      simp only [R, Finset.mem_filter, h, true_and, he]
    · simp only [R, Finset.mem_filter, h, false_and, and_false]
  have hsum :
    (∑ k ∈ V, a k * M k) =
      ∑ k ∈ R, c k * Complex.exp ((logFourierPhase t (v k) (y k) : ℂ) * Complex.I) := by
    rw [hR, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [M, c]
    split_ifs
    · ring
    · rw [mul_zero]
  have hphase := cgl_stationary_sum_phase_eq R c ξ hL (fun k hk ↦ (Finset.mem_filter.mp hk).2.1)
  have hmain :
    P * (∑ k ∈ V, a k * M k) =
      (L : ℂ) * Complex.exp ((p : ℂ) * Complex.I) *
        (∑ k ∈ R, c k * Complex.exp ((t * Real.log |ξ k| : ℝ) * Complex.I)) := by
    rw [hsum]
    dsimp only [P]
    rw [mul_assoc, hphase, ← mul_assoc]
  rw [← hmain]
  have hξ (k : ℤ) (hk : k ∈ V) : ξ k ≠ 0 :=
    div_ne_zero (Int.cast_ne_zero.mpr (hV k hk)) (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have he : P * (∑ k ∈ V, a k * M k) = ∑ k ∈ V, a k * (P * M k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  rw [he, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  rw [← mul_sub, norm_mul]
  exact
    mul_le_mul_of_nonneg_left
      (cgl_scaled_fourier_main_le w hz hc h₁ h₂ hL (hξ k hk) hδ hδ₄ f hf w' hw hw' hC hD hamp hder)
      (norm_nonneg _)

/-- Reindex a finite opposite-sign frequency sum by positive absolute frequencies.
Removing the denominator from the logarithm contributes a common phase. -/
theorem cgl_poisson_sum_natAbs {q : ℕ} [NeZero q] {t : ℝ} (R : Finset ℤ)
    (hR : ∀ k ∈ R, t * ((k : ℝ) / q) < 0) (c : ℤ → ℂ) :
    (∑ k ∈ R, c k * Complex.exp ((t * Real.log |(k : ℝ) / q| : ℝ) * Complex.I)) =
      Complex.exp ((-(t * Real.log q) : ℝ) * Complex.I) *
        ∑ n ∈ R.image Int.natAbs,
          c (if 0 < t then -(n : ℤ) else (n : ℤ)) *
            Complex.exp ((t * Real.log n : ℝ) * Complex.I) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hs (k : ℤ) (hk : k ∈ R) : (if 0 < t then -(k.natAbs : ℤ) else (k.natAbs : ℤ)) = k := by
    rcases mul_neg_iff.mp (hR k hk) with ⟨ht, hneg⟩ | ⟨ht, hpos⟩
    · have hkneg : k < 0 :=
        Int.cast_lt_zero.mp (by simpa only [zero_mul] using (div_lt_iff₀ hq).mp hneg)
      have ha := Int.natAbs_of_nonneg (neg_nonneg.mpr hkneg.le)
      rw [Int.natAbs_neg] at ha
      rw [ite_eq_left ht, ha, neg_neg]
    · rw [ite_eq_right ht.not_gt, Int.natAbs_of_nonneg]
      exact (Int.cast_pos.mp (by simpa only [zero_mul] using (lt_div_iff₀ hq).mp hpos)).le
  rw [Finset.sum_image (fun i hi j hj hij ↦ by rw [← hs i hi, ← hs j hj, hij]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by
    intro he
    simpa only [he, Int.cast_zero, zero_div, mul_zero, lt_irrefl] using hR k hk
  have hn : (k.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_pos.mpr hk0).ne'
  have ha : |(k : ℝ)| = (k.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [hs k hk, abs_div, abs_of_pos hq, ha, Real.log_div hn hq.ne']
  rw [mul_sub, sub_eq_add_neg, Complex.ofReal_add, add_mul, Complex.exp_add]
  ac_rfl

/-- The image of an opposite-sign integer band is the absolute-frequency support restricted
to the same closed real interval. This lets a Poisson band be used in a Dirichlet polynomial. -/
theorem cgl_poisson_band_image {q : ℕ} {t a b : ℝ} (V : Finset ℤ) :
    (V.filter (fun k : ℤ ↦ t * ((k : ℝ) / q) < 0 ∧ a ≤ (k.natAbs : ℝ) ∧ (k.natAbs : ℝ) ≤ b)).image
        Int.natAbs =
      ((V.filter (fun k : ℤ ↦ t * ((k : ℝ) / q) < 0)).image Int.natAbs).filter
        (fun n : ℕ ↦ a ≤ (n : ℝ) ∧ (n : ℝ) ≤ b) := by
  ext n
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨k, ⟨hk, hs, ha, hb⟩, rfl⟩
    exact ⟨⟨k, ⟨hk, hs⟩, rfl⟩, ha, hb⟩
  · rintro ⟨⟨k, ⟨hk, hs⟩, rfl⟩, ha, hb⟩
    exact ⟨k, ⟨hk, hs, ha, hb⟩, rfl⟩

/-- Express the Poisson sum on an opposite-sign band as a Dirichlet polynomial in positive
integer frequencies, with the modulus contributing a phase common to every term. -/
theorem cgl_poisson_band_dirichlet {q : ℕ} [NeZero q] {t a b : ℝ} (V : Finset ℤ) (c : ℤ → ℂ) :
    let S := V.filter (fun k : ℤ ↦ t * ((k : ℝ) / q) < 0)
    let R := S.filter (fun k ↦ a ≤ (k.natAbs : ℝ) ∧ (k.natAbs : ℝ) ≤ b)
    (∑ k ∈ R, c k * Complex.exp ((t * Real.log |(k : ℝ) / q| : ℝ) * Complex.I)) =
      Complex.exp ((-(t * Real.log q) : ℝ) * Complex.I) *
        ∑ n ∈ (S.image Int.natAbs).filter (fun n : ℕ ↦ a ≤ (n : ℝ) ∧ (n : ℝ) ≤ b),
          c (if 0 < t then -(n : ℤ) else (n : ℤ)) *
            Complex.exp ((t * Real.log n : ℝ) * Complex.I) := by
  intro S R
  rw [cgl_poisson_sum_natAbs R (fun k hk ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2)]
  rw [show R = V.filter _ from Finset.filter_filter _ _ _, cgl_poisson_band_image]

/-- Bound a finite nonzero Poisson sum by the norm of its positive-frequency Dirichlet
polynomial and the weighted Fourier errors. The modulus and height phases have unit norm. -/
theorem cgl_poisson_dirichlet_norm_le {q : ℕ} [NeZero q] (w : ℝ → ℝ)
    (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) (hc : Continuous w) (h₁ : w 1 = 0) (h₂ : w 2 = 0)
    {L C D t δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hδ₄ : δ ≤ 1 / 4) (f : SchwartzMap ℝ ℂ)
    (hf : ∀ x : ℝ, f x = (w (x / L) ^ 2 : ℝ) * Complex.exp ((-(t * Real.log x) : ℝ) * Complex.I))
    (w' : ℝ → ℂ) (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt (fun y ↦ Complex.ofReal (w y ^ 2)) (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc 1 2)) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖Complex.ofReal (w x ^ 2)‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) (V : Finset ℤ) (hV : ∀ k ∈ V, k ≠ 0)
    (χ : DirichletCharacter ℂ q) :
    let a (k : ℤ) := ((q : ℂ)⁻¹) * gaussSum χ (ZMod.stdAddChar.mulShift (k : ZMod q))
    let ξ (k : ℤ) := (k : ℝ) / q
    let v (k : ℤ) := L * ξ k
    let y (k : ℤ) := -t / (2 * Real.pi * v k)
    let G := ((Real.pi : ℂ) / (-(Complex.I * (t : ℂ)) / 2)) ^ (1 / 2 : ℂ)
    let A := (24 * C + 4 * D) / (|t| * δ) + 8 * C * |t| * δ ^ 4 + 8 * D * δ ^ 2
    let B (k : ℤ) :=
      min (4 * D * (2 * δ) ^ 2 + (2 * C + D) / (|2 * Real.pi * v k| * (2 * δ) / 2))
        (4 * D * (2 * δ) ^ 2 + (2 * C + D) / (|t| * δ / 3))
    let E (k : ℤ) :=
      if t * ξ k < 0 then L * (if 1 + 2 * δ ≤ y k ∧ y k ≤ 2 - 2 * δ then A else B k)
      else L * ((2 * C + D) / (|t| / 2 + |2 * Real.pi * v k|))
    let lo := (q : ℝ) * |t| / (2 * Real.pi * L * (2 - 2 * δ))
    let hi := (q : ℝ) * |t| / (2 * Real.pi * L * (1 + 2 * δ))
    let S :=
      ((V.filter (fun k ↦ t * ξ k < 0)).image Int.natAbs).filter
        (fun n : ℕ ↦ lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ hi)
    let c (k : ℤ) := a k * (y k : ℂ) * ((w (y k) ^ 2 : ℝ) * G)
    ‖∑ k ∈ V, a k * (FourierTransform.fourier f : ℝ → ℂ) (ξ k)‖ ≤
      L *
          ‖∑ n ∈ S,
              c (if 0 < t then -(n : ℤ) else (n : ℤ)) *
                Complex.exp ((t * Real.log n : ℝ) * Complex.I)‖ +
        ∑ k ∈ V, ‖a k‖ * E k := by
  intro a ξ v y G A B E lo hi S c
  have he := cgl_poisson_sum_main_le w hz hc h₁ h₂ hL hδ hδ₄ f hf w' hw hw' hC hD hamp hder V hV χ
  dsimp only at he
  have hp := cgl_poisson_band_dirichlet (q := q) (t := t) (a := lo) (b := hi) V c
  dsimp only at hp
  rw [Finset.filter_filter] at hp
  rw [show _ = _ from hp] at he
  have hb := (norm_le_insert' _ _).trans (add_le_add_right he _)
  convert hb using 1
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]

/-- Dominate all three frequency regimes by one height bound, keeping the
frequency-dependent estimate available when it is smaller. The height must be nonzero. -/
theorem cgl_poisson_error_height_le {L t ξ v y δ C D : ℝ} (hL : 0 ≤ L) (ht : t ≠ 0) (hδ : 0 < δ)
    (hδ₄ : δ ≤ 1 / 4) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    let A := (24 * C + 4 * D) / (|t| * δ) + 8 * C * |t| * δ ^ 4 + 8 * D * δ ^ 2
    let B :=
      min (4 * D * (2 * δ) ^ 2 + (2 * C + D) / (|2 * Real.pi * v| * (2 * δ) / 2))
        (4 * D * (2 * δ) ^ 2 + (2 * C + D) / (|t| * δ / 3))
    let E :=
      if t * ξ < 0 then L * (if 1 + 2 * δ ≤ y ∧ y ≤ 2 - 2 * δ then A else B)
      else L * ((2 * C + D) / (|t| / 2 + |2 * Real.pi * v|))
    E ≤ L * ((24 * C + 4 * D) / (|t| * δ) + 8 * C * |t| * δ ^ 4 + 16 * D * δ ^ 2) := by
  intro A B E
  have hp : 0 < |t| * δ := mul_pos (abs_pos.mpr ht) hδ
  have hnum := add_nonneg (mul_nonneg zero_le_two hC) hD
  have hterm : 0 ≤ 8 * C * |t| * δ ^ 4 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num only) hC) (abs_nonneg t)) (pow_nonneg hδ.le _)
  have hquad : 0 ≤ 16 * D * δ ^ 2 := mul_nonneg (mul_nonneg (by norm_num only) hD) (sq_nonneg δ)
  dsimp only [E]
  split_ifs
  · apply mul_le_mul_of_nonneg_left _ hL
    dsimp only [A]
    nlinarith only [mul_nonneg hD (sq_nonneg δ)]
  · apply mul_le_mul_of_nonneg_left _ hL
    refine (min_le_right _ _).trans ?_
    rw [div_div_eq_mul_div]
    have h : (2 * C + D) * 3 / (|t| * δ) ≤ (24 * C + 4 * D) / (|t| * δ) :=
      div_le_div_of_nonneg_right (by linarith only [hC, hD]) hp.le
    nlinarith only [h, hterm]
  · apply mul_le_mul_of_nonneg_left _ hL
    have hden : |t| * δ ≤ |t| / 2 + |2 * Real.pi * v| := by
      have h := mul_le_mul_of_nonneg_left hδ₄ (abs_nonneg t)
      linarith only [h, abs_nonneg t, abs_nonneg (2 * Real.pi * v)]
    have h :=
      (div_le_div_of_nonneg_left hnum hp hden).trans
        (div_le_div_of_nonneg_right (by linarith only [hC, hD] : 2 * C + D ≤ 24 * C + 4 * D) hp.le)
    linarith only [h, hterm, hquad]

/-- With height H^5 and width H^(-2), the reciprocal and quartic terms
scale as H^(-3). The nonnegative quadratic coefficient E can cover either
the interior or the boundary since H^(-4) is smaller for H at least one. -/
theorem cgl_poisson_error_power_le {H C D E : ℝ} (hH : 1 ≤ H) (hE : 0 ≤ E) :
    (24 * C + 4 * D) / (H ^ 5 * (H ^ 2)⁻¹) + 8 * C * H ^ 5 * ((H ^ 2)⁻¹) ^ 4 + E * ((H ^ 2)⁻¹) ^ 2 ≤
      (32 * C + 4 * D + E) / H ^ 3 := by
  have hp := zero_lt_one.trans_le hH
  have h₃ : H ^ 5 * (H ^ 2)⁻¹ = H ^ 3 := by rw [← pow_sub₀ H hp.ne' (by decide : 2 ≤ 5)]
  have h₄ : H ^ 5 * ((H ^ 2)⁻¹) ^ 4 = (H ^ 3)⁻¹ := by
    rw [inv_pow, ← pow_mul, ← inv_inv (H ^ 5), ← mul_inv_rev, ←
      pow_sub₀ H hp.ne' (by decide : 5 ≤ 2 * 4)]
  have h := div_le_div_of_nonneg_left hE (pow_pos hp 3) (pow_le_pow_right₀ hH (by decide : 3 ≤ 4))
  rw [h₃, mul_assoc (8 * C), h₄, inv_pow, ← pow_mul, ← div_eq_mul_inv E]
  exact (add_le_add le_rfl h).trans_eq (by ring)

/-- For fifth-root height at least two, the power choice of local width
lies in the admissible stationary-band range. -/
theorem cgl_poisson_power_width {H : ℝ} (hH : 2 ≤ H) : 0 < (H ^ 2)⁻¹ ∧ (H ^ 2)⁻¹ ≤ 1 / 4 := by
  have hpos : 0 < H := zero_lt_two.trans_le hH
  have hsq : (2 : ℝ) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ zero_le_two hH 2
  exact
    ⟨inv_pos.mpr (pow_pos hpos _), by
      rw [← one_div]
      exact
        div_le_div_of_nonneg_left zero_le_one (by norm_num only)
          (by
            norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num only] at hsq
            exact hsq)⟩

/-- Choose the stationary-phase width from the absolute height difference.
The floor of 32 makes the width at most one quarter even at zero height. -/
noncomputable def cgl_poisson_width (t : ℝ) : ℝ :=
  (((max 32 |t|) ^ (1 / 5 : ℝ)) ^ (2 : ℕ))⁻¹

/-- The adaptive width is positive and admissible for every sample-pair height. -/
theorem cgl_poisson_width_bounds (t : ℝ) :
    0 < cgl_poisson_width t ∧ cgl_poisson_width t ≤ 1 / 4 := by
  have h : (2 : ℝ) ≤ (max 32 |t|) ^ (1 / 5 : ℝ) := by
    calc
      _ = ((2 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) := by
        rw [← Real.rpow_natCast_mul zero_le_two]
        norm_num only [Nat.cast_ofNat, show (5 : ℝ) * (1 / 5) = 1 by norm_num only, Real.rpow_one]
      _ ≤ _ :=
        Real.rpow_le_rpow (pow_nonneg zero_le_two _)
          (by simpa only [show (2 : ℝ) ^ (5 : ℕ) = 32 by norm_num only] using le_max_left 32 |t|)
          (by norm_num only)
  exact cgl_poisson_power_width h

/-- For height at least 32, the adaptive width gives a power-saving envelope
with denominator equal to the absolute height raised to the power three fifths. -/
theorem cgl_poisson_width_error_le {t C D : ℝ} (ht : 32 ≤ |t|) (hD : 0 ≤ D) :
    (24 * C + 4 * D) / (|t| * cgl_poisson_width t) + 8 * C * |t| * cgl_poisson_width t ^ 4 +
        16 * D * cgl_poisson_width t ^ 2 ≤
      (32 * C + 20 * D) / |t| ^ (3 / 5 : ℝ) := by
  let H := |t| ^ (1 / 5 : ℝ)
  have hH : 1 ≤ H := Real.one_le_rpow (by linarith only [ht]) (by norm_num only)
  have hpow (n : ℕ) : H ^ n = |t| ^ ((1 / 5 : ℝ) * n) := by
    dsimp only [H]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t)]
  have h₅ : H ^ 5 = |t| := by
    rw [hpow]
    norm_num only [Nat.cast_ofNat, show (1 / 5 : ℝ) * 5 = 1 by norm_num only, Real.rpow_one]
  have h₃ : H ^ 3 = |t| ^ (3 / 5 : ℝ) := by
    rw [hpow]
    congr 1
    norm_num only
  rw [cgl_poisson_width, max_eq_right ht]
  change
    (24 * C + 4 * D) / (|t| * (H ^ 2)⁻¹) + 8 * C * |t| * ((H ^ 2)⁻¹) ^ 4 +
        16 * D * ((H ^ 2)⁻¹) ^ 2 ≤
      _
  have h :=
    cgl_poisson_error_power_le (C := C) (D := D) hH
      (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 16) hD)
  rw [h₅, h₃] at h
  exact h.trans_eq (by ring)

/-- Bound the energy of a kernel from pointwise nonnegative main and error bounds.
The two arrays are kept separate in the Euclidean norm by Cauchy–Schwarz. -/
private theorem cgl_energy_split {ι : Type*} [Fintype ι] (J : ι → ι → ℂ) (A E : ι → ι → ℝ)
    (h : ∀ i j, ‖J i j‖ ≤ A i j + E i j) :
    (∑ i, ∑ j, ‖J i j‖ ^ 2) ≤
      (Real.sqrt (∑ i, ∑ j, A i j ^ 2) + Real.sqrt (∑ i, ∑ j, E i j ^ 2)) ^ 2 := by
  have hcross :=
    Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (ι × ι)) (fun p ↦ A p.1 p.2)
      (fun p ↦ E p.1 p.2)
  rw [← Finset.univ_product_univ] at hcross
  simp only [Finset.sum_product] at hcross
  have hmain : 0 ≤ ∑ i, ∑ j, A i j ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)
  have herr : 0 ≤ ∑ i, ∑ j, E i j ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (E i j)
  calc
    _ ≤ ∑ i, ∑ j, (A i j + E i j) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
    _ = (∑ i, ∑ j, A i j ^ 2) + 2 * (∑ i, ∑ j, A i j * E i j) + ∑ i, ∑ j, E i j ^ 2 := by
      simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    _ ≤ _ := by
      rw [add_sq, Real.sq_sqrt hmain, Real.sq_sqrt herr]
      rw [mul_assoc (2 : ℝ)]
      exact
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcross (Nat.ofNat_nonneg 2)))
          le_rfl

/-- Write the stationary center at a signed integer frequency in terms of its
positive magnitude. The chosen sign is opposite to the height. -/
theorem cgl_signed_stationary_center {q n : ℕ} {L t : ℝ} :
    -t / (2 * Real.pi * (L * (((if 0 < t then -(n : ℤ) else (n : ℤ)) : ℤ) / (q : ℝ)))) =
      (q : ℝ) * |t| / (2 * Real.pi * L * n) := by
  by_cases ht : 0 < t
  · simp only [ite_eq_left ht, Int.cast_neg, Int.cast_natCast, abs_of_pos ht, div_eq_mul_inv,
      mul_inv_rev, inv_inv, mul_neg, inv_neg]
    ring
  · simp only [ite_eq_right ht, Int.cast_natCast, abs_of_nonpos (le_of_not_gt ht), div_eq_mul_inv,
      mul_inv_rev, inv_inv]
    ring

/-- The Fresnel factor in the stationary main term has norm
`sqrt (2π / |t|)`, independent of the frequency. -/
theorem cgl_fresnel_factor_norm (t : ℝ) :
    ‖((Real.pi : ℂ) / (-(Complex.I * (t : ℂ)) / 2)) ^ (1 / 2 : ℂ)‖ =
      Real.sqrt (2 * Real.pi / |t|) := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.norm_cpow_real, ←
    Real.sqrt_eq_rpow, norm_div, norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2), div_div_eq_mul_div, mul_comm Real.pi]

/-- Factor the Fresnel norm out of the signed stationary Fourier main term.
The remaining positive-frequency sum has amplitude `y * w(y)^2` at the reciprocal center. -/
theorem cgl_poisson_main_norm {q : ℕ} {L t : ℝ} (S : Finset ℕ) (a : ℤ → ℂ) (w : ℝ → ℝ) :
    let k (n : ℕ) : ℤ := if 0 < t then -(n : ℤ) else (n : ℤ)
    let y (n : ℕ) := -t / (2 * Real.pi * (L * ((k n : ℝ) / q)))
    let Y (n : ℕ) := (q : ℝ) * |t| / (2 * Real.pi * L * n)
    let G := ((Real.pi : ℂ) / (-(Complex.I * (t : ℂ)) / 2)) ^ (1 / 2 : ℂ)
    let p (n : ℕ) := Complex.exp ((t * Real.log n : ℝ) * Complex.I)
    ‖∑ n ∈ S, a (k n) * (y n : ℂ) * ((w (y n) ^ 2 : ℝ) * G) * p n‖ =
      Real.sqrt (2 * Real.pi / |t|) * ‖∑ n ∈ S, a (k n) * (Y n : ℂ) * (w (Y n) ^ 2 : ℝ) * p n‖ := by
  intro k y Y G p
  have hsum :
    (∑ n ∈ S, a (k n) * (y n : ℂ) * ((w (y n) ^ 2 : ℝ) * G) * p n) =
      (∑ n ∈ S, a (k n) * (Y n : ℂ) * (w (Y n) ^ 2 : ℝ) * p n) * G := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hy : y n = Y n := cgl_signed_stationary_center (q := q) (n := n) (L := L) (t := t)
    rw [hy]
    ac_rfl
  have hG : ‖G‖ = Real.sqrt (2 * Real.pi / |t|) := cgl_fresnel_factor_norm t
  rw [hsum, norm_mul, hG]
  exact mul_comm _ _

/-- The stationary amplitude `x * w(x)^2` has derivative bounded by
`C + 2 * D` on the center interval when the squared cutoff and its derivative
have bounds `C` and `D`. -/
theorem cgl_stationary_amplitude_sub_le (w : ℝ → ℝ) (w' : ℝ → ℂ) {C D x z : ℝ}
    (hx : x ∈ Set.Icc 1 2) (hz : z ∈ Set.Icc 1 2)
    (hw : ∀ y ∈ Set.Icc 1 2, HasDerivAt (fun u ↦ Complex.ofReal (w u ^ 2)) (w' y) y)
    (hamp : ∀ y ∈ Set.Icc 1 2, ‖Complex.ofReal (w y ^ 2)‖ ≤ C)
    (hder : ∀ y ∈ Set.Icc 1 2, ‖w' y‖ ≤ D) :
    ‖(z : ℂ) * (w z ^ 2 : ℝ) - (x : ℂ) * (w x ^ 2 : ℝ)‖ ≤ (C + 2 * D) * |z - x| := by
  rw [← Real.norm_eq_abs]
  apply
    (convex_Icc (1 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun y : ℝ ↦
      (y : ℂ) * (w y ^ 2 : ℝ)) (f' := fun y : ℝ ↦ (y : ℂ) * w' y + (w y ^ 2 : ℝ)) _ _ hx hz
  · intro y hy
    have h := ((hasDerivAt_id y).smul (hw y hy)).hasDerivWithinAt (s := Set.Icc 1 2)
    change
      HasDerivWithinAt (fun u : ℝ ↦ u • Complex.ofReal (w u ^ 2))
        (y • w' y + (1 : ℝ) • Complex.ofReal (w y ^ 2)) (Set.Icc 1 2) y at h
    simpa only [Complex.real_smul, one_smul] using h
  · intro y hy
    calc
      _ ≤ ‖(y : ℂ) * w' y‖ + ‖Complex.ofReal (w y ^ 2)‖ := norm_add_le _ _
      _ ≤ 2 * D + C :=
        add_le_add
          (by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hy.1)]
            exact mul_le_mul hy.2 (hder y hy) (norm_nonneg _) zero_le_two)
          (hamp y hy)
      _ = _ := add_comm _ _

/-- Replace the stationary amplitude along a decreasing sequence of centers
by a uniform bound on the unweighted prefix sums, using summation by parts. -/
theorem cgl_stationary_amplitude_sum_le (w : ℝ → ℝ) (w' : ℝ → ℂ) (y : ℕ → ℝ) (a : ℕ → ℂ) {C D B : ℝ}
    {N : ℕ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B) (hy : ∀ n ≤ N, y n ∈ Set.Icc 1 2)
    (hmono : ∀ n < N, y (n + 1) ≤ y n)
    (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt (fun u ↦ Complex.ofReal (w u ^ 2)) (w' x) x)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖Complex.ofReal (w x ^ 2)‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D)
    (hprefix : ∀ n ≤ N + 1, ‖∑ k ∈ Finset.range n, a k‖ ≤ B) :
    ‖∑ n ∈ Finset.range (N + 1), a n * ((y n : ℂ) * (w (y n) ^ 2 : ℝ))‖ ≤ (3 * C + 2 * D) * B := by
  let v (n : ℕ) := (y n : ℂ) * (w (y n) ^ 2 : ℝ)
  have he : ‖v N‖ ≤ 2 * C := by
    have h := hy N le_rfl
    rw [show ‖v N‖ = y N * ‖Complex.ofReal (w (y N) ^ 2)‖
        by
        dsimp only [v]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans h.1)]]
    exact mul_le_mul h.2 (hamp _ h) (norm_nonneg _) zero_le_two
  have hv : (∑ n ∈ Finset.range N, ‖v (n + 1) - v n‖) ≤ C + 2 * D := by
    calc
      _ ≤ ∑ n ∈ Finset.range N, (C + 2 * D) * (y n - y (n + 1)) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn' := Finset.mem_range.mp hn
        have h := cgl_stationary_amplitude_sub_le w w' (hy n hn'.le) (hy (n + 1) hn') hw hamp hder
        rwa [abs_of_nonpos (sub_nonpos.mpr (hmono n hn')), neg_sub] at h
      _ = (C + 2 * D) * (y 0 - y N) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
      _ ≤ _ := by
        have hh : y 0 - y N ≤ 1 := by linarith only [(hy 0 (Nat.zero_le _)).2, (hy N le_rfl).1]
        exact
          (mul_le_mul_of_nonneg_left hh (add_nonneg hC (mul_nonneg zero_le_two hD))).trans_eq
            (mul_one _)
  change ‖∑ n ∈ Finset.range (N + 1), a n * v n‖ ≤ _
  simp only [← smul_eq_mul]
  rw [Finset.sum_range_by_parts', Nat.add_sub_cancel]
  simp only [smul_eq_mul]
  have ht : B * (2 * C) + B * (C + 2 * D) = (3 * C + 2 * D) * B := by ring
  rw [← ht]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (hprefix _ le_rfl) he (norm_nonneg _) hB
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ n ∈ Finset.range N, B * ‖v (n + 1) - v n‖ := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        rw [norm_mul]
        exact
          mul_le_mul_of_nonneg_right (hprefix _ (Nat.le_succ_of_le (Finset.mem_range.mp hn)))
            (norm_nonneg _)
      _ ≤ B * (C + 2 * D) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hv hB

/-- Apply the stationary amplitude bound on a positive frequency interval
starting at `m`, where the centers are proportional to inverse frequency. -/
theorem cgl_reciprocal_amplitude_sum_le (w : ℝ → ℝ) (w' : ℝ → ℂ) (a : ℕ → ℂ) {s C D B : ℝ} {m N : ℕ}
    (hs : 0 ≤ s) (hm : 0 < m) (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hy : ∀ n ≤ N, s / ((m + n : ℕ) : ℝ) ∈ Set.Icc 1 2)
    (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt (fun u ↦ Complex.ofReal (w u ^ 2)) (w' x) x)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖Complex.ofReal (w x ^ 2)‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D)
    (hprefix : ∀ n ≤ N + 1, ‖∑ k ∈ Finset.range n, a (m + k)‖ ≤ B) :
    let y (n : ℕ) := s / ((m + n : ℕ) : ℝ)
    ‖∑ n ∈ Finset.range (N + 1), a (m + n) * ((y n : ℂ) * (w (y n) ^ 2 : ℝ))‖ ≤
      (3 * C + 2 * D) * B := by
  intro y
  refine
    cgl_stationary_amplitude_sum_le w w' y (fun n ↦ a (m + n)) hC hD hB hy ?_ hw hamp hder hprefix
  intro n _
  exact
    div_le_div_of_nonneg_left hs (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le hm (Nat.le_add_right _ _)))
      (Nat.cast_le.mpr (Nat.add_le_add_left (Nat.le_succ n) m))

/-- Remove the stationary amplitude on a finite positive-frequency support.
Frequencies missing from its interval hull are filled with zero coefficients, so
the only required prefix bounds are for the original support. -/
theorem cgl_supported_amplitude_sum_le (w : ℝ → ℝ) (w' : ℝ → ℂ) (S : Finset ℕ) (a : ℕ → ℂ)
    {s C D B : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hS : ∀ n ∈ S, 0 < n ∧ s / (n : ℝ) ∈ Set.Icc 1 2)
    (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt (fun u ↦ Complex.ofReal (w u ^ 2)) (w' x) x)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖Complex.ofReal (w x ^ 2)‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D)
    (hprefix : ∀ b : ℕ, ‖∑ n ∈ S.filter (fun n ↦ n < b), a n‖ ≤ B) :
    let y (n : ℕ) := s / (n : ℝ)
    ‖∑ n ∈ S, a n * ((y n : ℂ) * (w (y n) ^ 2 : ℝ))‖ ≤ (3 * C + 2 * D) * B := by
  intro y
  by_cases hne : S.Nonempty
  · let m := S.min' hne
    let b := S.max' hne
    let N := b - m
    let a₀ (n : ℕ) := if n ∈ S then a n else 0
    have hm := S.min'_mem hne
    have hb := S.max'_mem hne
    have hmpos := (hS m hm).1
    have hmb : m ≤ b := S.min'_le b hb
    have hb' : m + N = b := Nat.add_sub_of_le hmb
    have hy (n : ℕ) (hn : n ≤ N) : y (m + n) ∈ Set.Icc 1 2 := by
      have hn₁ : m ≤ m + n := Nat.le_add_right _ _
      have hn₂ : m + n ≤ b := (Nat.add_le_add_left hn m).trans_eq hb'
      exact
        ⟨(hS b hb).2.1.trans
            (div_le_div_of_nonneg_left hs (Nat.cast_pos.mpr (hmpos.trans_le hn₁))
              (Nat.cast_le.mpr hn₂)),
          (div_le_div_of_nonneg_left hs (Nat.cast_pos.mpr hmpos) (Nat.cast_le.mpr hn₁)).trans
            (hS m hm).2.2⟩
    have hp (z : ℕ) : ‖∑ k ∈ Finset.range z, a₀ (m + k)‖ ≤ B := by
      have he : S.filter (fun n ↦ n < m + z) = (Finset.Ico m (m + z)).filter (· ∈ S) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨fun h ↦ ⟨⟨S.min'_le n h.1, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩
      have h := hprefix (m + z)
      rw [he, Finset.sum_filter, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h
      exact h
    have h :=
      cgl_reciprocal_amplitude_sum_le w w' a₀ hs hmpos hC hD hB hy hw hamp hder (fun z _ ↦ hp z)
    have hsum :
      (∑ n ∈ S, a n * ((y n : ℂ) * (w (y n) ^ 2 : ℝ))) =
        ∑ n ∈ Finset.Ico m (m + (N + 1)), a₀ n * ((y n : ℂ) * (w (y n) ^ 2 : ℝ)) := by
      have hsub : S ⊆ Finset.Ico m (m + (N + 1)) := by
        intro n hn
        rw [← Nat.add_assoc, hb']
        exact Finset.mem_Ico.mpr ⟨S.min'_le n hn, Nat.lt_succ_of_le (S.le_max' n hn)⟩
      calc
        _ = ∑ n ∈ S, a₀ n * ((y n : ℂ) * (w (y n) ^ 2 : ℝ)) :=
          Finset.sum_congr rfl fun n hn ↦ by rw [show a₀ n = a n from ite_eq_left hn]
        _ = _ :=
          Finset.sum_subset hsub fun n _ hn ↦ by rw [show a₀ n = 0 from ite_eq_right hn, zero_mul]
    rw [hsum, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    exact h
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
    exact mul_nonneg (add_nonneg (mul_nonneg (by norm_num only) hC) (mul_nonneg zero_le_two hD)) hB

/-- Apply the prefix-sum bound on the actual truncated Poisson frequency band.
The real band inequalities put every reciprocal center in the cutoff interval. -/
theorem cgl_poisson_band_amplitude_le {q : ℕ} [NeZero q] {L t δ C D B : ℝ} (hL : 0 < L) (ht : t ≠ 0)
    (hδ : 0 < δ) (hδ₄ : δ ≤ 1 / 4) (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B) (w : ℝ → ℝ) (w' : ℝ → ℂ)
    (V : Finset ℤ) (a : ℕ → ℂ)
    (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt (fun u ↦ Complex.ofReal (w u ^ 2)) (w' x) x)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖Complex.ofReal (w x ^ 2)‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    let lo := (q : ℝ) * |t| / (2 * Real.pi * L * (2 - 2 * δ))
    let hi := (q : ℝ) * |t| / (2 * Real.pi * L * (1 + 2 * δ))
    let S :=
      ((V.filter (fun k : ℤ ↦ t * ((k : ℝ) / q) < 0)).image Int.natAbs).filter
        (fun n : ℕ ↦ lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ hi)
    let y (n : ℕ) := (q : ℝ) * |t| / (2 * Real.pi * L * n)
    (∀ b : ℕ, ‖∑ n ∈ S.filter (fun n ↦ n < b), a n‖ ≤ B) →
      ‖∑ n ∈ S, a n * ((y n : ℂ) * (w (y n) ^ 2 : ℝ))‖ ≤ (3 * C + 2 * D) * B := by
  intro lo hi S y hprefix
  let s := (q : ℝ) * |t| / (2 * Real.pi * L)
  have hs : 0 < s := by
    dsimp only [s]
    exact
      div_pos (mul_pos (Nat.cast_pos.mpr (NeZero.pos q)) (abs_pos.mpr ht))
        (mul_pos (mul_pos zero_lt_two Real.pi_pos) hL)
  have hlo : lo = s / (2 - 2 * δ) := by
    dsimp only [lo, s]; rw [div_div]
  have hhi : hi = s / (1 + 2 * δ) := by
    dsimp only [hi, s]; rw [div_div]
  have hS (n : ℕ) (hn : n ∈ S) : 0 < n ∧ s / (n : ℝ) ∈ Set.Icc 1 2 := by
    have hb := (Finset.mem_filter.mp hn).2
    rw [hlo, hhi] at hb
    have hl : 0 < 2 - 2 * δ := by linarith only [hδ₄]
    have hh : 0 < 1 + 2 * δ := by linarith only [hδ]
    have hp := (div_pos hs hl).trans_le hb.1
    refine ⟨Nat.cast_pos.mp hp, ⟨?_, ?_⟩⟩
    · have he := (le_div_iff₀ hh).mp hb.2
      apply (le_div_iff₀ hp).mpr
      nlinarith only [he, mul_nonneg hp.le hδ.le]
    · have he := (div_le_iff₀ hl).mp hb.1
      apply (div_le_iff₀ hp).mpr
      nlinarith only [he, mul_nonneg hp.le hδ.le]
  have he (n : ℕ) : s / (n : ℝ) = y n := by
    dsimp only [s, y]; rw [div_div]
  simpa only [he] using
    cgl_supported_amplitude_sum_le w w' S a hs.le hC hD hB hS hw hamp hder hprefix

/-- Bound the squared energy of finite nonzero Poisson blocks over all sample pairs.
The estimate keeps separate the energy of the stationary Dirichlet polynomials and that of the
weighted approximation errors. Small height differences use a direct Fourier bound. -/
theorem cgl_poisson_dirichlet_energy {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (χ : ι → DirichletCharacter ℂ q) (t : ι → ℝ) (w : ℝ → ℝ) (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0)
    (hc : Continuous w) (h₁ : w 1 = 0) (h₂ : w 2 = 0) {L C D : ℝ} (hL : 0 < L) (δ : ι → ι → ℝ)
    (hδ : ∀ i j, 0 < δ i j) (hδ₄ : ∀ i j, δ i j ≤ 1 / 4) (f : ι → ι → SchwartzMap ℝ ℂ)
    (hf :
      ∀ i j x,
        f i j x = (w (x / L) ^ 2 : ℝ) * Complex.exp ((-((t i - t j) * Real.log x) : ℝ) * Complex.I))
    (w' : ℝ → ℂ) (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt (fun y ↦ Complex.ofReal (w y ^ 2)) (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc 1 2)) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖Complex.ofReal (w x ^ 2)‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) (V : Finset ℤ) (hV : ∀ k ∈ V, k ≠ 0) :
    let d (i j : ι) := t i - t j
    let a (i j : ι) (k : ℤ) :=
      ((q : ℂ)⁻¹) * gaussSum (χ i * (χ j)⁻¹) (ZMod.stdAddChar.mulShift (k : ZMod q))
    let ξ (k : ℤ) := (k : ℝ) / q
    let y (i j : ι) (n : ℕ) := (q : ℝ) * |d i j| / (2 * Real.pi * L * n)
    let lo (i j : ι) := (q : ℝ) * |d i j| / (2 * Real.pi * L * (2 - 2 * δ i j))
    let hi (i j : ι) := (q : ℝ) * |d i j| / (2 * Real.pi * L * (1 + 2 * δ i j))
    let S (i j : ι) :=
      ((V.filter (fun k ↦ d i j * ξ k < 0)).image Int.natAbs).filter
        (fun n : ℕ ↦ lo i j ≤ (n : ℝ) ∧ (n : ℝ) ≤ hi i j)
    let J (i j : ι) := ∑ k ∈ V, a i j k * (FourierTransform.fourier (f i j) : ℝ → ℂ) (ξ k)
    let P (i j : ι) :=
      if 32 ≤ |d i j| then
        L *
          (Real.sqrt (2 * Real.pi / |d i j|) *
            ‖∑ n ∈ S i j,
                a i j (if 0 < d i j then -(n : ℤ) else (n : ℤ)) * (y i j n : ℂ) *
                  (w (y i j n) ^ 2 : ℝ) *
                  Complex.exp ((d i j * Real.log n : ℝ) * Complex.I)‖)
      else 0
    let F (i j : ι) :=
      (∑ k ∈ V, ‖a i j k‖) *
        (L *
          (if 32 ≤ |d i j| then
            (24 * C + 4 * D) / (|d i j| * δ i j) + 8 * C * |d i j| * (δ i j) ^ 4 +
              16 * D * (δ i j) ^ 2
          else (12 * C + D) / Real.sqrt (max 1 |d i j|)))
    (∑ i, ∑ j, ‖J i j‖ ^ 2) ≤
      (Real.sqrt (∑ i, ∑ j, P i j ^ 2) + Real.sqrt (∑ i, ∑ j, F i j ^ 2)) ^ 2 := by
  intro d a ξ y lo hi S J P F
  refine cgl_energy_split J P F fun i j ↦ ?_
  by_cases ht : 32 ≤ |d i j|
  · have hn : d i j ≠ 0 := by
      intro he
      rw [he, abs_zero] at ht
      norm_num only at ht
    have hpoint :=
      cgl_poisson_dirichlet_norm_le w hz hc h₁ h₂ hL (hδ i j) (hδ₄ i j) (f i j) (hf i j) w' hw hw'
        hC hD hamp hder V hV (χ i * (χ j)⁻¹)
    have hp := cgl_poisson_main_norm (q := q) (L := L) (t := d i j) (S i j) (a i j) w
    dsimp only at hp hpoint
    rw [show _ = _ from hp] at hpoint
    dsimp only [P, F]
    simp only [ht, ite_true]
    refine hpoint.trans (add_le_add le_rfl ?_)
    rw [Finset.sum_mul]
    exact
      Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (cgl_poisson_error_height_le hL.le hn (hδ i j) (hδ₄ i j) hC hD)
          (norm_nonneg _)
  · dsimp only [P, F, J]
    rw [ite_eq_right ht, ite_eq_right ht, zero_add, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul]
    exact
      mul_le_mul_of_nonneg_left
        (scaled_phase_fourier_height_le w hz hL (d i j) (ξ k) (f i j) (hf i j) w' hw hw' hC hD hamp
          hder)
        (norm_nonneg _)

/-- For nonnegative amplitude and derivative bounds, the linear height
coefficient is nonnegative. The Fourier estimates multiply this coefficient
by a positive scale or divide it by a square root. -/
private theorem smooth_height_nonneg {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) : 0 ≤ 12 * C + D := by
  exact add_nonneg (mul_nonneg (by norm_num only) hC) hD

/-- Bound the finite Poisson energy while retaining the reciprocal height-difference
weight for every sample pair, including pairs at equal heights. -/
theorem scaled_poisson_height_energy {q M : ℕ} [NeZero q] (hq : Squarefree q) {ι : Type*}
    [Fintype ι] (χ : ι → DirichletCharacter ℂ q) (t : ι → ℝ) (w : ℝ → ℝ)
    (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) {L C D : ℝ} (hL : 0 < L) (f : ι → ι → SchwartzMap ℝ ℂ)
    (hf :
      ∀ i j x,
        f i j x = (w (x / L) ^ 2 : ℝ) * Complex.exp ((-((t i - t j) * Real.log x) : ℝ) * Complex.I))
    (w' : ℝ → ℂ) (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt (fun y ↦ Complex.ofReal (w y ^ 2)) (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc 1 2)) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖Complex.ofReal (w x ^ 2)‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) (U : Finset ℤ) (hU : ∀ k ∈ U, k ≠ 0 ∧ k.natAbs ≤ M) :
    let d (i j : ι) := (χ i * (χ j)⁻¹).conductor
    let A (i j : ι) :=
      ∑ k ∈ U,
        ((q : ℝ)⁻¹ : ℝ) •
          ((FourierTransform.fourier (f i j) : ℝ → ℂ) ((k : ℝ) / q) *
            gaussSum (χ i * (χ j)⁻¹) (ZMod.stdAddChar.mulShift (k : ZMod q)))
    (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤
      (q : ℝ)⁻¹ ^ 2 *
        ∑ i,
          ∑ j,
            (d i j : ℝ) *
              ((L * (12 * C + D) * (2 * (M * (q / d i j).divisors.card) : ℕ)) ^ 2 /
                max 1 |t i - t j|) := by
  intro d A
  refine (squarefree_poisson_block_energy hq χ f U).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine
    Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (d i j))
  let B := L * ((12 * C + D) / Real.sqrt (max 1 |t i - t j|))
  have h :=
    signed_weighted_fourier_sum_le (Nat.div_dvd_of_dvd (χ i * (χ j)⁻¹).conductor_dvd_level) (f i j)
      U hU
      (show 0 ≤ B by
        exact mul_nonneg hL.le (div_nonneg (smooth_height_nonneg hC hD) (Real.sqrt_nonneg _)))
      (fun k _ ↦
        scaled_phase_fourier_height_le w hz hL (t i - t j) ((k : ℝ) / q) (f i j) (hf i j) w' hw hw'
          hC hD hamp hder)
  refine
    (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ ↦ mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) h
          2).trans_eq
      ?_
  dsimp only [B]
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_pow,
    Real.sq_sqrt (zero_le_one.trans (le_max_left _ _))]

/-- The clipped reciprocal of an integer height is nonnegative since the
maximum is at least one. This controls terms added to a finite height sum. -/
private theorem clipped_height_nonneg (k : ℤ) : 0 ≤ (max 1 |(k : ℝ)|)⁻¹ := by
  exact inv_nonneg.mpr (zero_le_one.trans (le_max_left _ _))

/-- For positive spacing the weighted sum of clipped reciprocals over any
finite set of heights is nonnegative. It can thus multiply a conductor bound. -/
private theorem separated_sum_nonneg {u : ℝ} (hu : 0 < u) (S : Finset ℤ) :
    0 ≤ (1 + u⁻¹) * ∑ k ∈ S, (max 1 |(k : ℝ)|)⁻¹ := by
  exact
    mul_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr hu.le))
      (Finset.sum_nonneg fun k _ ↦ clipped_height_nonneg k)

/-- A separated finite set of heights in a window of radius R has reciprocal-height
mass bounded by a finite harmonic sum over the integer bins of width u. -/
theorem separated_height_reciprocal_le {ι : Type*} (U : Finset ι) (t : ι → ℝ) (a : ℝ) {u R : ℝ}
    (hu : 0 < u) (hwindow : ∀ i ∈ U, |t i - a| ≤ R)
    (hsep : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → u ≤ |t i - t j|) :
    let N : ℤ := ⌈R / u + 1⌉
    (∑ i ∈ U, (max 1 |t i - a|)⁻¹) ≤ (1 + u⁻¹) * ∑ k ∈ Finset.Icc (-N) N, (max 1 |(k : ℝ)|)⁻¹ := by
  classical
  intro N
  let g (i : ι) := ⌊(t i - a) / u⌋
  have hi : Set.InjOn g U := by
    intro i hi j hj he
    by_contra hne
    have hl (k : ι) : (g k : ℝ) * u ≤ t k - a := (le_div_iff₀ hu).mp (Int.floor_le _)
    have hh (k : ι) : t k - a < ((g k : ℝ) + 1) * u := (div_lt_iff₀ hu).mp (Int.lt_floor_add_one _)
    have h₁ := hl i
    have h₂ := hh i
    rw [he] at h₁ h₂
    exact
      (not_lt_of_ge (hsep i hi j hj hne))
        (abs_lt.mpr ⟨by linarith only [h₁, hh j], by linarith only [h₂, hl j]⟩)
  have hg (i : ι) : |(g i : ℝ)| ≤ |t i - a| / u + 1 := by
    have hl := Int.floor_le ((t i - a) / u)
    have hh := Int.lt_floor_add_one ((t i - a) / u)
    have he : |(t i - a) / u| = |t i - a| / u := by rw [abs_div, abs_of_pos hu]
    exact
      abs_le.mpr
        ⟨by linarith only [hh, neg_abs_le ((t i - a) / u), he], by
          linarith only [hl, le_abs_self ((t i - a) / u), he]⟩
  have hsub : U.image g ⊆ Finset.Icc (-N) N := by
    intro k hk
    obtain ⟨i, hiU, rfl⟩ := Finset.mem_image.mp hk
    have hb : |(g i : ℝ)| ≤ (N : ℝ) :=
      (hg i).trans
        ((add_le_add_left (div_le_div_of_nonneg_right (hwindow i hiU) hu.le) 1).trans
          (Int.le_ceil _))
    obtain ⟨hl, hh⟩ := abs_le.mp hb
    have hl' : ((-N : ℤ) : ℝ) ≤ (g i : ℝ) := by simpa only [Int.cast_neg] using hl
    exact Finset.mem_Icc.mpr ⟨Int.cast_le.mp hl', Int.cast_le.mp hh⟩
  have hp (i : ι) : (max 1 |t i - a|)⁻¹ ≤ (1 + u⁻¹) * (max 1 |(g i : ℝ)|)⁻¹ := by
    have h₀ : 0 ≤ u⁻¹ := inv_nonneg.mpr hu.le
    have hb : max 1 |(g i : ℝ)| ≤ (1 + u⁻¹) * max 1 |t i - a| := by
      apply max_le
      · exact one_le_mul_of_one_le_of_one_le (by linarith only [h₀]) (le_max_left _ _)
      · refine (hg i).trans ?_
        rw [div_eq_mul_inv, add_mul]
        have hl := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) |t i - a|) h₀
        linarith only [hl, le_max_left (1 : ℝ) |t i - a|]
    rw [← one_div, ← div_eq_mul_inv]
    exact
      (div_le_div_iff₀ (zero_lt_one.trans_le (le_max_left _ _))
            (zero_lt_one.trans_le (le_max_left _ _))).mpr
        (by simpa only [one_mul] using hb)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ ↦ hp i).trans ?_
  calc
    _ = ∑ k ∈ U.image g, (1 + u⁻¹) * (max 1 |(k : ℝ)|)⁻¹ := (Finset.sum_image hi).symm
    _ ≤ _ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
        mul_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr hu.le)) (clipped_height_nonneg k)

/-- Summing the harmonic bound over the character fibers costs one factor for
the number of distinct characters in the selected set of samples. -/
theorem character_height_reciprocal_le {ι G : Type*} [DecidableEq G] (U : Finset ι) (χ : ι → G)
    (t : ι → ℝ) (a : ℝ) {u R : ℝ} (hu : 0 < u) (hwindow : ∀ i ∈ U, |t i - a| ≤ R)
    (hsep : ∀ i ∈ U, ∀ j ∈ U, χ i = χ j → i ≠ j → u ≤ |t i - t j|) :
    let N : ℤ := ⌈R / u + 1⌉
    (∑ i ∈ U, (max 1 |t i - a|)⁻¹) ≤
      (U.image χ).card * ((1 + u⁻¹) * ∑ k ∈ Finset.Icc (-N) N, (max 1 |(k : ℝ)|)⁻¹) := by
  intro N
  rw [←
    Finset.sum_fiberwise_of_maps_to (s := U) (t := U.image χ) (g := χ)
      (fun i hi ↦ Finset.mem_image.mpr ⟨i, hi, rfl⟩) (fun i ↦ (max 1 |t i - a|)⁻¹)]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine
    Finset.sum_le_sum fun c _ ↦
      separated_height_reciprocal_le _ t a hu (fun i hi ↦ hwindow i (Finset.mem_filter.mp hi).1) ?_
  intro i hi j hj hne
  obtain ⟨hiU, hic⟩ := Finset.mem_filter.mp hi
  obtain ⟨hjU, hjc⟩ := Finset.mem_filter.mp hj
  exact hsep i hiU j hjU (hic.trans hjc.symm) hne

/-- For a fixed reference character, the distinct characters with quotient
conductor d inject into the character group modulo d. -/
theorem quotient_conductor_character_card {q d : ℕ} [NeZero q] (hd : d ∣ q)
    (χ₀ : DirichletCharacter ℂ q) (V : Finset (DirichletCharacter ℂ q))
    (hV : ∀ ψ ∈ V, (χ₀ * ψ⁻¹).conductor = d) : V.card ≤ d.totient := by
  classical
  have h (ψ : V) :
    ∃ ρ : DirichletCharacter ℂ d, DirichletCharacter.changeLevel hd ρ = χ₀ * ψ.val⁻¹ := by
    have hm :=
      (DirichletCharacter.mem_conductorSet_iff_conductor_dvd (χ₀ * ψ.val⁻¹) hd).mpr
        (dvd_of_eq (hV ψ.val ψ.property))
    exact ⟨hm.choose_spec.choose, hm.choose_spec.choose_spec.symm⟩
  let g (ψ : V) := (h ψ).choose
  have hg : Function.Injective g := fun x y he ↦
    Subtype.ext
      (inv_injective
        (mul_left_cancel
          (((h x).choose_spec.symm.trans (congrArg (DirichletCharacter.changeLevel hd) he)).trans
            (h y).choose_spec)))
  let _ : NeZero d := ⟨fun h ↦ NeZero.ne q (Nat.eq_zero_of_zero_dvd (h ▸ hd))⟩
  have hb := Nat.card_le_card_of_injective g hg
  rwa [Nat.card_eq_fintype_card (α := ↥V), Fintype.card_coe,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at hb

/-- The reciprocal-height mass in one conductor class is bounded by the
single-character harmonic estimate times the totient of that conductor. -/
theorem quotient_conductor_height_mass_le {ι : Type*} {q d : ℕ} [NeZero q] (hd : d ∣ q)
    (U : Finset ι) (χ : ι → DirichletCharacter ℂ q) (χ₀ : DirichletCharacter ℂ q) (t : ι → ℝ)
    (a : ℝ) {u R : ℝ} (hu : 0 < u) (hwindow : ∀ i ∈ U, |t i - a| ≤ R)
    (hsep : ∀ i ∈ U, ∀ j ∈ U, χ i = χ j → i ≠ j → u ≤ |t i - t j|) :
    let N : ℤ := ⌈R / u + 1⌉
    (∑ i ∈ U.filter (fun i ↦ (χ₀ * (χ i)⁻¹).conductor = d), (max 1 |t i - a|)⁻¹) ≤
      (d.totient : ℝ) * ((1 + u⁻¹) * ∑ k ∈ Finset.Icc (-N) N, (max 1 |(k : ℝ)|)⁻¹) := by
  classical
  intro N
  let V := U.filter (fun i ↦ (χ₀ * (χ i)⁻¹).conductor = d)
  have hn : (V.image χ).card ≤ d.totient := by
    refine quotient_conductor_character_card hd χ₀ (V.image χ) fun ψ hψ ↦ ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hψ
    exact (Finset.mem_filter.mp hj).2
  refine
    (character_height_reciprocal_le V χ t a hu (fun i hi ↦ hwindow i (Finset.mem_filter.mp hi).1)
          (fun i hi j hj ↦ hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)).trans
      ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (separated_sum_nonneg hu _)

/-- Average any nonnegative conductor weight against the reciprocal height
weight. This is the row estimate needed after squaring the finite Poisson blocks. -/
theorem quotient_weighted_height_row_le {ι : Type*} {q : ℕ} [NeZero q] (U : Finset ι)
    (χ : ι → DirichletCharacter ℂ q) (χ₀ : DirichletCharacter ℂ q) (t : ι → ℝ) (a : ℝ) {u R : ℝ}
    (hu : 0 < u) (hwindow : ∀ i ∈ U, |t i - a| ≤ R)
    (hsep : ∀ i ∈ U, ∀ j ∈ U, χ i = χ j → i ≠ j → u ≤ |t i - t j|) (B : ℕ → ℝ)
    (hB : ∀ d ∈ q.divisors, 0 ≤ B d) :
    let N : ℤ := ⌈R / u + 1⌉
    (∑ i ∈ U, B (χ₀ * (χ i)⁻¹).conductor * (max 1 |t i - a|)⁻¹) ≤
      ((1 + u⁻¹) * ∑ k ∈ Finset.Icc (-N) N, (max 1 |(k : ℝ)|)⁻¹) *
        ∑ d ∈ q.divisors, B d * (d.totient : ℝ) := by
  intro N
  let d (i : ι) := (χ₀ * (χ i)⁻¹).conductor
  have hm : ∀ i ∈ U, d i ∈ q.divisors := fun i _ ↦
    Nat.mem_divisors.mpr ⟨(χ₀ * (χ i)⁻¹).conductor_dvd_level, NeZero.ne q⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun i ↦ B (d i) * (max 1 |t i - a|)⁻¹), Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb ↦ ?_
  have he :
    (∑ i ∈ U.filter (fun i ↦ d i = b), B (d i) * (max 1 |t i - a|)⁻¹) =
      B b * ∑ i ∈ U.filter (fun i ↦ d i = b), (max 1 |t i - a|)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [he]
  exact
    (mul_le_mul_of_nonneg_left
          (quotient_conductor_height_mass_le (Nat.dvd_of_mem_divisors hb) U χ χ₀ t a hu hwindow
            hsep)
          (hB b hb)).trans_eq
      (by ring)

/-- Bound a conductor divisor sum using the totient identity and the maximum
divisor count of the complementary modulus. -/
theorem totient_conductor_divisor_sum_le {q M : ℕ} [NeZero q] (K : ℝ) (hK : 0 ≤ K) :
    (∑ d ∈ q.divisors,
        (d : ℝ) * (K * (2 * (M * (q / d).divisors.card) : ℕ)) ^ 2 * (d.totient : ℝ)) ≤
      (q : ℝ) ^ 2 * (K * (2 * (M * q.divisors.card) : ℕ)) ^ 2 := by
  let C : ℝ := (K * (2 * (M * q.divisors.card) : ℕ)) ^ 2
  calc
    _ ≤ ∑ d ∈ q.divisors, (q : ℝ) * C * (d.totient : ℝ) := by
      refine Finset.sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hdvd := Nat.dvd_of_mem_divisors hd
      have hr :=
        Finset.card_le_card (Nat.divisors_subset_of_dvd (NeZero.ne q) (Nat.div_dvd_of_dvd hdvd))
      apply
        mul_le_mul (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd)) _
          (sq_nonneg _) (Nat.cast_nonneg _)
      exact
        pow_le_pow_left₀ (mul_nonneg hK (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left M hr))) hK)
          2
    _ = _ := by
      rw [← Finset.mul_sum, ← Nat.cast_sum, Nat.sum_totient]
      dsimp only [C]
      ring

/-- Sum the Poisson energy over separated samples. The totient identity cancels
the modulus normalization and leaves a height harmonic sum and a divisor count. -/
theorem scaled_poisson_separated_energy {q M : ℕ} [NeZero q] (hq : Squarefree q) {ι : Type*}
    [Fintype ι] (χ : ι → DirichletCharacter ℂ q) (t : ι → ℝ) {u R : ℝ} (hu : 0 < u)
    (hwindow : ∀ i j, |t j - t i| ≤ R) (hsep : ∀ i j, χ i = χ j → i ≠ j → u ≤ |t i - t j|)
    (w : ℝ → ℝ) (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) {L C D : ℝ} (hL : 0 < L)
    (f : ι → ι → SchwartzMap ℝ ℂ)
    (hf :
      ∀ i j x,
        f i j x = (w (x / L) ^ 2 : ℝ) * Complex.exp ((-((t i - t j) * Real.log x) : ℝ) * Complex.I))
    (w' : ℝ → ℂ) (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt (fun y ↦ Complex.ofReal (w y ^ 2)) (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc 1 2)) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖Complex.ofReal (w x ^ 2)‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) (U : Finset ℤ) (hU : ∀ k ∈ U, k ≠ 0 ∧ k.natAbs ≤ M) :
    let A (i j : ι) :=
      ∑ k ∈ U,
        ((q : ℝ)⁻¹ : ℝ) •
          ((FourierTransform.fourier (f i j) : ℝ → ℂ) ((k : ℝ) / q) *
            gaussSum (χ i * (χ j)⁻¹) (ZMod.stdAddChar.mulShift (k : ZMod q)))
    let N : ℤ := ⌈R / u + 1⌉
    let H := (1 + u⁻¹) * ∑ k ∈ Finset.Icc (-N) N, (max 1 |(k : ℝ)|)⁻¹
    (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤
      (Fintype.card ι : ℝ) * H * (L * (12 * C + D) * (2 * (M * q.divisors.card) : ℕ)) ^ 2 := by
  intro A N H
  let K := L * (12 * C + D)
  let B (d : ℕ) := (d : ℝ) * (K * (2 * (M * (q / d).divisors.card) : ℕ)) ^ 2
  have hh : 0 ≤ H := by
    dsimp only [H]; exact separated_sum_nonneg hu _
  have hb : ∀ d ∈ q.divisors, 0 ≤ B d := fun d _ ↦ mul_nonneg (Nat.cast_nonneg d) (sq_nonneg _)
  refine (scaled_poisson_height_energy hq χ t w hz hL f hf w' hw hw' hC hD hamp hder U hU).trans ?_
  have hrow (i : ι) :
    (∑ j, B (χ i * (χ j)⁻¹).conductor / max 1 |t i - t j|) ≤
      H * ((q : ℝ) ^ 2 * (K * (2 * (M * q.divisors.card) : ℕ)) ^ 2) := by
    have hr :=
      quotient_weighted_height_row_le Finset.univ χ (χ i) t (t i) hu (fun j _ ↦ hwindow i j)
        (fun j _ k _ ↦ hsep j k) B hb
    simp only [div_eq_mul_inv, abs_sub_comm (t i)]
    exact
      hr.trans
        (mul_le_mul_of_nonneg_left
          (totient_conductor_divisor_sum_le K
            (by
              dsimp only [K]
              exact mul_nonneg hL.le (smooth_height_nonneg hC hD)))
          hh)
  simp only [← mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hrow i) (sq_nonneg _)).trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hq₀ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  calc
    _ =
        ((q : ℝ)⁻¹ * q) ^ 2 *
          ((Fintype.card ι : ℝ) * H * (K * (2 * (M * q.divisors.card) : ℕ)) ^ 2) :=
      by ring
    _ = _ := by rw [inv_mul_cancel₀ hq₀, one_pow, one_mul]

/-- The signed reciprocal sum over the integer interval from −n to n is
one at zero plus twice the ordinary harmonic number. -/
theorem signed_reciprocal_sum_eq_harmonic (n : ℕ) :
    (∑ k ∈ Finset.Icc (-(n : ℤ)) n, (max 1 |(k : ℝ)|)⁻¹) = 1 + 2 * (harmonic n : ℝ) := by
  let P := (Finset.range n).image (fun j : ℕ ↦ (j : ℤ) + 1)
  let N := (Finset.range n).image (fun j : ℕ ↦ -((j : ℤ) + 1))
  have hp : Function.Injective (fun j : ℕ ↦ (j : ℤ) + 1) := fun _ _ h ↦
    Int.ofNat_inj.mp (add_right_cancel h)
  have hn : Function.Injective (fun j : ℕ ↦ -((j : ℤ) + 1)) := fun _ _ h ↦ hp (neg_injective h)
  have hP (k : ℤ) (hk : k ∈ P) : 0 < k ∧ k ≤ (n : ℤ) := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨Nat.cast_add_one_pos j, Int.ofNat_le.mpr (Finset.mem_range.mp hj)⟩
  have hN (k : ℤ) (hk : k ∈ N) : -(n : ℤ) ≤ k ∧ k < 0 := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact
      ⟨neg_le_neg (Int.ofNat_le.mpr (Finset.mem_range.mp hj)),
        neg_neg_of_pos (Nat.cast_add_one_pos j)⟩
  have hdis : Disjoint P N :=
    Finset.disjoint_left.mpr fun k hkP hkN ↦ (not_lt_of_ge (hP k hkP).1.le) (hN k hkN).2
  have hzero : (0 : ℤ) ∉ P ∪ N := fun h ↦
    (Finset.mem_union.mp h).elim (fun hP₀ ↦ (lt_irrefl 0) (hP 0 hP₀).1)
      (fun hN₀ ↦ (lt_irrefl 0) (hN 0 hN₀).2)
  have he : Finset.Icc (-(n : ℤ)) n = insert 0 (P ∪ N) := by
    ext k
    constructor
    · intro hk
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hk
      by_cases h₀ : k = 0
      · exact Finset.mem_insert.mpr (Or.inl h₀)
      have hkn : k.natAbs ≤ n :=
        Int.ofNat_le.mp
          (by
            rw [Int.natCast_natAbs]
            exact abs_le.mpr ⟨hl, hu⟩)
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (fun h ↦ h₀ (Int.natAbs_eq_zero.mp h))
      have hjn := Finset.mem_range.mpr (Nat.lt_of_succ_le (hj ▸ hkn))
      have he' : (j : ℤ) + 1 = ↑k.natAbs := by rw [← Int.natCast_succ, ← hj]
      rcases Int.natAbs_eq k with h | h
      · exact
          Finset.mem_insert.mpr
            (Or.inr
              (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨j, hjn, he'.trans h.symm⟩))))
      · exact
          Finset.mem_insert.mpr
            (Or.inr
              (Finset.mem_union.mpr
                (Or.inr (Finset.mem_image.mpr ⟨j, hjn, (congrArg Neg.neg he').trans h.symm⟩))))
    · intro hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (Int.natCast_nonneg n), Int.natCast_nonneg n⟩
      rcases Finset.mem_union.mp hk with hk | hk
      · exact
          Finset.mem_Icc.mpr
            ⟨(neg_nonpos.mpr (Int.natCast_nonneg n)).trans (hP k hk).1.le, (hP k hk).2⟩
      · exact Finset.mem_Icc.mpr ⟨(hN k hk).1, (hN k hk).2.le.trans (Int.natCast_nonneg n)⟩
  rw [he, Finset.sum_insert hzero, Finset.sum_union hdis]
  dsimp only [P, N]
  rw [Finset.sum_image hp.injOn, Finset.sum_image hn.injOn]
  have ha (j : ℕ) : |(j : ℝ) + 1| = (j : ℝ) + 1 := abs_of_nonneg ((Nat.cast_add_one_pos j).le)
  have hm (j : ℕ) : max 1 ((j : ℝ) + 1) = (j : ℝ) + 1 :=
    max_eq_right (le_add_of_nonneg_left (Nat.cast_nonneg _))
  simp only [Int.cast_zero, abs_zero, max_eq_left zero_le_one, inv_one, Int.cast_add,
    Int.cast_natCast, Int.cast_one, Int.cast_neg, abs_neg, ha, hm, harmonic, Rat.cast_sum,
    Rat.cast_inv, Nat.cast_add, Nat.cast_one, Rat.cast_add, Rat.cast_one, Rat.cast_natCast]
  ring

/-- The finite signed reciprocal sum grows at most logarithmically in its radius. -/
theorem signed_reciprocal_sum_le_log (n : ℕ) :
    (∑ k ∈ Finset.Icc (-(n : ℤ)) n, (max 1 |(k : ℝ)|)⁻¹) ≤ 3 + 2 * Real.log n := by
  rw [signed_reciprocal_sum_eq_harmonic]
  linarith only [harmonic_le_one_add_log n]

/-- The harmonic factor for separated heights has an explicit logarithmic
upper bound in the ratio of the height window to the separation. -/
theorem separated_height_factor_le_log {u R : ℝ} (hu : 0 < u) (hR : 0 ≤ R) :
    let N : ℤ := ⌈R / u + 1⌉
    (1 + u⁻¹) * (∑ k ∈ Finset.Icc (-N) N, (max 1 |(k : ℝ)|)⁻¹) ≤
      (1 + u⁻¹) * (3 + 2 * Real.log (R / u + 2)) := by
  intro N
  have hR' := div_nonneg hR hu.le
  have hN : (1 : ℝ) ≤ (N : ℝ) :=
    (show (1 : ℝ) ≤ R / u + 1 by linarith only [hR']).trans (Int.le_ceil _)
  have hn : (0 : ℤ) ≤ N :=
    Int.cast_le.mp
      (show ((0 : ℤ) : ℝ) ≤ (N : ℝ) by
        rw [Int.cast_zero]; exact zero_le_one.trans hN)
  have hh := signed_reciprocal_sum_le_log N.toNat
  rw [Int.toNat_of_nonneg hn] at hh
  have he : (N.toNat : ℝ) = (N : ℝ) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
  rw [he] at hh
  apply mul_le_mul_of_nonneg_left (hh.trans _) (add_nonneg zero_le_one (inv_nonneg.mpr hu.le))
  have hb : (N : ℝ) ≤ R / u + 2 := (Int.ceil_lt_add_one (R / u + 1)).le.trans_eq (by ring)
  have hl := Real.log_le_log (zero_lt_one.trans_le hN) hb
  linarith only [hl]

/-- The finite Poisson sum splits exactly into the zero-frequency term and
the Gauss-weighted sum over the same block with zero removed. -/
theorem poisson_block_zero_split {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q)
    (f : SchwartzMap ℝ ℂ) (U : Finset ℤ) (hU : 0 ∈ U) :
    let g (a : ZMod q) (k : ℤ) :=
      ((q : ℝ)⁻¹ : ℝ) •
        ((FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / q) *
          AddCircle.fourier k (((a.val : ℝ) / q : ℝ) : UnitAddCircle))
    let A :=
      ∑ k ∈ U.erase 0,
        ((q : ℝ)⁻¹ : ℝ) •
          ((FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / q) *
            gaussSum (χ * ψ⁻¹) (ZMod.stdAddChar.mulShift (k : ZMod q)))
    (∑ a : ZMod q, (χ a * star (ψ a)) * ∑ k ∈ U, g a k) =
      (∑ a : ZMod q, (χ a * star (ψ a)) * g a 0) + A := by
  intro g A
  have hs (a : ZMod q) : (∑ k ∈ U, g a k) = g a 0 + ∑ k ∈ U.erase 0, g a k :=
    (Finset.add_sum_erase U (g a) hU).symm
  simp only [hs, mul_add, Finset.sum_add_distrib]
  rw [poisson_block_eq_gauss]

/-- A uniform bound on the omitted Poisson tails controls the distance from
the exact nonzero-frequency residual to its finite Gauss block. -/
theorem dirichlet_nonzero_truncation_le {q : ℕ} [NeZero q] (S : Finset ℕ) (w : ℕ → ℂ)
    (v z : DirichletCharacter ℂ q × ℝ) (f : SchwartzMap ℝ ℂ)
    (hs : ∀ n : ℤ, (∀ m ∈ S, (m : ℤ) ≠ n) → f n = 0)
    (hf :
      ∀ n ∈ S, f n = (‖w n‖ ^ 2 : ℝ) * Complex.exp ((-((v.2 - z.2) * Real.log n) : ℝ) * Complex.I))
    (U : Finset ℤ) (hU : 0 ∈ U) {E : ℝ} :
    let g (a : ZMod q) (k : ℤ) :=
      ((q : ℝ)⁻¹ : ℝ) •
        ((FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / q) *
          AddCircle.fourier k (((a.val : ℝ) / q : ℝ) : UnitAddCircle))
    let K := ∑ a : ZMod q, (v.1 a * star (z.1 a)) * g a 0
    let A :=
      ∑ k ∈ U.erase 0,
        ((q : ℝ)⁻¹ : ℝ) •
          ((FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / q) *
            gaussSum (v.1 * z.1⁻¹) (ZMod.stdAddChar.mulShift (k : ZMod q)))
    (∀ a, ‖∑' k, if k ∈ U then 0 else g a k‖ ≤ E) →
      ‖dirichletCorrelation S w v z - K - A‖ ≤ (q : ℝ) * E := by
  intro g K A ht
  have h := dirichlet_correlation_truncate S w v z f hs hf U ht
  rw [poisson_block_zero_split v.1 z.1 f U hU] at h
  simpa only [sub_sub] using h

/-- The strict cutoff contains zero for positive radius, and its nonzero
part satisfies the signed frequency hypothesis with radius ⌈R⌉. -/
theorem intFrequencyBlock_nonzero_bounds {R : ℝ} (hR : 0 < R) :
    0 ∈ intFrequencyBlock R ∧ ∀ k ∈ (intFrequencyBlock R).erase 0, k ≠ 0 ∧ k.natAbs ≤ ⌈R⌉₊ := by
  refine ⟨mem_intFrequencyBlock.mpr (by simpa only [Int.cast_zero, abs_zero] using hR), ?_⟩
  intro k hk
  obtain ⟨hn, hmem⟩ := Finset.mem_erase.mp hk
  have h := mem_intFrequencyBlock.mp hmem
  have ha : (k.natAbs : ℝ) = |(k : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hb : (k.natAbs : ℝ) ≤ (⌈R⌉₊ : ℕ) := ha.trans_le (h.le.trans (Nat.le_ceil _))
  exact ⟨hn, Nat.cast_le.mp hb⟩

/-- The absolute values of the truncated frequencies with sign opposite to
the height are precisely the positive integers below the cutoff. -/
theorem cgl_truncated_abs_support {q : ℕ} [NeZero q] {t X : ℝ} (ht : t ≠ 0) :
    (((intFrequencyBlock X).erase 0).filter (fun k : ℤ ↦ t * ((k : ℝ) / q) < 0)).image Int.natAbs =
      Finset.Ico 1 ⌈X⌉₊ := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  ext n
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    mem_intFrequencyBlock, Nat.lt_ceil]
  constructor
  · rintro ⟨k, ⟨⟨hk, hX⟩, _⟩, rfl⟩
    have ha : (k.natAbs : ℝ) = |(k : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact ⟨Int.natAbs_pos.mpr hk, ha.trans_lt hX⟩
  · rintro ⟨hn, hX⟩
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn₀ : n ≠ 0 := Nat.ne_of_gt hn
    by_cases hp : 0 < t
    · refine ⟨-(n : ℤ), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn₀)
      · simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_pos hn'] using hX
      · rw [Int.cast_neg, Int.cast_natCast]
        exact mul_neg_of_pos_of_neg hp (div_neg_of_neg_of_pos (neg_lt_zero.mpr hn') hq)
      · rw [Int.natAbs_neg, Int.natAbs_natCast]
    · refine ⟨(n : ℤ), ⟨⟨Nat.cast_ne_zero.mpr hn₀, ?_⟩, ?_⟩, Int.natAbs_natCast n⟩
      · simpa only [Int.cast_natCast, abs_of_pos hn'] using hX
      · rw [Int.cast_natCast]
        exact mul_neg_of_neg_of_pos (lt_of_le_of_ne (le_of_not_gt hp) ht) (div_pos hn' hq)

/-- Express the truncated Poisson band prefix as a half-open integer interval,
using the ceiling for the lower real bound and the floor for the upper real bound. -/
theorem cgl_truncated_band_prefix {q : ℕ} [NeZero q] {t X a b : ℝ} (ht : t ≠ 0) (hb : 0 ≤ b)
    (j : ℕ) :
    let V := (intFrequencyBlock X).erase 0
    let S :=
      ((V.filter (fun k : ℤ ↦ t * ((k : ℝ) / q) < 0)).image Int.natAbs).filter
        (fun n : ℕ ↦ a ≤ (n : ℝ) ∧ (n : ℝ) ≤ b)
    S.filter (fun n ↦ n < j) = Finset.Ico (max 1 ⌈a⌉₊) (min j (min ⌈X⌉₊ (⌊b⌋₊ + 1))) := by
  intro V S
  dsimp only [S, V]
  rw [cgl_truncated_abs_support ht]
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ico, max_le_iff, lt_min_iff, Nat.lt_succ_iff,
    Nat.ceil_le, Nat.le_floor_iff hb]
  tauto

/-- Control every truncated Poisson band prefix by two ordinary prefix bounds
on the fixed positive-frequency range. This retains cancellation within each prefix. -/
theorem cgl_truncated_prefix_norm_le {q : ℕ} [NeZero q] {t X a b B : ℝ} (ht : t ≠ 0) (hb : 0 ≤ b)
    (hB : 0 ≤ B) (f : ℕ → ℂ) (hpre : ∀ u ≤ ⌈X⌉₊, ‖∑ n ∈ Finset.range u, f n‖ ≤ B) (j : ℕ) :
    let V := (intFrequencyBlock X).erase 0
    let S :=
      ((V.filter (fun k : ℤ ↦ t * ((k : ℝ) / q) < 0)).image Int.natAbs).filter
        (fun n : ℕ ↦ a ≤ (n : ℝ) ∧ (n : ℝ) ≤ b)
    ‖∑ n ∈ S.filter (fun n ↦ n < j), f n‖ ≤ 2 * B := by
  intro V S
  rw [cgl_truncated_band_prefix ht hb j]
  let l := max 1 ⌈a⌉₊
  let u := min j (min ⌈X⌉₊ (⌊b⌋₊ + 1))
  have hu : u ≤ ⌈X⌉₊ := (min_le_right _ _).trans (min_le_left _ _)
  by_cases hlu : l ≤ u
  · rw [Finset.sum_Ico_eq_sub _ hlu, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hpre u hu) (hpre l (hlu.trans hu)))
  · rw [Finset.Ico_eq_empty (not_lt.mpr (le_of_not_ge hlu)), Finset.sum_empty, norm_zero]
    exact mul_nonneg zero_le_two hB

/-- Clipping a strict frequency cutoff above the band's upper frequency
preserves every truncated prefix of the stationary band. -/
theorem cgl_stationary_prefix_clip {q : ℕ} [NeZero q] {t X a b Y : ℝ} (ht : t ≠ 0) (hY : b < Y)
    (j : ℕ) :
    let S (Z : ℝ) :=
      ((((intFrequencyBlock Z).erase 0).filter (fun k : ℤ ↦ t * ((k : ℝ) / q) < 0)).image
            Int.natAbs).filter
        (fun n : ℕ ↦ a ≤ (n : ℝ) ∧ (n : ℝ) ≤ b)
    (S X).filter (fun n ↦ n < j) = (S (min X Y)).filter (fun n ↦ n < j) := by
  intro S
  dsimp only [S]
  rw [cgl_truncated_abs_support ht, cgl_truncated_abs_support ht]
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ico, Nat.lt_ceil]
  constructor
  · rintro ⟨⟨⟨h₁, hX⟩, ha, hb⟩, hj⟩
    exact ⟨⟨⟨h₁, lt_min hX (hb.trans_lt hY)⟩, ha, hb⟩, hj⟩
  · rintro ⟨⟨⟨h₁, hXY⟩, ha, hb⟩, hj⟩
    exact ⟨⟨⟨h₁, hXY.trans_le (min_le_left _ _)⟩, ha, hb⟩, hj⟩

/-- The upper frequency of the stationary band is strictly below the cutoff
formed from an upper bound on the height difference and an added unit. -/
theorem cgl_stationary_band_cutoff {q : ℕ} {L t H δ : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ) (hH : |t| ≤ H) :
    (q : ℝ) * |t| / (2 * Real.pi * L * (1 + 2 * δ)) < (q : ℝ) * H / (2 * Real.pi * L) + 1 := by
  have hp : 0 < 2 * Real.pi * L := mul_pos (mul_pos zero_lt_two Real.pi_pos) hL
  have hden : 2 * Real.pi * L ≤ 2 * Real.pi * L * (1 + 2 * δ) :=
    le_mul_of_one_le_right hp.le (by linarith only [hδ])
  have h := div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg q) (abs_nonneg t)) hp hden
  have he := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg q)) hp.le
  exact (h.trans he).trans_lt (lt_add_of_pos_right _ zero_lt_one)

/-- Sum normalized conductor weights against a pairwise reciprocal-height bound.
The totient sum cancels the normalization by the modulus. -/
private theorem cgl_weighted_error_energy {q M : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (χ : ι → DirichletCharacter ℂ q) (t : ι → ℝ) {u R K : ℝ} (hu : 0 < u) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hwindow : ∀ i j, |t j - t i| ≤ R) (hsep : ∀ i j, χ i = χ j → i ≠ j → u ≤ |t i - t j|)
    (W : ι → ι → ℝ) (hW : ∀ i j, W i j ≤ K ^ 2 / max 1 |t i - t j|) :
    let d (i j : ι) := (χ i * (χ j)⁻¹).conductor
    (∑ i,
        ∑ j,
          (((q : ℝ)⁻¹ * Real.sqrt (d i j)) * (2 * (M * (q / d i j).divisors.card) : ℕ)) ^ 2 *
            W i j) ≤
      (Fintype.card ι : ℝ) * ((1 + u⁻¹) * (3 + 2 * Real.log (R / u + 2))) *
        (K * (2 * (M * q.divisors.card) : ℕ)) ^ 2 := by
  intro d
  let B (r : ℕ) := (r : ℝ) * (K * (2 * (M * (q / r).divisors.card) : ℕ)) ^ 2
  let N : ℤ := ⌈R / u + 1⌉
  let H := (1 + u⁻¹) * ∑ k ∈ Finset.Icc (-N) N, (max 1 |(k : ℝ)|)⁻¹
  have hB (r : ℕ) : 0 ≤ B r := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hH : 0 ≤ H := by
    dsimp only [H]; exact separated_sum_nonneg hu _
  have hrow (i : ι) :
    (∑ j, B (d i j) / max 1 |t i - t j|) ≤
      H * ((q : ℝ) ^ 2 * (K * (2 * (M * q.divisors.card) : ℕ)) ^ 2) := by
    have hr :=
      quotient_weighted_height_row_le Finset.univ χ (χ i) t (t i) hu (fun j _ ↦ hwindow i j)
        (fun j _ k _ ↦ hsep j k) B (fun r _ ↦ hB r)
    simp only [d, div_eq_mul_inv, abs_sub_comm (t i)]
    exact hr.trans (mul_le_mul_of_nonneg_left (totient_conductor_divisor_sum_le K hK) hH)
  have hp (i j : ι) :
    (((q : ℝ)⁻¹ * Real.sqrt (d i j)) * (2 * (M * (q / d i j).divisors.card) : ℕ)) ^ 2 * W i j ≤
      (q : ℝ)⁻¹ ^ 2 * (B (d i j) / max 1 |t i - t j|) := by
    refine (mul_le_mul_of_nonneg_left (hW i j) (sq_nonneg _)).trans_eq ?_
    dsimp only [B]
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hp i j).trans ?_
  simp only [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hrow i) (sq_nonneg _)).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hq₀ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  calc
    _ =
        ((q : ℝ)⁻¹ * q) ^ 2 *
          ((Fintype.card ι : ℝ) * H * (K * (2 * (M * q.divisors.card) : ℕ)) ^ 2) :=
      by ring
    _ ≤ _ := by
      rw [inv_mul_cancel₀ hq₀, one_pow, one_mul]
      exact
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (separated_height_factor_le_log hu hR) (Nat.cast_nonneg _))
          (sq_nonneg _)

/-- Bound the large-height part of the Poisson error energy for separated samples.
The squared power weight is dominated by the reciprocal weight in the conductor sum. -/
theorem cgl_large_height_error_energy {q M : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (χ : ι → DirichletCharacter ℂ q) (t : ι → ℝ) {u R K : ℝ} (hu : 0 < u) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hwindow : ∀ i j, |t j - t i| ≤ R) (hsep : ∀ i j, χ i = χ j → i ≠ j → u ≤ |t i - t j|) :
    let d (i j : ι) := (χ i * (χ j)⁻¹).conductor
    let F (i j : ι) :=
      if 32 ≤ |t i - t j| then
        (((q : ℝ)⁻¹ * Real.sqrt (d i j)) * (2 * (M * (q / d i j).divisors.card) : ℕ) *
            (K / |t i - t j| ^ (3 / 5 : ℝ))) ^
          2
      else 0
    (∑ i, ∑ j, F i j) ≤
      (Fintype.card ι : ℝ) * ((1 + u⁻¹) * (3 + 2 * Real.log (R / u + 2))) *
        (K * (2 * (M * q.divisors.card) : ℕ)) ^ 2 := by
  intro d F
  let W (i j : ι) := if 32 ≤ |t i - t j| then (K / |t i - t j| ^ (3 / 5 : ℝ)) ^ 2 else 0
  have hW (i j : ι) : W i j ≤ K ^ 2 / max 1 |t i - t j| := by
    dsimp only [W]
    split_ifs with hl
    · have h₁ : 1 ≤ |t i - t j| := by linarith only [hl]
      have hex : |t i - t j| ≤ (|t i - t j| ^ (3 / 5 : ℝ)) ^ 2 := by
        rw [← Real.rpow_mul_natCast (abs_nonneg _)]
        exact
          (Real.rpow_one _).symm.trans_le
            (Real.rpow_le_rpow_of_exponent_le h₁
              (by norm_num only : (1 : ℝ) ≤ (3 / 5) * (↑(2 : ℕ) : ℝ)))
      rw [max_eq_right h₁, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (zero_lt_one.trans_le h₁) hex
    · exact div_nonneg (sq_nonneg _) (zero_le_one.trans (le_max_left _ _))
  refine (le_of_eq ?_).trans (cgl_weighted_error_energy χ t hu hR hK hwindow hsep W hW)
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [F, W]
  split_ifs
  · rw [mul_pow]
  · rw [mul_zero]

/-- Transfer any finite nonzero Poisson block energy bound to the exact residual.
The residue-wise Fourier tail enters the square root with a factor of the modulus. -/
theorem cgl_poisson_residual_energy {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (χ : ι → DirichletCharacter ℂ q) (t : ι → ℝ) (w : ℝ → ℝ) {L X E F : ℝ} (hX : 0 < X) (hE : 0 ≤ E)
    (S : Finset ℕ) (hi : ∀ n : ℤ, (∀ m ∈ S, (m : ℤ) ≠ n) → w ((n : ℝ) / L) = 0)
    (f : ι → ι → SchwartzMap ℝ ℂ)
    (hf :
      ∀ i j x,
        f i j x =
          (w (x / L) ^ 2 : ℝ) * Complex.exp ((-((t i - t j) * Real.log x) : ℝ) * Complex.I)) :
    let g (i j : ι) (a : ZMod q) (k : ℤ) :=
      ((q : ℝ)⁻¹ : ℝ) •
        ((FourierTransform.fourier (f i j) : ℝ → ℂ) ((k : ℝ) / q) *
          AddCircle.fourier k (((a.val : ℝ) / q : ℝ) : UnitAddCircle))
    let K (i j : ι) := ∑ a : ZMod q, (χ i a * star (χ j a)) * g i j a 0
    let J (i j : ι) :=
      dirichletCorrelation S (fun n ↦ (w (n / L) : ℂ)) (χ i, t i) (χ j, t j) - K i j
    let A (i j : ι) :=
      ∑ k ∈ (intFrequencyBlock X).erase 0,
        ((q : ℝ)⁻¹ : ℝ) •
          ((FourierTransform.fourier (f i j) : ℝ → ℂ) ((k : ℝ) / q) *
            gaussSum (χ i * (χ j)⁻¹) (ZMod.stdAddChar.mulShift (k : ZMod q)))
    (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤ F →
      (∀ i j a, ‖∑' k, if k ∈ intFrequencyBlock X then 0 else g i j a k‖ ≤ E) →
      (∑ i, ∑ j, ‖J i j‖ ^ 2) ≤ (Real.sqrt F + (Fintype.card ι : ℝ) * ((q : ℝ) * E)) ^ 2 := by
  intro g K J A hF ht
  obtain ⟨hU, _⟩ := intFrequencyBlock_nonzero_bounds hX
  apply kernel_energy_le_of_approximation J A (mul_nonneg (Nat.cast_nonneg _) hE) hF
  intro i j
  refine
    dirichlet_nonzero_truncation_le S (fun n ↦ (w (n / L) : ℂ)) (χ i, t i) (χ j, t j) (f i j) ?_ ?_
      (intFrequencyBlock X) hU (ht i j)
  · intro n hn
    rw [hf, hi n hn]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), Complex.ofReal_zero, zero_mul]
  · intro n _
    rw [hf, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Bound the absolute mass of the normalized Gauss coefficients on nonzero
frequencies of radius `M`, retaining the conductor and complementary divisor count. -/
theorem cgl_normalized_gauss_mass_le {q M : ℕ} [NeZero q] (hq : Squarefree q)
    (ρ : DirichletCharacter ℂ q) (V : Finset ℤ) (hV : ∀ k ∈ V, k ≠ 0 ∧ k.natAbs ≤ M) :
    let r := q / ρ.conductor
    (∑ k ∈ V, ‖((q : ℂ)⁻¹) * gaussSum ρ (ZMod.stdAddChar.mulShift (k : ZMod q))‖) ≤
      ((q : ℝ)⁻¹ * Real.sqrt ρ.conductor) * (2 * (M * r.divisors.card) : ℕ) := by
  intro r
  have hp (k : ℤ) :
    ‖gaussSum ρ (ZMod.stdAddChar.mulShift (k : ZMod q))‖ ≤
      Real.sqrt ρ.conductor * (r.gcd (k : ZMod q).val : ℝ) := by
    have h := squarefree_gauss_normSq_le hq ρ (k : ZMod q)
    rw [Complex.normSq_eq_norm_sq] at h
    refine le_of_not_gt fun hbad ↦ ?_
    have hsq :=
      pow_lt_pow_left₀ hbad (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
        (by decide : (2 : ℕ) ≠ 0)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    exact (not_lt_of_ge h) hsq
  calc
    _ ≤ ∑ k ∈ V, ((q : ℝ)⁻¹ * Real.sqrt ρ.conductor) * (r.gcd (k : ZMod q).val : ℝ) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [norm_mul, norm_inv, ← Complex.ofReal_natCast, Complex.norm_real,
        Real.norm_of_nonneg (Nat.cast_nonneg q), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hp k) (inv_nonneg.mpr (Nat.cast_nonneg q))
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← Nat.cast_sum]
      exact
        mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr
            (signed_frequency_gcd_sum_le (Nat.div_dvd_of_dvd ρ.conductor_dvd_level) V hV))
          (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg q)) (Real.sqrt_nonneg _))

/-- Sum the squared norms over the dyadic subdivision of the first `2^m`
coefficients. Include the full interval and recurse on its two halves. -/
noncomputable def cglDyadicPrefixEnergy (a : ℕ → ℂ) : ℕ → ℝ
  | 0 => ‖a 0‖ ^ 2
  | m + 1 =>
    ‖∑ k ∈ Finset.range (2 ^ (m + 1)), a k‖ ^ 2 + cglDyadicPrefixEnergy a m +
      cglDyadicPrefixEnergy (fun k ↦ a (2 ^ m + k)) m

/-- Every dyadic block contributes a nonnegative squared norm. -/
theorem cgl_dyadic_prefix_energy_nonneg (a : ℕ → ℂ) (m : ℕ) : 0 ≤ cglDyadicPrefixEnergy a m := by
  induction m generalizing a with
  | zero => exact sq_nonneg _
  | succ m ih => exact add_nonneg (add_nonneg (sq_nonneg _) (ih a)) (ih _)

/-- Combine a complete left block with a right prefix bounded at the preceding depth. -/
private theorem cgl_dyadic_prefix_join {x y k E : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : 0 ≤ k)
    (hE : 0 ≤ E) (h : y ^ 2 ≤ k * E) : (x + y) ^ 2 ≤ (k + 1) * (x ^ 2 + E) := by
  have hupper := (Real.le_sqrt hy (mul_nonneg hk hE)).mpr h
  rw [Real.sqrt_mul hk] at hupper
  have hstep := pow_le_pow_left₀ (add_nonneg hx hy) (add_le_add le_rfl hupper) 2
  have hk' := Real.sq_sqrt hk
  have hE' := Real.sq_sqrt hE
  calc
    _ ≤ (x + Real.sqrt k * Real.sqrt E) ^ 2 := hstep
    _ ≤ _ := by
      have he :
        (k + 1) * (x ^ 2 + E) - (x + Real.sqrt k * Real.sqrt E) ^ 2 =
          (Real.sqrt k * x - Real.sqrt E) ^ 2 := by
        calc
          _ =
              ((Real.sqrt k) ^ 2 + 1) * (x ^ 2 + (Real.sqrt E) ^ 2) -
                (x + Real.sqrt k * Real.sqrt E) ^ 2 :=
            by rw [hk', hE']
          _ = _ := by ring
      exact sub_nonneg.mp (he.symm ▸ sq_nonneg (Real.sqrt k * x - Real.sqrt E))

/-- Bound any prefix of length at most `2^m` by the total dyadic block energy.
The depth factor counts the maximal number of blocks needed for one prefix. -/
theorem cgl_dyadic_prefix_norm_sq_le (a : ℕ → ℂ) {m n : ℕ} (hn : n ≤ 2 ^ m) :
    ‖∑ k ∈ Finset.range n, a k‖ ^ 2 ≤ (m + 1 : ℝ) * cglDyadicPrefixEnergy a m := by
  induction m generalizing a n with
  | zero =>
    rw [pow_zero] at hn
    rcases (Nat.le_one_iff_eq_zero_or_eq_one.mp hn) with rfl | rfl
    · simp only [Finset.sum_range_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact mul_nonneg ((Nat.cast_add_one_pos _).le) (cgl_dyadic_prefix_energy_nonneg a 0)
    · rw [Finset.sum_range_one]
      norm_num only [Nat.cast_zero, zero_add, one_mul, cglDyadicPrefixEnergy]
      exact le_rfl
  | succ m ih =>
    let p := 2 ^ m
    let a₁ (k : ℕ) := a (p + k)
    have h₀ := cgl_dyadic_prefix_energy_nonneg a m
    have h₁ := cgl_dyadic_prefix_energy_nonneg a₁ m
    have ht : 2 ^ (m + 1) = p + p := by
      dsimp only [p]; rw [pow_succ, mul_two]
    have hk : 0 ≤ (m + 1 : ℝ) := (Nat.cast_add_one_pos _).le
    have he :
      cglDyadicPrefixEnergy a m + cglDyadicPrefixEnergy a₁ m ≤ cglDyadicPrefixEnergy a (m + 1) := by
      rw [cglDyadicPrefixEnergy]
      linarith only [sq_nonneg ‖∑ k ∈ Finset.range (2 ^ (m + 1)), a k‖]
    by_cases h : n ≤ p
    · refine (ih a h).trans ?_
      have hb : cglDyadicPrefixEnergy a m ≤ cglDyadicPrefixEnergy a (m + 1) :=
        (le_add_of_nonneg_right h₁).trans he
      exact
        mul_le_mul
          (by
            push_cast; linarith only)
          hb h₀ ((Nat.cast_add_one_pos _).le)
    · let j := n - p
      have hpj : p + j = n := Nat.add_sub_of_le (le_of_not_ge h)
      have hj : j ≤ p := by
        rw [ht] at hn
        exact Nat.le_of_add_le_add_left (hpj ▸ hn)
      rw [← hpj, Finset.sum_range_add]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
      refine (cgl_dyadic_prefix_join (norm_nonneg _) (norm_nonneg _) hk h₁ (ih a₁ hj)).trans ?_
      apply
        mul_le_mul
          (by
            push_cast; linarith only)
          _ (add_nonneg (sq_nonneg _) h₁) ((Nat.cast_add_one_pos _).le)
      rw [cglDyadicPrefixEnergy]
      change
        _ ≤
          ‖∑ k ∈ Finset.range (2 ^ (m + 1)), a k‖ ^ 2 + cglDyadicPrefixEnergy a m +
            cglDyadicPrefixEnergy a₁ m
      have hm : ‖∑ k ∈ Finset.range p, a k‖ ^ 2 ≤ cglDyadicPrefixEnergy a m := by
        cases m with
        | zero => rw [show p = 1 by rfl, Finset.sum_range_one, cglDyadicPrefixEnergy]
        | succ m =>
          rw [cglDyadicPrefixEnergy]
          exact
            (le_add_of_nonneg_right (cgl_dyadic_prefix_energy_nonneg _ _)).trans
              (le_add_of_nonneg_right (cgl_dyadic_prefix_energy_nonneg _ _))
      linarith only [hm, sq_nonneg ‖∑ k ∈ Finset.range (2 ^ (m + 1)), a k‖]

/-- Enumerate the dyadic energy by interval length and position.
At level `l`, the blocks start at multiples of `2^l`. -/
theorem cgl_dyadic_energy_eq_sum (a : ℕ → ℂ) (m : ℕ) :
    cglDyadicPrefixEnergy a m =
      ∑ l ∈ Finset.range (m + 1),
        ∑ j ∈ Finset.range (2 ^ (m - l)), ‖∑ k ∈ Finset.range (2 ^ l), a (2 ^ l * j + k)‖ ^ 2 := by
  induction m generalizing a with
  | zero =>
    simp only [cglDyadicPrefixEnergy, zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero,
      mul_zero, zero_add]
  | succ m ih =>
    rw [cglDyadicPrefixEnergy, ih a, ih (fun k ↦ a (2 ^ m + k))]
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, Finset.sum_range_one, mul_zero, zero_add]
    rw [add_assoc, add_comm (‖∑ k ∈ Finset.range (2 ^ (m + 1)), a k‖ ^ 2), ← Finset.sum_add_distrib]
    apply congrArg (fun x : ℝ ↦ x + ‖∑ k ∈ Finset.range (2 ^ (m + 1)), a k‖ ^ 2)
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' : l ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    rw [Nat.succ_sub hl', pow_succ, mul_two, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hp : (2 : ℕ) ^ m = 2 ^ l * 2 ^ (m - l) := by rw [← pow_add, Nat.add_sub_of_le hl']
    rw [Nat.mul_add, hp, Nat.add_assoc]

/-- Interchange the dyadic block sum with the weighted sum over sample pairs.
The weights may depend on the pair, while all frequency intervals stay fixed. -/
theorem cgl_dyadic_pair_energy_eq {ι : Type*} [Fintype ι] (a : ι → ι → ℕ → ℂ) (W : ι → ι → ℝ)
    (m : ℕ) :
    (∑ i, ∑ j, W i j * cglDyadicPrefixEnergy (a i j) m) =
      ∑ l ∈ Finset.range (m + 1),
        ∑ b ∈ Finset.range (2 ^ (m - l)),
          ∑ i, ∑ j, W i j * ‖∑ n ∈ Finset.range (2 ^ l), a i j (2 ^ l * b + n)‖ ^ 2 := by
  simp only [cgl_dyadic_energy_eq_sum, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (m + 1))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (2 ^ (m - l)))]

/-- Write a zero-padded dyadic block as a sum on the intersection of two integer intervals.
The gcd test is preserved when the relative index is shifted to the actual frequency. -/
theorem cgl_clipped_gcd_sum {q g b N M : ℕ} (f : ℕ → ℂ) :
    let S := Finset.Ico (max 1 b) (min M (b + N))
    (∑ n ∈ (Finset.range N).filter (fun n ↦ q.gcd (b + n) = g),
        if b + n ∈ Finset.Ico 1 M then f (b + n) else 0) =
      ∑ n ∈ S.filter (fun n ↦ q.gcd n = g), f n := by
  intro S
  have hS : S = (Finset.Ico b (b + N)).filter (· ∈ Finset.Ico 1 M) := by
    ext n
    simp only [S, Finset.mem_Ico, Finset.mem_filter, max_le_iff, lt_min_iff]
    tauto
  rw [hS, Finset.filter_filter]
  simp only [Finset.sum_filter]
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases h : q.gcd (b + n) = g
  · simp only [h, and_true, ite_true]
  · simp only [h, and_false, ite_false]

/-- Reduce the norm of a clipped, zero-padded block to a Dirichlet polynomial
over coprime reduced frequencies. The representative Gauss norm is common to the block. -/
theorem cgl_clipped_gcd_norm {d r b N M : ℕ} [NeZero (d * r)] (χ : DirichletCharacter ℂ r) (t : ℝ) :
    let ρ := DirichletCharacter.changeLevel (dvd_mul_left r d) χ
    let k (n : ℕ) : ℤ := if 0 < t then -(n : ℤ) else (n : ℤ)
    let S := Finset.Ico (max 1 b) (min M (b + N))
    let U := (S.filter (fun n ↦ (d * r).gcd n = d)).image (fun n ↦ n / d)
    ‖∑ n ∈ (Finset.range N).filter (fun n ↦ (d * r).gcd (b + n) = d),
          if b + n ∈ Finset.Ico 1 M then
            ((((d * r : ℕ) : ℂ)⁻¹) *
                gaussSum ρ (ZMod.stdAddChar.mulShift (k (b + n) : ZMod (d * r)))) *
              Complex.exp ((t * Real.log (b + n : ℕ) : ℝ) * Complex.I)
          else 0‖ =
      (‖gaussSum ρ (ZMod.stdAddChar.mulShift (d : ZMod (d * r)))‖ / (d * r : ℕ)) *
        ‖∑ j ∈ U, χ⁻¹ (k j : ZMod r) * Complex.exp ((t * Real.log j : ℝ) * Complex.I)‖ := by
  intro ρ k S U
  let f (n : ℕ) :=
    ((((d * r : ℕ) : ℂ)⁻¹) * gaussSum ρ (ZMod.stdAddChar.mulShift (k n : ZMod (d * r)))) *
      Complex.exp ((t * Real.log n : ℝ) * Complex.I)
  rw [cgl_clipped_gcd_sum (q := d * r) (g := d) (b := b) (N := N) (M := M) f]
  have hS (n : ℕ) (hn : n ∈ S) : 0 < n := (le_max_left _ _).trans (Finset.mem_Ico.mp hn).1
  rw [← cgl_gcd_polynomial_norm χ S hS t]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- A squared bound for the reduced Dirichlet polynomial controls a clipped
Poisson block with the reciprocal reduced modulus as its normalization. -/
theorem cgl_clipped_gcd_sq_le {d r b N M : ℕ} [NeZero (d * r)] [NeZero r]
    (χ : DirichletCharacter ℂ r) (t : ℝ) :
    let ρ := DirichletCharacter.changeLevel (dvd_mul_left r d) χ
    let k (n : ℕ) : ℤ := if 0 < t then -(n : ℤ) else (n : ℤ)
    let S := Finset.Ico (max 1 b) (min M (b + N))
    let U := (S.filter (fun n ↦ (d * r).gcd n = d)).image (fun n ↦ n / d)
    ‖∑ n ∈ (Finset.range N).filter (fun n ↦ (d * r).gcd (b + n) = d),
            if b + n ∈ Finset.Ico 1 M then
              ((((d * r : ℕ) : ℂ)⁻¹) *
                  gaussSum ρ (ZMod.stdAddChar.mulShift (k (b + n) : ZMod (d * r)))) *
                Complex.exp ((t * Real.log (b + n : ℕ) : ℝ) * Complex.I)
            else 0‖ ^
        2 ≤
      ‖∑ j ∈ U, χ⁻¹ (k j : ZMod r) * Complex.exp ((t * Real.log j : ℝ) * Complex.I)‖ ^ 2 /
        (r : ℝ) := by
  intro ρ k S U
  rw [cgl_clipped_gcd_norm χ t, mul_pow]
  let C := (Finset.univ.filter (fun u ↦ ZMod.unitsMap (dvd_mul_left r d) u = 1)).card
  have hC : (C : ℝ) ≤ d := Nat.cast_le.mpr (cgl_units_reduction_fiber_le (d := d) (r := r) 1)
  have hG : ‖gaussSum ρ (ZMod.stdAddChar.mulShift (d : ZMod (d * r)))‖ ^ 2 ≤ (d : ℝ) ^ 2 * r := by
    rw [show _ = (C : ℂ) * gaussSum χ ZMod.stdAddChar from cgl_gauss_representative_eq χ]
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_real,
      Real.norm_of_nonneg (Nat.cast_nonneg _), mul_pow]
    exact
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg C) hC 2) (cgl_standard_gauss_norm_sq_le χ)
        (sq_nonneg _) (sq_nonneg _)
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (fun hz ↦ NeZero.ne (d * r) (by rw [hz, zero_mul]))
  have hnorm :
    (‖gaussSum ρ (ZMod.stdAddChar.mulShift (d : ZMod (d * r)))‖ / (d * r : ℕ)) ^ 2 ≤ (r : ℝ)⁻¹ := by
    rw [div_pow]
    refine (div_le_div_of_nonneg_right hG (sq_nonneg _)).trans_eq ?_
    rw [Nat.cast_mul]
    rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hd), sq (r : ℝ), ← div_div,
      div_self (Nat.cast_ne_zero.mpr (NeZero.ne r)), one_div]
  conv_rhs => rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)

/-- Group a fixed finite frequency sum by the gcd of the positive frequency
with the modulus. The signed frequency can be chosen separately for each sum. -/
theorem cgl_signed_gauss_blocks {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (S : Finset ℕ)
    (u : ℕ → ℕ) (k : ℕ → ℤ) (hk : ∀ n, (k n).natAbs = u n) (a : ℕ → ℂ) :
    let r := q / χ.conductor
    let z (n : ℕ) := a n * gaussSum χ (ZMod.stdAddChar.mulShift (k n : ZMod q))
    (∑ n ∈ S, z n) = ∑ d ∈ r.divisors, ∑ n ∈ S.filter (fun n ↦ q.gcd (u n) = d), z n := by
  intro r z
  let g (n : ℕ) := q.gcd (u n)
  let U := S.filter (fun n ↦ g n ∣ r)
  have hr : r ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level)
        (Nat.pos_of_ne_zero χ.conductor_ne_zero)).ne'
  have hmap (n : ℕ) (hn : n ∈ U) : g n ∈ r.divisors :=
    Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hn).2, hr⟩
  calc
    _ = ∑ n ∈ U, z n := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hU ↦ ?_
      have hz : gaussSum χ (ZMod.stdAddChar.mulShift (k n : ZMod q)) = 0 := by
        by_contra! hne
        have hd := cgl_gauss_gcd_dvd χ _ hne
        rw [cgl_frequency_gcd_eq, hk n] at hd
        exact hU (Finset.mem_filter.mpr ⟨hn, hd⟩)
      simp only [z, hz, mul_zero]
    _ = ∑ d ∈ r.divisors, ∑ n ∈ U.filter (fun n ↦ g n = d), z n :=
      (Finset.sum_fiberwise_of_maps_to hmap z).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext n
      simp only [U, Finset.mem_filter]
      exact
        ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦
          ⟨⟨h.1, (show q.gcd (u n) ∣ r from h.2 ▸ (Nat.mem_divisors.mp hd).1)⟩, h.2⟩⟩

/-- Apply Cauchy–Schwarz across the complementary-modulus divisors when
bounding a signed Gauss-weighted frequency sum in squared norm. -/
theorem cgl_signed_gauss_blocks_sq_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (S : Finset ℕ)
    (u : ℕ → ℕ) (k : ℕ → ℤ) (hk : ∀ n, (k n).natAbs = u n) (a : ℕ → ℂ) :
    let r := q / χ.conductor
    let z (n : ℕ) := a n * gaussSum χ (ZMod.stdAddChar.mulShift (k n : ZMod q))
    ‖∑ n ∈ S, z n‖ ^ 2 ≤
      (q.divisors.card : ℝ) *
        ∑ d ∈ r.divisors, ‖∑ n ∈ S.filter (fun n ↦ q.gcd (u n) = d), z n‖ ^ 2 := by
  intro r z
  rw [cgl_signed_gauss_blocks χ S u k hk a]
  let f (d : ℕ) := ∑ n ∈ S.filter (fun n ↦ q.gcd (u n) = d), z n
  have h := Finset.sum_mul_sq_le_sq_mul_sq r.divisors (fun d ↦ ‖f d‖) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_comm] at h
  have hr : r ∣ q := Nat.div_dvd_of_dvd χ.conductor_dvd_level
  have hc : (r.divisors.card : ℝ) ≤ q.divisors.card :=
    Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd (NeZero.ne q) hr))
  exact
    ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans h).trans
      (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Split a normalized, truncated Poisson frequency block by gcd after choosing
the sign from the height and keeping the logarithmic phase in each block. -/
theorem cgl_poisson_gcd_blocks_sq_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (S U : Finset ℕ) (u : ℕ → ℕ) (t : ℝ) :
    let k (n : ℕ) : ℤ := if 0 < t then -(u n : ℤ) else (u n : ℤ)
    let z (n : ℕ) :=
      if u n ∈ U then
        ((q : ℂ)⁻¹ * gaussSum χ (ZMod.stdAddChar.mulShift (k n : ZMod q))) *
          Complex.exp ((t * Real.log (u n) : ℝ) * Complex.I)
      else 0
    ‖∑ n ∈ S, z n‖ ^ 2 ≤
      (q.divisors.card : ℝ) *
        ∑ d ∈ (q / χ.conductor).divisors, ‖∑ n ∈ S.filter (fun n ↦ q.gcd (u n) = d), z n‖ ^ 2 := by
  intro k z
  let a (n : ℕ) : ℂ :=
    if u n ∈ U then (q : ℂ)⁻¹ * Complex.exp ((t * Real.log (u n) : ℝ) * Complex.I) else 0
  have hk (n : ℕ) : (k n).natAbs = u n := by
    dsimp only [k]
    split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]
  have hz (n : ℕ) : a n * gaussSum χ (ZMod.stdAddChar.mulShift (k n : ZMod q)) = z n := by
    dsimp only [a, z]
    split_ifs
    · ac_rfl
    · rw [zero_mul]
  simpa only [hz] using cgl_signed_gauss_blocks_sq_le χ S u k hk a

/-- A divisor of the complementary conductor factor can be removed from
the level. The quotient character lifts back to the original character. -/
theorem cgl_gcd_character_lift {q g : ℕ} [NeZero q] (ρ : DirichletCharacter ℂ q)
    (hg : g ∣ q / ρ.conductor) :
    ∃ (h : q / g ∣ q) (ψ : DirichletCharacter ℂ (q / g)),
      ρ = DirichletCharacter.changeLevel h ψ := by
  have hd := ρ.conductor_dvd_level
  have hgq := hg.trans (Nat.div_dvd_of_dvd hd)
  have hc : ρ.conductor ∣ q / g :=
    (Nat.dvd_div_iff_mul_dvd hgq).mpr (mul_comm g ρ.conductor ▸ (Nat.dvd_div_iff_mul_dvd hd).mp hg)
  let h := Nat.div_dvd_of_dvd hgq
  exact (ρ.mem_conductorSet_iff_conductor_dvd h).mpr hc

/-- Choose a reduced character for a clipped block under the divisor condition
used by the Poisson gcd decomposition. The squared block then costs `1 / (q / g)`. -/
theorem cgl_choose_clipped_gcd {q g b N M : ℕ} [NeZero q] (ρ : DirichletCharacter ℂ q)
    (hg : g ∣ q / ρ.conductor) (t : ℝ) :
    let k (n : ℕ) : ℤ := if 0 < t then -(n : ℤ) else (n : ℤ)
    let S := Finset.Ico (max 1 b) (min M (b + N))
    let U := (S.filter (fun n ↦ q.gcd n = g)).image (fun n ↦ n / g)
    ∃ (h : q / g ∣ q) (ψ : DirichletCharacter ℂ (q / g)),
      ρ = DirichletCharacter.changeLevel h ψ ∧
        ‖∑ n ∈ (Finset.range N).filter (fun n ↦ q.gcd (b + n) = g),
                if b + n ∈ Finset.Ico 1 M then
                  ((q : ℂ)⁻¹ * gaussSum ρ (ZMod.stdAddChar.mulShift (k (b + n) : ZMod q))) *
                    Complex.exp ((t * Real.log (b + n : ℕ) : ℝ) * Complex.I)
                else 0‖ ^
            2 ≤
          ‖∑ j ∈ U, ψ⁻¹ (k j : ZMod (q / g)) * Complex.exp ((t * Real.log j : ℝ) * Complex.I)‖ ^ 2 /
            ((q / g : ℕ) : ℝ) := by
  have hgq := hg.trans (Nat.div_dvd_of_dvd ρ.conductor_dvd_level)
  have hpos := Nat.pos_of_dvd_of_pos hgq (NeZero.pos q)
  obtain ⟨r, hr⟩ := hgq
  subst q
  have : NeZero r := ⟨fun h ↦ NeZero.ne (g * r) (by rw [h, mul_zero])⟩
  have h := cgl_gcd_character_lift ρ hg
  rw [Nat.mul_div_cancel_left r hpos] at h
  obtain ⟨h, ψ, hψ⟩ := h
  dsimp only
  rw [Nat.mul_div_cancel_left r hpos]
  refine ⟨h, ψ, hψ, ?_⟩
  rw [hψ]
  exact cgl_clipped_gcd_sq_le ψ t

/-- Choose the descended character at the quotient level when the removed
factor divides the complementary conductor. The value outside that range is trivial. -/
noncomputable def cglGcdCharacter {q : ℕ} [NeZero q] (ρ : DirichletCharacter ℂ q) (g : ℕ) :
    DirichletCharacter ℂ (q / g) :=
  if hg : g ∣ q / ρ.conductor then
    Classical.choose (Classical.choose_spec (cgl_gcd_character_lift ρ hg))
  else 1

/-- The descended character lifts back to the original one for every valid divisor. -/
theorem cgl_gcd_character_spec {q g : ℕ} [NeZero q] (ρ : DirichletCharacter ℂ q)
    (hg : g ∣ q / ρ.conductor) (h : q / g ∣ q) :
    ρ = DirichletCharacter.changeLevel h (cglGcdCharacter ρ g) := by
  rw [cglGcdCharacter, dite_eq_left hg]
  exact Classical.choose_spec (Classical.choose_spec (cgl_gcd_character_lift ρ hg))

/-- Bound a clipped block by the uniquely descended character, so the same
choice can be used for all dyadic blocks of each sample pair. -/
theorem cgl_clipped_gcd_bound {q g b N M : ℕ} [NeZero q] (ρ : DirichletCharacter ℂ q)
    (hg : g ∣ q / ρ.conductor) (t : ℝ) :
    let k (n : ℕ) : ℤ := if 0 < t then -(n : ℤ) else (n : ℤ)
    let S := Finset.Ico (max 1 b) (min M (b + N))
    let U := (S.filter (fun n ↦ q.gcd n = g)).image (fun n ↦ n / g)
    let ψ := cglGcdCharacter ρ g
    ‖∑ n ∈ (Finset.range N).filter (fun n ↦ q.gcd (b + n) = g),
            if b + n ∈ Finset.Ico 1 M then
              ((q : ℂ)⁻¹ * gaussSum ρ (ZMod.stdAddChar.mulShift (k (b + n) : ZMod q))) *
                Complex.exp ((t * Real.log (b + n : ℕ) : ℝ) * Complex.I)
            else 0‖ ^
        2 ≤
      ‖∑ j ∈ U, ψ⁻¹ (k j : ZMod (q / g)) * Complex.exp ((t * Real.log j : ℝ) * Complex.I)‖ ^ 2 /
        ((q / g : ℕ) : ℝ) := by
  intro k S U ψ
  obtain ⟨h, ψ', hψ', hb⟩ := cgl_choose_clipped_gcd (g := g) (b := b) (N := N) (M := M) ρ hg t
  have he : ψ' = ψ :=
    (DirichletCharacter.changeLevel_injective h) (hψ'.symm.trans (cgl_gcd_character_spec ρ hg h))
  rwa [← he]

/-- The sign of an integer frequency changes a Dirichlet polynomial only
by the value of its character at minus one, which has absolute value one. -/
theorem cgl_signed_character_norm {r : ℕ} (ψ : DirichletCharacter ℂ r) (S : Finset ℕ) (a : ℕ → ℂ)
    (neg : Prop) [Decidable neg] :
    let k (n : ℕ) : ℤ := if neg then -(n : ℤ) else (n : ℤ)
    ‖∑ n ∈ S, ψ (k n : ZMod r) * a n‖ = ‖∑ n ∈ S, ψ (n : ZMod r) * a n‖ := by
  intro k
  by_cases h : neg
  · have he (n : ℕ) : ψ (k n : ZMod r) = ψ (-1 : ZMod r) * ψ (n : ZMod r) := by
      dsimp only [k]
      rw [ite_eq_left h, Int.cast_neg, Int.cast_natCast, ← neg_one_mul, map_mul]
    simp only [he, mul_assoc, ← Finset.mul_sum, norm_mul]
    have hunit : ‖ψ (-1 : ZMod r)‖ = 1 := by exact ψ.unit_norm_eq_one (-1 : (ZMod r)ˣ)
    rw [hunit, one_mul]
  · simp only [k, ite_eq_right h, Int.cast_natCast]

/-- The interval of reduced frequencies has ceiling endpoints. The remaining
gcd condition says exactly that the reduced frequency is coprime to the quotient level. -/
theorem cgl_reduced_Ico_support {q g lo hi : ℕ} [NeZero q] (hg : g ∣ q) :
    ((Finset.Ico lo hi).filter (fun n ↦ q.gcd n = g)).image (fun n ↦ n / g) =
      (Finset.Ico ⌈(lo : ℝ) / g⌉₊ ⌈(hi : ℝ) / g⌉₊).filter (fun n ↦ (q / g).Coprime n) := by
  have hp := Nat.pos_of_dvd_of_pos hg (NeZero.pos q)
  have hp' : (0 : ℝ) < g := Nat.cast_pos.mpr hp
  obtain ⟨r, hq⟩ := hg
  subst q
  ext n
  rw [cgl_nat_gcd_support hp]
  simp only [Finset.mem_Ico, Finset.mem_filter, Nat.mul_div_cancel_left r hp, Nat.ceil_le,
    Nat.lt_ceil, div_le_iff₀ hp', lt_div_iff₀ hp', ← Nat.cast_mul, Nat.cast_le, Nat.cast_lt]

/-- Extend a coprime-filtered Dirichlet sum to the whole reduced interval.
The character vanishes at every removed nonunit frequency. -/
theorem cgl_coprime_sum_eq {r : ℕ} [NeZero r] (ψ : DirichletCharacter ℂ r) (S : Finset ℕ)
    (a : ℕ → ℂ) :
    (∑ n ∈ S.filter (fun n ↦ r.Coprime n), ψ (n : ZMod r) * a n) =
      ∑ n ∈ S, ψ (n : ZMod r) * a n := by
  refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot ↦ ?_
  have hnu : ¬IsUnit (n : ZMod r) := fun h ↦
    hnot (Finset.mem_filter.mpr ⟨hn, ((ZMod.isUnit_iff_coprime n r).mp h).symm⟩)
  rw [MulChar.map_nonunit ψ hnu, zero_mul]

/-- On any finite support, replace a Dirichlet character by its primitive
character and retain only the coefficients coprime to the original modulus. -/
theorem cgl_primitive_sum_eq {r : ℕ} [NeZero r] (ψ : DirichletCharacter ℂ r) (S : Finset ℕ)
    (a : ℕ → ℂ) :
    (∑ n ∈ S, ψ (n : ZMod r) * a n) =
      ∑ n ∈ S.filter (fun n ↦ r.Coprime n), ψ.primitiveCharacter (n : ZMod ψ.conductor) * a n := by
  rw [← cgl_coprime_sum_eq ψ S a]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hc : n.Coprime r := (Finset.mem_filter.mp hn).2.symm
  have hp :=
    ψ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ)) (Nat.isCoprime_iff_coprime.mpr hc)
  rw [Int.cast_natCast, Int.cast_natCast] at hp
  rw [hp]

/-- Descending through a removed divisor preserves the conductor of the
quotient character that occurs in every reduced Poisson block. -/
theorem cgl_gcd_character_conductor {q g : ℕ} [NeZero q] (ρ : DirichletCharacter ℂ q)
    (hg : g ∣ q / ρ.conductor) : (cglGcdCharacter ρ g).conductor = ρ.conductor := by
  have h := Nat.div_dvd_of_dvd (hg.trans (Nat.div_dvd_of_dvd ρ.conductor_dvd_level))
  exact
    (DirichletCharacter.conductor_changeLevel _ h).symm.trans
      (congrArg DirichletCharacter.conductor (cgl_gcd_character_spec ρ hg h).symm)

/-- The primitive inverse character in a reduced block agrees pointwise with
the primitive inverse character of the original ratio. -/
theorem cgl_gcd_primitive_apply {q g : ℕ} [NeZero q] (ρ : DirichletCharacter ℂ q)
    (hg : g ∣ q / ρ.conductor) (n : ℕ) :
    let ψ := (cglGcdCharacter ρ g)⁻¹
    ψ.primitiveCharacter (n : ZMod ψ.conductor) =
      (ρ⁻¹).primitiveCharacter (n : ZMod (ρ⁻¹).conductor) := by
  intro ψ
  have h := Nat.div_dvd_of_dvd (hg.trans (Nat.div_dvd_of_dvd ρ.conductor_dvd_level))
  have he : ρ⁻¹ = DirichletCharacter.changeLevel h ψ := by
    dsimp only [ψ]
    rw [map_inv, ← cgl_gcd_character_spec ρ hg h]
  have h' := (DirichletCharacter.primitiveCharacter_changeLevel_apply h ψ (n : ℤ)).symm
  rw [← he, Int.cast_natCast, Int.cast_natCast] at h'
  exact h'

/-- Exchange the sample-pair sum with the divisor sum. For a fixed removed
divisor, retain exactly the pairs whose conductor divides the reduced modulus. -/
theorem cgl_swap_conductor_divisors {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι] (d : ι → ι → ℕ)
    (hd : ∀ i j, d i j ∣ q) (F : ι → ι → ℕ → ℝ) :
    (∑ i, ∑ j, ∑ g ∈ (q / d i j).divisors, F i j g) =
      ∑ g ∈ q.divisors, ∑ i, ∑ j, if d i j ∣ q / g then F i j g else 0 := by
  calc
    _ = ∑ i, ∑ j, ∑ g ∈ q.divisors, if d i j ∣ q / g then F i j g else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext g
      simp only [Finset.mem_filter, Nat.mem_divisors]
      have hr : q / d i j ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) (hd i j))
            (Nat.pos_of_dvd_of_pos (hd i j) (NeZero.pos q))).ne'
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hgq := h.1.trans (Nat.div_dvd_of_dvd (hd i j))
        refine ⟨⟨hgq, NeZero.ne q⟩, (Nat.dvd_div_iff_mul_dvd hgq).mpr ?_⟩
        rw [Nat.mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd (hd i j)).mp h.1
      · refine ⟨(Nat.dvd_div_iff_mul_dvd (hd i j)).mpr ?_, hr⟩
        rw [Nat.mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd h.1.1).mp h.2
    _ = _ := by simp_rw [Finset.sum_comm (s := Finset.univ) (t := q.divisors)]

/-- A nonnegative band width and positive length give a nonnegative upper
frequency endpoint. The numerator is a modulus times an absolute height. -/
private theorem smooth_band_endpoint_nonneg (q : ℕ) (t : ℝ) {L δ : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ) :
    0 ≤ (q : ℝ) * |t| / (2 * Real.pi * L * (1 + 2 * δ)) := by
  exact
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hL.le)
        (add_nonneg zero_le_one (mul_nonneg zero_le_two hδ)))

/-- Bound a stationary band using only the dyadic prefix energy below the
frequency cutoff determined by the height bound. The global cutoff still governs the tail and
the stationary approximation errors. -/
theorem cgl_poisson_band_local_le {q : ℕ} [NeZero q] {L t δ C D X H : ℝ} (hL : 0 < L) (ht : t ≠ 0)
    (hδ : 0 < δ) (hδ₄ : δ ≤ 1 / 4) (hC : 0 ≤ C) (hD : 0 ≤ D) (hH : |t| ≤ H) (w : ℝ → ℝ) (w' : ℝ → ℂ)
    (a : ℕ → ℂ) (m : ℕ) (hm : ⌈min X ((q : ℝ) * H / (2 * Real.pi * L) + 1)⌉₊ ≤ 2 ^ m)
    (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt (fun u ↦ Complex.ofReal (w u ^ 2)) (w' x) x)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖Complex.ofReal (w x ^ 2)‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    let lo := (q : ℝ) * |t| / (2 * Real.pi * L * (2 - 2 * δ))
    let hi := (q : ℝ) * |t| / (2 * Real.pi * L * (1 + 2 * δ))
    let V := (intFrequencyBlock X).erase 0
    let S :=
      ((V.filter (fun k : ℤ ↦ t * ((k : ℝ) / q) < 0)).image Int.natAbs).filter
        (fun n : ℕ ↦ lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ hi)
    let y (n : ℕ) := (q : ℝ) * |t| / (2 * Real.pi * L * n)
    let A (n : ℕ) := if n < ⌈min X ((q : ℝ) * H / (2 * Real.pi * L) + 1)⌉₊ then a n else 0
    let B := Real.sqrt ((m + 1 : ℝ) * cglDyadicPrefixEnergy A m)
    ‖∑ n ∈ S, a n * ((y n : ℂ) * (w (y n) ^ 2 : ℝ))‖ ≤ (3 * C + 2 * D) * (2 * B) := by
  intro lo hi V S y A B
  let Y := (q : ℝ) * H / (2 * Real.pi * L) + 1
  have hhi : hi < Y := cgl_stationary_band_cutoff hL hδ.le hH
  have hhi₀ : 0 ≤ hi := by
    dsimp only [hi]
    exact smooth_band_endpoint_nonneg q t hL hδ.le
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hprefix (b : ℕ) (hb : b ≤ ⌈min X Y⌉₊) : ‖∑ n ∈ Finset.range b, a n‖ ≤ B := by
    have he : (∑ n ∈ Finset.range b, a n) = ∑ n ∈ Finset.range b, A n := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn' : n < ⌈min X ((q : ℝ) * H / (2 * Real.pi * L) + 1)⌉₊ :=
        (Finset.mem_range.mp hn).trans_le hb
      simp only [A, ite_eq_left hn']
    rw [he]
    exact
      (Real.le_sqrt (norm_nonneg _)
            (mul_nonneg ((Nat.cast_add_one_pos _).le) (cgl_dyadic_prefix_energy_nonneg A m))).mpr
        (cgl_dyadic_prefix_norm_sq_le A (hb.trans hm))
  refine
    cgl_poisson_band_amplitude_le hL ht hδ hδ₄ hC hD (mul_nonneg zero_le_two hB) w w' V a hw hamp
      hder ?_
  intro j
  rw [cgl_stationary_prefix_clip (q := q) ht hhi j]
  exact cgl_truncated_prefix_norm_le ht hhi₀ hB a hprefix j

/-- The minimum of the global cutoff and the cutoff from a height upper bound
is admissible for the pair-dependent stationary residual estimate. -/
theorem cgl_stationary_cutoff_admissible {q : ℕ} {L t H X : ℝ} (hL : 0 < L) (hH : |t| ≤ H) :
    let Z := min X ((q : ℝ) * H / (2 * Real.pi * L) + 1)
    Z ≤ X ∧ (Z = X ∨ (q : ℝ) * |t| / (2 * Real.pi * L * (1 + 2 * cgl_poisson_width t)) < Z) := by
  intro Z
  refine ⟨min_le_left _ _, ?_⟩
  rcases le_total X ((q : ℝ) * H / (2 * Real.pi * L) + 1) with h | h
  · exact Or.inl (min_eq_left h)
  · exact
      Or.inr
        ((cgl_stationary_band_cutoff hL (cgl_poisson_width_bounds t).1.le hH).trans_eq
          (min_eq_right h).symm)

/-- Bound the stationary main energy after clipping the signed frequency sum
to its pair-dependent stationary window. The bound exposes the primitive
character blocks used in the amplified grid. -/
private theorem cgl_clipped_main_energy {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (χ : ι → DirichletCharacter ℂ q) (t : ι → ℝ) (w : ℝ → ℝ) {L C D X : ℝ} (hL : 0 < L) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (w' : ℝ → ℂ)
    (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt (fun y ↦ Complex.ofReal (w y ^ 2)) (w' x) x)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖Complex.ofReal (w x ^ 2)‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) {m : ℕ} (hm : ⌈X⌉₊ ≤ 2 ^ m) (Z : ι → ι → ℝ)
    (hZ : ∀ i j, Z i j ≤ X)
    (hband :
      ∀ i j,
        Z i j = X ∨
          (q : ℝ) * |t i - t j| / (2 * Real.pi * L * (1 + 2 * cgl_poisson_width (t i - t j))) <
            Z i j) :
    let d (i j : ι) := t i - t j
    let ξ (k : ℤ) := (k : ℝ) / q
    let weight (i j : ι) :=
      if 32 ≤ |d i j| then
        (L * (Real.sqrt (2 * Real.pi / |d i j|) * ((3 * C + 2 * D) * 2))) ^ 2 * (m + 1 : ℝ)
      else 0
    let block (l b : ℕ) (i j : ι) (g : ℕ) :=
      let r := q / g
      let ψ := (χ i * (χ j)⁻¹)⁻¹
      let ψ₀ := ψ.primitiveCharacter
      let U :=
        Finset.Ico ⌈((max 1 (2 ^ l * b) : ℕ) : ℝ) / g⌉₊
          ⌈((min ⌈Z i j⌉₊ (2 ^ l * b + 2 ^ l) : ℕ) : ℝ) / g⌉₊
      ‖∑ n ∈ U.filter (fun n ↦ r.Coprime n),
              ψ₀ (n : ZMod ψ.conductor) * Complex.exp ((d i j * Real.log n : ℝ) * Complex.I)‖ ^
          2 /
        (r : ℝ)
    let mainEnergy :=
      ∑ l ∈ Finset.range (m + 1),
        ∑ b ∈ Finset.range (2 ^ (m - l)),
          ∑ g ∈ q.divisors,
            ∑ i,
              ∑ j,
                if (χ i * (χ j)⁻¹).conductor ∣ q / g then
                  weight i j * ((q.divisors.card : ℝ) * block l b i j g)
                else 0
    let a (i j : ι) (k : ℤ) :=
      ((q : ℂ)⁻¹) * gaussSum (χ i * (χ j)⁻¹) (ZMod.stdAddChar.mulShift (k : ZMod q))
    let V := (intFrequencyBlock X).erase 0
    let δ (i j : ι) := cgl_poisson_width (d i j)
    let lo (i j : ι) := (q : ℝ) * |d i j| / (2 * Real.pi * L * (2 - 2 * δ i j))
    let upper (i j : ι) := (q : ℝ) * |d i j| / (2 * Real.pi * L * (1 + 2 * δ i j))
    let S (i j : ι) :=
      ((V.filter (fun k ↦ d i j * ξ k < 0)).image Int.natAbs).filter
        (fun n : ℕ ↦ lo i j ≤ (n : ℝ) ∧ (n : ℝ) ≤ upper i j)
    let y (i j : ι) (n : ℕ) := (q : ℝ) * |d i j| / (2 * Real.pi * L * n)
    let P (i j : ι) :=
      if 32 ≤ |d i j| then
        L *
          (Real.sqrt (2 * Real.pi / |d i j|) *
            ‖∑ n ∈ S i j,
                a i j (if 0 < d i j then -(n : ℤ) else (n : ℤ)) * (y i j n : ℂ) *
                  (w (y i j n) ^ 2 : ℝ) *
                  Complex.exp ((d i j * Real.log n : ℝ) * Complex.I)‖)
      else 0
    (∑ i, ∑ j, P i j ^ 2) ≤ mainEnergy := by
  intro d ξ weight block mainEnergy a V δ lo upper S y P
  let A (i j : ι) (n : ℕ) :=
    if n ∈ Finset.Ico 1 ⌈Z i j⌉₊ then
      a i j (if 0 < d i j then -(n : ℤ) else (n : ℤ)) *
        Complex.exp ((d i j * Real.log n : ℝ) * Complex.I)
    else 0
  let B (i j : ι) := Real.sqrt ((m + 1 : ℝ) * cglDyadicPrefixEnergy (A i j) m)
  let P₀ (i j : ι) :=
    if 32 ≤ |d i j| then L * (Real.sqrt (2 * Real.pi / |d i j|) * ((3 * C + 2 * D) * (2 * B i j)))
    else 0
  have hδ i j := (cgl_poisson_width_bounds (d i j)).1
  have hδ₄ i j := (cgl_poisson_width_bounds (d i j)).2
  have hp (i j : ι) : P i j ^ 2 ≤ P₀ i j ^ 2 := by
    by_cases hi : 32 ≤ |d i j|
    · have hn : d i j ≠ 0 := by
        intro h
        rw [h, abs_zero] at hi
        norm_num only at hi
      dsimp only [P, P₀]
      simp only [hi, ite_true]
      apply
        pow_le_pow_left₀ (mul_nonneg hL.le (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))) _ 2
      apply mul_le_mul_of_nonneg_left _ hL.le
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      have hδpos := hδ i j
      have hupp : 0 ≤ (↑q : ℝ) * |d i j| / (2 * Real.pi * L * (1 + 2 * δ i j)) :=
        smooth_band_endpoint_nonneg q _ hL hδpos.le
      have hB : ∀ i j, 0 ≤ B i j := fun i j ↦ Real.sqrt_nonneg _
      have hprefix (b : ℕ) (hb : b ≤ ⌈Z i j⌉₊) : ‖∑ n ∈ Finset.range b, A i j n‖ ≤ B i j := by
        have hE := cgl_dyadic_prefix_energy_nonneg (A i j) m
        exact
          (Real.le_sqrt (norm_nonneg _) (mul_nonneg ((Nat.cast_add_one_pos _).le) hE)).mpr
            (cgl_dyadic_prefix_norm_sq_le (A i j) (hb.trans ((Nat.ceil_mono (hZ i j)).trans hm)))
      let S' :=
        ((((intFrequencyBlock (Z i j)).erase 0).filter (fun k : ℤ ↦ d i j * ξ k < 0)).image
              Int.natAbs).filter
          (fun n : ℕ ↦ lo i j ≤ (n : ℝ) ∧ (n : ℝ) ≤ upper i j)
      have hS : S i j = S' := by
        rcases hband i j with he | hlt
        · dsimp only [S, S', V]
          rw [he]
        · dsimp only [S, S', V, ξ]
          rw [cgl_truncated_abs_support hn, cgl_truncated_abs_support hn]
          ext n
          simp only [Finset.mem_filter, Finset.mem_Ico, Nat.lt_ceil]
          exact
            ⟨fun ⟨⟨hp, _⟩, hl, hu⟩ ↦ ⟨⟨hp, hu.trans_lt hlt⟩, hl, hu⟩, fun ⟨⟨hp, hx⟩, hl, hu⟩ ↦
              ⟨⟨hp, hx.trans_le (hZ i j)⟩, hl, hu⟩⟩
      have hcut (b : ℕ) : ‖∑ n ∈ (S i j).filter (fun n ↦ n < b), A i j n‖ ≤ 2 * B i j := by
        rw [hS]
        exact
          cgl_truncated_prefix_norm_le (q := q) (X := Z i j) (a := lo i j) hn hupp (hB i j) (A i j)
            hprefix b
      have h :=
        cgl_poisson_band_amplitude_le (q := q) (t := d i j) hL hn (hδ i j) (hδ₄ i j) hC hD
          (mul_nonneg zero_le_two (hB i j)) w w' V (A i j) hw hamp hder hcut
      refine le_trans (le_of_eq ?_) h
      congr 1
      refine Finset.sum_congr rfl fun n hnS ↦ ?_
      have hmemb : n ∈ S i j := hnS
      have hpos : n ∈ Finset.Ico 1 ⌈Z i j⌉₊ := by
        rw [hS] at hmemb
        rw [← cgl_truncated_abs_support (q := q) (X := Z i j) hn]
        exact (Finset.mem_filter.mp hmemb).1
      dsimp only [A, y]
      rw [ite_eq_left hpos]
      ac_rfl
    · simp only [P, P₀, hi, ite_false, le_rfl]
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hp i j).trans ?_
  have hE : (∑ i, ∑ j, P₀ i j ^ 2) = ∑ i, ∑ j, weight i j * cglDyadicPrefixEnergy (A i j) m := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [P₀, weight]
    split_ifs
    · have hn : 0 ≤ (m + 1 : ℝ) * cglDyadicPrefixEnergy (A i j) m :=
        mul_nonneg ((Nat.cast_add_one_pos _).le) (cgl_dyadic_prefix_energy_nonneg _ _)
      dsimp only [B]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hn]
      ring
    · rw [zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [hE, cgl_dyadic_pair_energy_eq]
  refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
  rw [←
    cgl_swap_conductor_divisors (fun i j ↦ (χ i * (χ j)⁻¹).conductor)
      (fun i j ↦ (χ i * (χ j)⁻¹).conductor_dvd_level)]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hwgt : 0 ≤ weight i j := by
    dsimp only [weight]
    split_ifs
    · exact mul_nonneg (sq_nonneg _) (Nat.cast_add_one_pos m).le
    · exact le_rfl
  apply mul_le_mul_of_nonneg_left _ hwgt
  refine
    (cgl_poisson_gcd_blocks_sq_le (χ i * (χ j)⁻¹) (Finset.range (2 ^ l)) (Finset.Ico 1 ⌈Z i j⌉₊)
          (fun n ↦ 2 ^ l * b + n) (d i j)).trans
      ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun g hg ↦ ?_
  let ρ := χ i * (χ j)⁻¹
  have hg' : g ∣ q / ρ.conductor := Nat.dvd_of_mem_divisors hg
  have hqg : g ∣ q := hg'.trans (Nat.div_dvd_of_dvd ρ.conductor_dvd_level)
  have : NeZero (q / g) :=
    ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hqg)
          (Nat.pos_of_dvd_of_pos hqg (NeZero.pos q))).ne'⟩
  have h := cgl_clipped_gcd_bound (b := 2 ^ l * b) (N := 2 ^ l) (M := ⌈Z i j⌉₊) ρ hg' (d i j)
  dsimp only at h
  rw [cgl_signed_character_norm (cglGcdCharacter ρ g)⁻¹ _ _ (0 < d i j),
    cgl_reduced_Ico_support hqg, cgl_coprime_sum_eq, cgl_primitive_sum_eq] at h
  simpa only [cgl_gcd_primitive_apply ρ hg'] using h

/-- Control the exact nonzero Poisson residual by stationary Dirichlet polynomial energy,
finite Fourier approximation error, and residue-wise truncation tails. Height separation
bounds both the direct Fourier error at small heights and the approximation error at large heights.
The stationary term uses primitive-character polynomials on coprime frequency supports.
The stationary cutoff may vary with the sample pair. The two errors and tail
use the global cutoff. -/
theorem cgl_poisson_residual_clipped {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι] (hq : Squarefree q)
    (χ : ι → DirichletCharacter ℂ q) (t : ι → ℝ) {u R : ℝ} (hu : 0 < u) (hR : 0 ≤ R)
    (hwindow : ∀ i j, |t j - t i| ≤ R) (hsep : ∀ i j, χ i = χ j → i ≠ j → u ≤ |t i - t j|)
    (w : ℝ → ℝ) (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) (hc : Continuous w) (h₁ : w 1 = 0)
    (h₂ : w 2 = 0) {L C D : ℝ} (hL : 0 < L) (f : ι → ι → SchwartzMap ℝ ℂ)
    (hf :
      ∀ i j x,
        f i j x = (w (x / L) ^ 2 : ℝ) * Complex.exp ((-((t i - t j) * Real.log x) : ℝ) * Complex.I))
    (w' : ℝ → ℂ) (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt (fun y ↦ Complex.ofReal (w y ^ 2)) (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc 1 2)) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖Complex.ofReal (w x ^ 2)‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) {X T : ℝ} (hX : 0 < X) (hT : 0 ≤ T) {m : ℕ}
    (hm : ⌈X⌉₊ ≤ 2 ^ m) (Z : ι → ι → ℝ) (hZ : ∀ i j, Z i j ≤ X)
    (hband :
      ∀ i j,
        Z i j = X ∨
          (q : ℝ) * |t i - t j| / (2 * Real.pi * L * (1 + 2 * cgl_poisson_width (t i - t j))) <
            Z i j)
    (U : Finset ℕ) (hiU : ∀ n : ℤ, (∀ m ∈ U, (m : ℤ) ≠ n) → w ((n : ℝ) / L) = 0) :
    let d (i j : ι) := t i - t j
    let ξ (k : ℤ) := (k : ℝ) / q
    let weight (i j : ι) :=
      if 32 ≤ |d i j| then
        (L * (Real.sqrt (2 * Real.pi / |d i j|) * ((3 * C + 2 * D) * 2))) ^ 2 * (m + 1 : ℝ)
      else 0
    let block (l b : ℕ) (i j : ι) (g : ℕ) :=
      let r := q / g
      let ψ := (χ i * (χ j)⁻¹)⁻¹
      let ψ₀ := ψ.primitiveCharacter
      let U :=
        Finset.Ico ⌈((max 1 (2 ^ l * b) : ℕ) : ℝ) / g⌉₊
          ⌈((min ⌈Z i j⌉₊ (2 ^ l * b + 2 ^ l) : ℕ) : ℝ) / g⌉₊
      ‖∑ n ∈ U.filter (fun n ↦ r.Coprime n),
              ψ₀ (n : ZMod ψ.conductor) * Complex.exp ((d i j * Real.log n : ℝ) * Complex.I)‖ ^
          2 /
        (r : ℝ)
    let mainEnergy :=
      ∑ l ∈ Finset.range (m + 1),
        ∑ b ∈ Finset.range (2 ^ (m - l)),
          ∑ g ∈ q.divisors,
            ∑ i,
              ∑ j,
                if (χ i * (χ j)⁻¹).conductor ∣ q / g then
                  weight i j * ((q.divisors.card : ℝ) * block l b i j g)
                else 0
    let K₀ := L * (32 * C + 20 * D)
    let H₀ := (1 + u⁻¹) * (3 + 2 * Real.log (R / u + 2))
    let B₀ := (Fintype.card ι : ℝ) * H₀ * (K₀ * (2 * (⌈X⌉₊ * q.divisors.card) : ℕ)) ^ 2
    let K₁ := L * (12 * C + D)
    let B₁ := (Fintype.card ι : ℝ) * H₀ * (K₁ * (2 * (⌈X⌉₊ * q.divisors.card) : ℕ)) ^ 2
    let g (i j : ι) (r : ZMod q) (k : ℤ) :=
      ((q : ℝ)⁻¹ : ℝ) •
        ((FourierTransform.fourier (f i j) : ℝ → ℂ) (ξ k) *
          AddCircle.fourier k (((r.val : ℝ) / q : ℝ) : UnitAddCircle))
    let K (i j : ι) := ∑ r : ZMod q, (χ i r * star (χ j r)) * g i j r 0
    let J (i j : ι) :=
      dirichletCorrelation U (fun n ↦ (w (n / L) : ℂ)) (χ i, t i) (χ j, t j) - K i j
    (∀ i j r, ‖∑' k, if k ∈ intFrequencyBlock X then 0 else g i j r k‖ ≤ T) →
      (∑ i, ∑ j, ‖J i j‖ ^ 2) ≤
        (Real.sqrt mainEnergy + Real.sqrt (B₁ + B₀) + (Fintype.card ι : ℝ) * ((q : ℝ) * T)) ^
          2 := by
  intro d ξ weight block mainEnergy K₀ H₀ B₀ K₁ B₁ g K J ht
  let a (i j : ι) (k : ℤ) :=
    ((q : ℂ)⁻¹) * gaussSum (χ i * (χ j)⁻¹) (ZMod.stdAddChar.mulShift (k : ZMod q))
  let V := (intFrequencyBlock X).erase 0
  let δ (i j : ι) := cgl_poisson_width (d i j)
  let lo (i j : ι) := (q : ℝ) * |d i j| / (2 * Real.pi * L * (2 - 2 * δ i j))
  let upper (i j : ι) := (q : ℝ) * |d i j| / (2 * Real.pi * L * (1 + 2 * δ i j))
  let S (i j : ι) :=
    ((V.filter (fun k ↦ d i j * ξ k < 0)).image Int.natAbs).filter
      (fun n : ℕ ↦ lo i j ≤ (n : ℝ) ∧ (n : ℝ) ≤ upper i j)
  let y (i j : ι) (n : ℕ) := (q : ℝ) * |d i j| / (2 * Real.pi * L * n)
  let P (i j : ι) :=
    if 32 ≤ |d i j| then
      L *
        (Real.sqrt (2 * Real.pi / |d i j|) *
          ‖∑ n ∈ S i j,
              a i j (if 0 < d i j then -(n : ℤ) else (n : ℤ)) * (y i j n : ℂ) *
                (w (y i j n) ^ 2 : ℝ) *
                Complex.exp ((d i j * Real.log n : ℝ) * Complex.I)‖)
    else 0
  let F (i j : ι) :=
    let ρ := χ i * (χ j)⁻¹
    let M :=
      ((q : ℝ)⁻¹ * Real.sqrt ρ.conductor) * (2 * (⌈X⌉₊ * (q / ρ.conductor).divisors.card) : ℕ)
    let B :=
      if 32 ≤ |d i j| then (32 * C + 20 * D) / |d i j| ^ (3 / 5 : ℝ)
      else (12 * C + D) / Real.sqrt (max 1 |d i j|)
    M * (L * B)
  let F₀ := ∑ i, ∑ j, if 32 ≤ |d i j| then 0 else F i j ^ 2
  let H := Real.sqrt (∑ i, ∑ j, P i j ^ 2) + Real.sqrt (∑ i, ∑ j, F i j ^ 2)
  have hH : 0 ≤ H := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hV (k : ℤ) (hk : k ∈ V) : k ≠ 0 := (Finset.mem_erase.mp hk).1
  have hδ i j := (cgl_poisson_width_bounds (d i j)).1
  have hδ₄ i j := (cgl_poisson_width_bounds (d i j)).2
  have h :=
    cgl_poisson_dirichlet_energy χ t w hz hc h₁ h₂ hL δ hδ hδ₄ f hf w' hw hw' hC hD hamp hder V hV
  have hb := cgl_poisson_residual_energy (F := H ^ 2) χ t w hX hT U hiU f hf
  dsimp only at hb
  rw [Real.sqrt_sq hH] at hb
  refine (hb (le_trans ?_ (h.trans ?_)) ht).trans ?_
  · apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    apply le_of_eq
    congr 2
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    ring
  · apply pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) _ 2
    apply add_le_add le_rfl (Real.sqrt_le_sqrt ?_)
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    let B :=
      L *
        (if 32 ≤ |d i j| then
          (24 * C + 4 * D) / (|d i j| * δ i j) + 8 * C * |d i j| * (δ i j) ^ 4 +
            16 * D * (δ i j) ^ 2
        else (12 * C + D) / Real.sqrt (max 1 |d i j|))
    have hδpos := hδ i j
    have hB : 0 ≤ B := by
      dsimp only [B]
      apply mul_nonneg hL.le
      split_ifs
      · exact
          add_nonneg
            (add_nonneg
              (div_nonneg
                (add_nonneg (mul_nonneg (by norm_num only) hC) (mul_nonneg zero_le_four hD))
                (mul_nonneg (abs_nonneg _) hδpos.le))
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num only) hC) (abs_nonneg _))
                (pow_nonneg hδpos.le _)))
            (mul_nonneg (mul_nonneg (by norm_num only) hD) (sq_nonneg _))
      · exact div_nonneg (smooth_height_nonneg hC hD) (Real.sqrt_nonneg _)
    apply pow_le_pow_left₀ (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hB) _ 2
    refine
      (mul_le_mul_of_nonneg_right
            (cgl_normalized_gauss_mass_le hq (χ i * (χ j)⁻¹) V
              (intFrequencyBlock_nonzero_bounds hX).2)
            hB).trans
        ?_
    apply
      mul_le_mul_of_nonneg_left _
        (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg q)) (Real.sqrt_nonneg _))
          (Nat.cast_nonneg _))
    apply mul_le_mul_of_nonneg_left _ hL.le
    split_ifs with hlarge
    · exact cgl_poisson_width_error_le hlarge hD
    · exact le_rfl
  · apply
      pow_le_pow_left₀
        (add_nonneg hH (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hT))) _ 2
    apply add_le_add _ le_rfl
    apply add_le_add
    · apply Real.sqrt_le_sqrt
      exact cgl_clipped_main_energy χ t w hL hC hD w' hw hamp hder hm Z hZ hband
    · apply Real.sqrt_le_sqrt
      let r (i j : ι) := (χ i * (χ j)⁻¹).conductor
      let F₁ (i j : ι) :=
        if 32 ≤ |d i j| then
          (((q : ℝ)⁻¹ * Real.sqrt (r i j)) * (2 * (⌈X⌉₊ * (q / r i j).divisors.card) : ℕ) *
              (K₀ / |d i j| ^ (3 / 5 : ℝ))) ^
            2
        else 0
      have hlarge : (∑ i, ∑ j, F₁ i j) ≤ B₀ :=
        cgl_large_height_error_energy χ t hu hR
          (mul_nonneg hL.le
            (add_nonneg (mul_nonneg (by norm_num only) hC) (mul_nonneg (by norm_num only) hD)))
          hwindow hsep
      let W (i j : ι) := if 32 ≤ |d i j| then 0 else K₁ ^ 2 / max 1 |d i j|
      have hW (i j : ι) : W i j ≤ K₁ ^ 2 / max 1 |d i j| := by
        dsimp only [W]
        split_ifs
        · exact div_nonneg (sq_nonneg _) (zero_le_one.trans (le_max_left _ _))
        · rfl
      have hsmall : F₀ ≤ B₁ := by
        refine
          (le_of_eq ?_).trans
            (cgl_weighted_error_energy (M := ⌈X⌉₊) χ t hu hR
              (mul_nonneg hL.le (smooth_height_nonneg hC hD)) hwindow hsep W hW)
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hi : 32 ≤ |d i j|
        · simp only [W, hi, ite_true, mul_zero]
        · dsimp only [F, W, K₁]
          rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, ← mul_div_assoc, mul_pow, div_pow,
            Real.sq_sqrt (zero_le_one.trans (le_max_left _ _))]
      refine le_trans (le_of_eq ?_) (add_le_add hsmall hlarge)
      dsimp only [F₀]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hi : 32 ≤ |d i j|
      · dsimp only [F, F₁]
        rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi, zero_add]
        rw [mul_div_assoc]
      · rw [ite_eq_right hi]
        dsimp only [F₁]
        rw [ite_eq_right hi, add_zero]

/-- Control the exact nonzero Poisson residual by stationary Dirichlet polynomial energy,
finite Fourier approximation error, and residue-wise truncation tails. Height separation
bounds both the direct Fourier error at small heights and the approximation error at large heights.
The stationary term uses primitive-character polynomials on coprime frequency supports.
The three contributions add at the level of square roots of the squared energy. -/
theorem cgl_poisson_dirichlet_residual {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (hq : Squarefree q) (χ : ι → DirichletCharacter ℂ q) (t : ι → ℝ) {u R : ℝ} (hu : 0 < u)
    (hR : 0 ≤ R) (hwindow : ∀ i j, |t j - t i| ≤ R)
    (hsep : ∀ i j, χ i = χ j → i ≠ j → u ≤ |t i - t j|) (w : ℝ → ℝ)
    (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) (hc : Continuous w) (h₁ : w 1 = 0) (h₂ : w 2 = 0)
    {L C D : ℝ} (hL : 0 < L) (f : ι → ι → SchwartzMap ℝ ℂ)
    (hf :
      ∀ i j x,
        f i j x = (w (x / L) ^ 2 : ℝ) * Complex.exp ((-((t i - t j) * Real.log x) : ℝ) * Complex.I))
    (w' : ℝ → ℂ) (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt (fun y ↦ Complex.ofReal (w y ^ 2)) (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc 1 2)) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖Complex.ofReal (w x ^ 2)‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) {X T : ℝ} (hX : 0 < X) (hT : 0 ≤ T) {m : ℕ}
    (hm : ⌈X⌉₊ ≤ 2 ^ m) (U : Finset ℕ)
    (hiU : ∀ n : ℤ, (∀ m ∈ U, (m : ℤ) ≠ n) → w ((n : ℝ) / L) = 0) :
    let d (i j : ι) := t i - t j
    let ξ (k : ℤ) := (k : ℝ) / q
    let weight (i j : ι) :=
      if 32 ≤ |d i j| then
        (L * (Real.sqrt (2 * Real.pi / |d i j|) * ((3 * C + 2 * D) * 2))) ^ 2 * (m + 1 : ℝ)
      else 0
    let block (l b : ℕ) (i j : ι) (g : ℕ) :=
      let r := q / g
      let ψ := (χ i * (χ j)⁻¹)⁻¹
      let ψ₀ := ψ.primitiveCharacter
      let U :=
        Finset.Ico ⌈((max 1 (2 ^ l * b) : ℕ) : ℝ) / g⌉₊
          ⌈((min ⌈X⌉₊ (2 ^ l * b + 2 ^ l) : ℕ) : ℝ) / g⌉₊
      ‖∑ n ∈ U.filter (fun n ↦ r.Coprime n),
              ψ₀ (n : ZMod ψ.conductor) * Complex.exp ((d i j * Real.log n : ℝ) * Complex.I)‖ ^
          2 /
        (r : ℝ)
    let mainEnergy :=
      ∑ l ∈ Finset.range (m + 1),
        ∑ b ∈ Finset.range (2 ^ (m - l)),
          ∑ g ∈ q.divisors,
            ∑ i,
              ∑ j,
                if (χ i * (χ j)⁻¹).conductor ∣ q / g then
                  weight i j * ((q.divisors.card : ℝ) * block l b i j g)
                else 0
    let K₀ := L * (32 * C + 20 * D)
    let H₀ := (1 + u⁻¹) * (3 + 2 * Real.log (R / u + 2))
    let B₀ := (Fintype.card ι : ℝ) * H₀ * (K₀ * (2 * (⌈X⌉₊ * q.divisors.card) : ℕ)) ^ 2
    let K₁ := L * (12 * C + D)
    let B₁ := (Fintype.card ι : ℝ) * H₀ * (K₁ * (2 * (⌈X⌉₊ * q.divisors.card) : ℕ)) ^ 2
    let g (i j : ι) (r : ZMod q) (k : ℤ) :=
      ((q : ℝ)⁻¹ : ℝ) •
        ((FourierTransform.fourier (f i j) : ℝ → ℂ) (ξ k) *
          AddCircle.fourier k (((r.val : ℝ) / q : ℝ) : UnitAddCircle))
    let K (i j : ι) := ∑ r : ZMod q, (χ i r * star (χ j r)) * g i j r 0
    let J (i j : ι) :=
      dirichletCorrelation U (fun n ↦ (w (n / L) : ℂ)) (χ i, t i) (χ j, t j) - K i j
    (∀ i j r, ‖∑' k, if k ∈ intFrequencyBlock X then 0 else g i j r k‖ ≤ T) →
      (∑ i, ∑ j, ‖J i j‖ ^ 2) ≤
        (Real.sqrt mainEnergy + Real.sqrt (B₁ + B₀) + (Fintype.card ι : ℝ) * ((q : ℝ) * T)) ^
          2 := by
  exact
    cgl_poisson_residual_clipped hq χ t hu hR hwindow hsep w hz hc h₁ h₂ hL f hf w' hw hw' hC hD
      hamp hder hX hT hm (fun _ _ ↦ X) (fun _ _ ↦ le_rfl) (fun _ _ ↦ Or.inl rfl) U hiU

/-- The energy of the exact nonzero-frequency residual is bounded by the
finite-block energy with an additive error in its square root. -/
theorem scaled_poisson_residual_energy {q : ℕ} [NeZero q] (hq : Squarefree q) {ι : Type*}
    [Fintype ι] (χ : ι → DirichletCharacter ℂ q) (t : ι → ℝ) {u R : ℝ} (hu : 0 < u) (hR : 0 ≤ R)
    (hwindow : ∀ i j, |t j - t i| ≤ R) (hsep : ∀ i j, χ i = χ j → i ≠ j → u ≤ |t i - t j|)
    (w : ℝ → ℝ) (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) {L C D X E : ℝ} (hL : 0 < L) (hX : 0 < X)
    (hE : 0 ≤ E) (S : Finset ℕ) (hi : ∀ n : ℤ, (∀ m ∈ S, (m : ℤ) ≠ n) → w ((n : ℝ) / L) = 0)
    (f : ι → ι → SchwartzMap ℝ ℂ)
    (hf :
      ∀ i j x,
        f i j x = (w (x / L) ^ 2 : ℝ) * Complex.exp ((-((t i - t j) * Real.log x) : ℝ) * Complex.I))
    (w' : ℝ → ℂ) (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt (fun y ↦ Complex.ofReal (w y ^ 2)) (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc 1 2)) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖Complex.ofReal (w x ^ 2)‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    let g (i j : ι) (a : ZMod q) (k : ℤ) :=
      ((q : ℝ)⁻¹ : ℝ) •
        ((FourierTransform.fourier (f i j) : ℝ → ℂ) ((k : ℝ) / q) *
          AddCircle.fourier k (((a.val : ℝ) / q : ℝ) : UnitAddCircle))
    let K (i j : ι) := ∑ a : ZMod q, (χ i a * star (χ j a)) * g i j a 0
    let J (i j : ι) :=
      dirichletCorrelation S (fun n ↦ (w (n / L) : ℂ)) (χ i, t i) (χ j, t j) - K i j
    let H := (1 + u⁻¹) * (3 + 2 * Real.log (R / u + 2))
    let F := (Fintype.card ι : ℝ) * H * (L * (12 * C + D) * (2 * (⌈X⌉₊ * q.divisors.card) : ℕ)) ^ 2
    (∀ i j a, ‖∑' k, if k ∈ intFrequencyBlock X then 0 else g i j a k‖ ≤ E) →
      (∑ i, ∑ j, ‖J i j‖ ^ 2) ≤ (Real.sqrt F + (Fintype.card ι : ℝ) * ((q : ℝ) * E)) ^ 2 := by
  intro g K J H F ht
  refine cgl_poisson_residual_energy χ t w hX hE S hi f hf ?_ ht
  obtain ⟨_, hrange⟩ := intFrequencyBlock_nonzero_bounds hX
  refine
    (scaled_poisson_separated_energy hq χ t hu hwindow hsep w hz hL f hf w' hw hw' hC hD hamp hder _
          hrange).trans
      ?_
  exact
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (separated_height_factor_le_log hu hR) (Nat.cast_nonneg _))
      (sq_nonneg _)

/-- A positive physical length gives a nonnegative frequency scale.
This allows the Poisson tail comparisons to use any natural power of the scale. -/
private theorem smooth_frequency_nonneg (q : ℕ) {L : ℝ} (hL : 0 < L) :
    0 ≤ (q : ℝ) / (2 * Real.pi * L) := by
  exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hL.le)

/-- Choose one cutoff seminorm for all sample pairs with height difference at most R.
It controls the omitted Poisson terms uniformly in the residue and in the truncation radius. -/
theorem exists_uniform_scaled_poisson_tail {ι : Type*} {q : ℕ} [NeZero q] (w : ℝ → ℝ)
    (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w) (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) (t : ι → ℝ) {R L : ℝ}
    (hR : 0 ≤ R) (hwindow : ∀ i j, |t j - t i| ≤ R) (hL : 0 < L) (m : ℕ) :
    ∃ (f : ι → ι → SchwartzMap ℝ ℂ) (C : ℝ),
      0 ≤ C ∧
        (∀ i j x,
          f i j x =
            (w (x / L) ^ 2 : ℝ) * Complex.exp ((-((t i - t j) * Real.log x) : ℝ) * Complex.I)) ∧
        ∀ {X : ℝ},
          0 < X →
            ∀ i j (a : ZMod q),
              ‖∑' k : ℤ,
                    if k ∈ intFrequencyBlock X then 0
                    else
                      ((q : ℝ)⁻¹ : ℝ) •
                        ((FourierTransform.fourier (f i j) : ℝ → ℂ) ((k : ℝ) / q) *
                          AddCircle.fourier k (((a.val : ℝ) / q : ℝ) : UnitAddCircle))‖ ≤
                ((q : ℝ)⁻¹ * (L * C) * ((q : ℝ) / (2 * Real.pi * L)) ^ (m + 2) * (X ^ m)⁻¹) *
                  ∑' k : ℤ, (|(k : ℝ)| ^ 2)⁻¹ := by
  classical
  obtain ⟨A, hA, hphase⟩ := exists_scaled_log_phase_tail w hw hz
  let f (i j : ι) := (hphase hL (t i - t j)).choose
  let C :=
    ∑ b ∈ Finset.range (m + 3), ((m + 2).choose b : ℝ) * A b * (R + (m + 2 - b : ℕ)) ^ (m + 2 - b)
  refine ⟨f, C, ?_, fun i j ↦ (hphase hL (t i - t j)).choose_spec.1, ?_⟩
  · exact
      Finset.sum_nonneg fun b _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA b))
          (pow_nonneg (add_nonneg hR (Nat.cast_nonneg _)) _)
  · intro X hX i j a
    have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    have ht :=
      (hphase hL (t i - t j)).choose_spec.2 m hq hX
        (fun k ↦ AddCircle.fourier k (((a.val : ℝ) / q : ℝ) : UnitAddCircle))
        (fun k ↦ by rw [AddCircle.fourier_apply, Circle.norm_coe])
    simp only [mem_intFrequencyBlock, ← not_le, ite_not]
    refine ht.trans ?_
    refine
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hL.le) (inv_nonneg.mpr hq.le))
            (pow_nonneg (smooth_frequency_nonneg q hL) _))
          (inv_nonneg.mpr (pow_nonneg hX.le _)))
        (tsum_nonneg fun _ ↦ inv_nonneg.mpr (sq_nonneg _))
    have hh : |t i - t j| ≤ R := (abs_sub_comm _ _).trans_le (hwindow i j)
    exact
      Finset.sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) (add_le_add_left hh _)
            _)
          (mul_nonneg (Nat.cast_nonneg _) (hA b))

/-- For scaled smooth cutoffs the nonzero-frequency energy bound has an explicit
inverse-power tail. The choice of the cutoff family works for every truncation radius. -/
theorem exists_scaled_poisson_residual_bound {q : ℕ} [NeZero q] (hq : Squarefree q) {ι : Type*}
    [Fintype ι] (χ : ι → DirichletCharacter ℂ q) (t : ι → ℝ) {u R : ℝ} (hu : 0 < u) (hR : 0 ≤ R)
    (hwindow : ∀ i j, |t j - t i| ≤ R) (hsep : ∀ i j, χ i = χ j → i ≠ j → u ≤ |t i - t j|)
    (w : ℝ → ℝ) (hws : ContDiff ℝ (↑(⊤ : ℕ∞)) w) (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) {L C D : ℝ}
    (hL : 0 < L) (S : Finset ℕ) (m : ℕ) (hi : ∀ n : ℤ, (∀ j ∈ S, (j : ℤ) ≠ n) → w ((n : ℝ) / L) = 0)
    (w' : ℝ → ℂ) (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt (fun y ↦ Complex.ofReal (w y ^ 2)) (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc 1 2)) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖Complex.ofReal (w x ^ 2)‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    ∃ (f : ι → ι → SchwartzMap ℝ ℂ) (P : ℝ),
      0 ≤ P ∧
        (∀ i j x,
            f i j x =
              (w (x / L) ^ 2 : ℝ) * Complex.exp ((-((t i - t j) * Real.log x) : ℝ) * Complex.I)) ∧
          ∀ {X : ℝ},
            0 < X →
              let K (i j : ι) :=
                ∑ a : ZMod q,
                  (χ i a * star (χ j a)) *
                    ((q : ℝ)⁻¹ : ℝ) •
                      ((FourierTransform.fourier (f i j) : ℝ → ℂ) ((0 : ℤ) / (q : ℝ)) *
                        AddCircle.fourier 0 (((a.val : ℝ) / q : ℝ) : UnitAddCircle))
              let J (i j : ι) :=
                dirichletCorrelation S (fun n ↦ (w (n / L) : ℂ)) (χ i, t i) (χ j, t j) - K i j
              let H := (1 + u⁻¹) * (3 + 2 * Real.log (R / u + 2))
              let F :=
                (Fintype.card ι : ℝ) * H *
                  (L * (12 * C + D) * (2 * (⌈X⌉₊ * q.divisors.card) : ℕ)) ^ 2
              let T :=
                ((L * P) * ((q : ℝ) / (2 * Real.pi * L)) ^ (m + 2) * (X ^ m)⁻¹) *
                  ∑' k : ℤ, (|(k : ℝ)| ^ 2)⁻¹
              (∑ i, ∑ j, ‖J i j‖ ^ 2) ≤ (Real.sqrt F + (Fintype.card ι : ℝ) * T) ^ 2 := by
  obtain ⟨f, P, hP, hf, ht⟩ :=
    exists_uniform_scaled_poisson_tail (q := q) w hws hz t hR hwindow hL m
  refine ⟨f, P, hP, hf, ?_⟩
  intro X hX K J H F T
  let E :=
    ((q : ℝ)⁻¹ * (L * P) * ((q : ℝ) / (2 * Real.pi * L)) ^ (m + 2) * (X ^ m)⁻¹) *
      ∑' k : ℤ, (|(k : ℝ)| ^ 2)⁻¹
  have he : 0 ≤ E := by
    dsimp only [E]
    exact
      mul_nonneg
        (mul_nonneg
          (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg q)) (mul_nonneg hL.le hP))
            (pow_nonneg (smooth_frequency_nonneg q hL) _))
          (inv_nonneg.mpr (pow_nonneg hX.le _)))
        (tsum_nonneg fun _ ↦ inv_nonneg.mpr (sq_nonneg _))
  have h :=
    scaled_poisson_residual_energy hq χ t hu hR hwindow hsep w hz hL hX he S hi f hf w' hw hw' hC hD
      hamp hder (ht hX)
  have hq₀ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have heq : (q : ℝ) * E = T := by
    calc
      _ = ((q : ℝ) * (q : ℝ)⁻¹) * T := by
        dsimp only [E, T]; ring
      _ = _ := by rw [mul_inv_cancel₀ hq₀, one_mul]
  rwa [heq] at h

/-- At the cutoff max(1,AQ), rounding costs at most a factor of two, and
the m-th inverse power of the cutoff cancels m powers of the scale ratio Q. -/
theorem poisson_cutoff_scaling {A Q : ℝ} (hA : 0 < A) (hQ : 0 ≤ Q) (m : ℕ) :
    let X := max 1 (A * Q)
    0 < X ∧ (⌈X⌉₊ : ℝ) ≤ 2 * X ∧ Q ^ (m + 2) * (X ^ m)⁻¹ ≤ Q ^ 2 / A ^ m := by
  intro X
  have hX₁ : 1 ≤ X := le_max_left _ _
  have hX : 0 < X := zero_lt_one.trans_le hX₁
  refine ⟨hX, ?_, ?_⟩
  · have hc := Nat.ceil_lt_add_one hX.le
    linarith only [hc, hX₁]
  · have hq : Q / X ≤ 1 / A := by
      apply (div_le_div_iff₀ hX hA).mpr
      rw [one_mul, mul_comm Q A]
      exact le_max_right _ _
    have hp := pow_le_pow_left₀ (div_nonneg hQ hX.le) hq m
    rw [div_pow, div_pow, one_pow] at hp
    calc
      _ = Q ^ 2 * (Q ^ m / X ^ m) := by
        rw [pow_add, div_eq_mul_inv]; ring
      _ ≤ Q ^ 2 * (1 / A ^ m) := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      _ = _ := by rw [mul_one_div]

/-- At the scaled cutoff the finite-block factor grows linearly in the
radius while the tail receives inverse powers of the amplification A. -/
theorem poisson_cutoff_energy_envelope {A Q B C N : ℝ} (hA : 0 < A) (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hN : 0 ≤ N) (m : ℕ) :
    let X := max 1 (A * Q)
    (B * (⌈X⌉₊ : ℝ) + N * (C * (Q ^ (m + 2) * (X ^ m)⁻¹))) ^ 2 ≤
      (2 * B * X + N * (C * (Q ^ 2 / A ^ m))) ^ 2 := by
  intro X
  obtain ⟨_, hc, ht⟩ := poisson_cutoff_scaling hA hQ m
  have hb := mul_le_mul_of_nonneg_left hc hB
  rw [← mul_assoc, mul_comm B 2] at hb
  exact
    pow_le_pow_left₀
      (add_nonneg (mul_nonneg hB (Nat.cast_nonneg _))
        (mul_nonneg hN
          (mul_nonneg hC
            (mul_nonneg (pow_nonneg hQ _)
              (inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _))))))
      (add_le_add hb (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hC) hN)) 2

/-- Apply the cutoff scaling to the form of the Poisson energy bound in
which the finite block is given as a squared norm bound. -/
theorem poisson_energy_choose_cutoff {A Q N H K C : ℝ} (hA : 0 < A) (hQ : 0 ≤ Q) (hN : 0 ≤ N)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hC : 0 ≤ C) (m : ℕ) :
    let X := max 1 (A * Q)
    (Real.sqrt (N * H * (K * (⌈X⌉₊ : ℝ)) ^ 2) + N * (C * (Q ^ (m + 2) * (X ^ m)⁻¹))) ^ 2 ≤
      (2 * (Real.sqrt (N * H) * K) * X + N * (C * (Q ^ 2 / A ^ m))) ^ 2 := by
  intro X
  rw [Real.sqrt_mul (mul_nonneg hN hH), Real.sqrt_sq (mul_nonneg hK (Nat.cast_nonneg _)), ←
    mul_assoc]
  exact poisson_cutoff_energy_envelope hA hQ (mul_nonneg (Real.sqrt_nonneg _) hK) hC hN m

/-- Bound the derivative polynomial by one power of the maximum slope scale.
The prefactor is independent of the height difference. -/
theorem cutoff_slope_polynomial_le (A : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j) (m : ℕ) {t R : ℝ} (ht : |t| ≤ R)
    (hm : 1 ≤ R + (m : ℝ)) :
    (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A j * (|t| + (m - j : ℕ)) ^ (m - j)) ≤
      (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A j) * (R + (m : ℝ)) ^ m := by
  rw [Finset.sum_mul]
  refine
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) (hA j))
  have hj : |t| + ((m - j : ℕ) : ℝ) ≤ R + (m : ℝ) :=
    add_le_add ht (Nat.cast_le.mpr (Nat.sub_le _ _))
  exact
    (pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) hj _).trans
      (pow_le_pow_right₀ hm (Nat.sub_le _ _))

/-- The scaled Poisson tail can be written using the single frequency scale
q(R+m+2)/(2πL), with a cutoff constant independent of the sample heights. -/
theorem exists_poisson_tail_at_scale (w : ℝ → ℝ) (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w)
    (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) (m : ℕ) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {q : ℕ} [NeZero q] {R L : ℝ},
          0 ≤ R →
            0 < L →
            ∀ {t : ℝ},
              |t| ≤ R →
                ∃ f : SchwartzMap ℝ ℂ,
                  (∀ x,
                      f x =
                        (w (x / L) ^ 2 : ℝ) * Complex.exp ((-(t * Real.log x) : ℝ) * Complex.I)) ∧
                    ∀ {X : ℝ},
                      0 < X →
                        ∀ a : ZMod q,
                          ‖∑' k : ℤ,
                                if k ∈ intFrequencyBlock X then 0
                                else
                                  ((q : ℝ)⁻¹ : ℝ) •
                                    ((FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / q) *
                                      AddCircle.fourier k
                                        (((a.val : ℝ) / q : ℝ) : UnitAddCircle))‖ ≤
                            ((q : ℝ)⁻¹ * (L * C)) *
                              ((((q : ℝ) / (2 * Real.pi * L)) * (R + ((m + 2 : ℕ) : ℝ))) ^ (m + 2) *
                                (X ^ m)⁻¹) := by
  obtain ⟨A, hA, hphase⟩ := exists_scaled_log_phase_tail w hw hz
  let B := ∑ j ∈ Finset.range (m + 3), ((m + 2).choose j : ℝ) * A j
  let Z := ∑' k : ℤ, (|(k : ℝ)| ^ 2)⁻¹
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hA j)
  have hZ : 0 ≤ Z := tsum_nonneg fun _ ↦ inv_nonneg.mpr (sq_nonneg _)
  refine ⟨B * Z, mul_nonneg hB hZ, ?_⟩
  intro q _ R L hR hL t ht
  obtain ⟨f, hf, htail⟩ := hphase hL t
  refine ⟨f, hf, ?_⟩
  intro X hX a
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hb : 1 ≤ R + ((m + 2 : ℕ) : ℝ) := by
    have hn : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_ofNat]
      linarith only [Nat.cast_nonneg (α := ℝ) m]
    linarith only [hR, hn]
  have hp := cutoff_slope_polynomial_le A hA (m + 2) ht hb
  have hh :=
    htail m hq hX (fun k ↦ AddCircle.fourier k (((a.val : ℝ) / q : ℝ) : UnitAddCircle))
      (fun k ↦ by rw [AddCircle.fourier_apply, Circle.norm_coe])
  simp only [mem_intFrequencyBlock, ← not_le, ite_not]
  refine hh.trans ?_
  refine
    (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hL.le)
                (inv_nonneg.mpr hq.le))
              (pow_nonneg (smooth_frequency_nonneg q hL) _))
            (inv_nonneg.mpr (pow_nonneg hX.le _)))
          hZ).trans_eq
      ?_
  dsimp only [Z]
  rw [mul_pow]
  ring

/-- At the scaled cutoff, bound the exact nonzero Poisson energy by the square
of a nonnegative radius. Combine the finite block and amplified tail once so
both the cubic Gram estimate and the Schur estimate can use the radius. -/
theorem exists_scaled_poisson_cutoff_bound {q : ℕ} [NeZero q] (hq : Squarefree q) {ι : Type*}
    [Fintype ι] (χ : ι → DirichletCharacter ℂ q) (t : ι → ℝ) {u R : ℝ} (hu : 0 < u) (hR : 0 ≤ R)
    (hwindow : ∀ i j, |t j - t i| ≤ R) (hsep : ∀ i j, χ i = χ j → i ≠ j → u ≤ |t i - t j|)
    (w : ℝ → ℝ) (hws : ContDiff ℝ (↑(⊤ : ℕ∞)) w) (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) {L C D : ℝ}
    (hL : 0 < L) (S : Finset ℕ) (m : ℕ) (hi : ∀ n : ℤ, (∀ j ∈ S, (j : ℤ) ≠ n) → w ((n : ℝ) / L) = 0)
    (w' : ℝ → ℂ) (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt (fun y ↦ Complex.ofReal (w y ^ 2)) (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc 1 2)) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖Complex.ofReal (w x ^ 2)‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    ∃ (f : ι → ι → SchwartzMap ℝ ℂ) (P : ℝ),
      0 ≤ P ∧
        (∀ i j x,
            f i j x =
              (w (x / L) ^ 2 : ℝ) * Complex.exp ((-((t i - t j) * Real.log x) : ℝ) * Complex.I)) ∧
          ∀ {A : ℝ},
            0 < A →
              let K (i j : ι) :=
                ∑ a : ZMod q,
                  (χ i a * star (χ j a)) *
                    ((q : ℝ)⁻¹ : ℝ) •
                      ((FourierTransform.fourier (f i j) : ℝ → ℂ) ((0 : ℤ) / (q : ℝ)) *
                        AddCircle.fourier 0 (((a.val : ℝ) / q : ℝ) : UnitAddCircle))
              let J (i j : ι) :=
                dirichletCorrelation S (fun n ↦ (w (n / L) : ℂ)) (χ i, t i) (χ j, t j) - K i j
              let N : ℝ := Fintype.card ι
              let H := (1 + u⁻¹) * (3 + 2 * Real.log (R / u + 2))
              let Q := ((q : ℝ) / (2 * Real.pi * L)) * (R + ((m + 2 : ℕ) : ℝ))
              let B := L * (12 * C + D) * (2 * (q.divisors.card : ℝ))
              let Z := 2 * (Real.sqrt (N * H) * B) * max 1 (A * Q) + N * ((L * P) * (Q ^ 2 / A ^ m))
              0 ≤ Z ∧ (∑ i, ∑ j, ‖J i j‖ ^ 2) ≤ Z ^ 2 := by
  classical
  obtain ⟨P, hP, ht⟩ := exists_poisson_tail_at_scale w hws hz m
  have hpair (i j : ι) : |t i - t j| ≤ R := (abs_sub_comm _ _).trans_le (hwindow i j)
  let data (i j : ι) := ht (q := q) hR hL (hpair i j)
  let f (i j : ι) := (data i j).choose
  have hf (i j : ι) := (data i j).choose_spec.1
  refine ⟨f, P, hP, hf, ?_⟩
  intro A hA K J N H Q B Z
  let X := max 1 (A * Q)
  have hQ : 0 ≤ Q :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_pos (mul_pos zero_lt_two Real.pi_pos) hL).le)
      (add_nonneg hR (Nat.cast_nonneg _))
  obtain ⟨hX, _, _⟩ := poisson_cutoff_scaling hA hQ m
  let E := ((q : ℝ)⁻¹ * (L * P)) * (Q ^ (m + 2) * (X ^ m)⁻¹)
  have hLP := mul_nonneg hL.le hP
  have hE : 0 ≤ E :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hLP)
      (mul_nonneg (pow_nonneg hQ _) (inv_nonneg.mpr (pow_nonneg hX.le _)))
  have h :=
    scaled_poisson_residual_energy hq χ t hu hR hwindow hsep w hz hL hX hE S hi f hf w' hw hw' hC hD
      hamp hder (fun i j a ↦ (data i j).choose_spec.2 hX a)
  have hq₀ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have he : (q : ℝ) * E = (L * P) * (Q ^ (m + 2) * (X ^ m)⁻¹) := by
    calc
      _ = ((q : ℝ) * (q : ℝ)⁻¹) * ((L * P) * (Q ^ (m + 2) * (X ^ m)⁻¹)) := by
        dsimp only [E]
        ring
      _ = _ := by rw [mul_inv_cancel₀ hq₀, one_mul]
  have hb : L * (12 * C + D) * (2 * (⌈X⌉₊ * q.divisors.card) : ℕ) = B * (⌈X⌉₊ : ℝ) := by
    dsimp only [B]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [he, hb] at h
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg hL.le (add_nonneg (mul_nonneg (by norm_num only) hC) hD))
      (mul_nonneg zero_le_two (Nat.cast_nonneg _))
  constructor
  · exact
      add_nonneg
        (mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg _) hB))
          (zero_le_one.trans (le_max_left _ _)))
        (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg hLP (div_nonneg (sq_nonneg _) (pow_nonneg hA.le _))))
  · have hl := Real.log_nonneg (show (1 : ℝ) ≤ R / u + 2 by linarith only [div_nonneg hR hu.le])
    have hH : 0 ≤ H :=
      mul_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr hu.le))
        (add_nonneg (by norm_num only) (mul_nonneg zero_le_two hl))
    exact h.trans (poisson_energy_choose_cutoff hA hQ (Nat.cast_nonneg _) hH hB hLP m)

/-- Supply the nonzero-kernel energy as the square of a norm bound. Its two
mixed cycle contributions then enter with powers two and three of that bound. -/
theorem dirichlet_eigenvalue_le_of_norm_bound {q : ℕ} (S : Finset ℕ)
    (W : Finset (DirichletCharacter ℂ q × ℝ)) [DecidableEq ↥W] (w : ℕ → ℂ) (K J : W → W → ℂ)
    (hs : ∀ i j, dirichletCorrelation S w i.val j.val = K i j + J i j) {B E₀ E₁ D Z : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hZ : 0 ≤ Z) (hrow : ∀ i, (∑ j, ‖K i j‖) ≤ D)
    (hcol : ∀ j, (∑ i, ‖K i j‖) ≤ D) (hE : (∑ i, ∑ j, ‖J i j‖ ^ 2) ≤ Z ^ 2)
    (hbudget : E₀ + 3 * E₁ + 3 * (D * Z ^ 2) + Z ^ 3 ≤ B ^ 3)
    (h₀ : (offDiagonalCycle K K K).re ≤ E₀) (h₁ : (offDiagonalCycle K K J).re ≤ E₁) (i : W) :
    (Matrix.isHermitian_mul_conjTranspose_self (dirichletSampleMatrix S W w)).eigenvalues i ≤
      (∑ n ∈ S, if n.Coprime q then ‖w n‖ ^ 2 else 0) + B := by
  refine dirichlet_eigenvalue_le_of_energy S W w K J hs hB hD hrow hcol hE ?_ h₀ h₁ i
  rw [Real.sqrt_sq hZ, ← pow_succ]
  exact hbudget

/-- Insert the explicit Poisson cutoff bound into the cubic Gram estimate.
The remaining inputs are the row and column bounds and the cycles with at most one nonzero edge. -/
theorem exists_scaled_gram_cutoff_bound {q : ℕ} [NeZero q] (hq : Squarefree q)
    (W : Finset (DirichletCharacter ℂ q × ℝ)) [DecidableEq ↥W] {u R : ℝ} (hu : 0 < u) (hR : 0 ≤ R)
    (hwindow : ∀ i j : W, |j.val.2 - i.val.2| ≤ R)
    (hsep : ∀ i j : W, i.val.1 = j.val.1 → i ≠ j → u ≤ |i.val.2 - j.val.2|) (w : ℝ → ℝ)
    (hws : ContDiff ℝ (↑(⊤ : ℕ∞)) w) (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) {L C D : ℝ}
    (hL : 0 < L) (S : Finset ℕ) (m : ℕ) (hi : ∀ n : ℤ, (∀ j ∈ S, (j : ℤ) ≠ n) → w ((n : ℝ) / L) = 0)
    (w' : ℝ → ℂ) (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt (fun y ↦ Complex.ofReal (w y ^ 2)) (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc 1 2)) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖Complex.ofReal (w x ^ 2)‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    ∃ (f : W → W → SchwartzMap ℝ ℂ) (P : ℝ),
      0 ≤ P ∧
        (∀ i j x,
            f i j x =
              (w (x / L) ^ 2 : ℝ) *
                Complex.exp ((-((i.val.2 - j.val.2) * Real.log x) : ℝ) * Complex.I)) ∧
          ∀ {A : ℝ},
            0 < A →
              let ws (n : ℕ) := (w (n / L) : ℂ)
              let K (i j : W) :=
                ∑ a : ZMod q,
                  (i.val.1 a * star (j.val.1 a)) *
                    ((q : ℝ)⁻¹ : ℝ) •
                      ((FourierTransform.fourier (f i j) : ℝ → ℂ) ((0 : ℤ) / (q : ℝ)) *
                        AddCircle.fourier 0 (((a.val : ℝ) / q : ℝ) : UnitAddCircle))
              let J (i j : W) := dirichletCorrelation S ws i.val j.val - K i j
              let N : ℝ := W.card
              let H := (1 + u⁻¹) * (3 + 2 * Real.log (R / u + 2))
              let Q := ((q : ℝ) / (2 * Real.pi * L)) * (R + ((m + 2 : ℕ) : ℝ))
              let B := L * (12 * C + D) * (2 * (q.divisors.card : ℝ))
              let Z := 2 * (Real.sqrt (N * H) * B) * max 1 (A * Q) + N * ((L * P) * (Q ^ 2 / A ^ m))
              ∀ {G E₀ E₁ F : ℝ},
                0 ≤ G →
                  0 ≤ F →
                  (∀ i, (∑ j, ‖K i j‖) ≤ F) →
                  (∀ j, (∑ i, ‖K i j‖) ≤ F) →
                  (offDiagonalCycle K K K).re ≤ E₀ →
                  (offDiagonalCycle K K J).re ≤ E₁ →
                  E₀ + 3 * E₁ + 3 * (F * Z ^ 2) + Z ^ 3 ≤ G ^ 3 →
                  ∀ i : W,
                    (Matrix.isHermitian_mul_conjTranspose_self
                            (dirichletSampleMatrix S W ws)).eigenvalues
                        i ≤
                      (∑ n ∈ S, if n.Coprime q then ‖ws n‖ ^ 2 else 0) + G := by
  obtain ⟨f, P, hP, hf, henergy⟩ :=
    exists_scaled_poisson_cutoff_bound hq (fun i : W ↦ i.val.1) (fun i ↦ i.val.2) hu hR hwindow hsep
      w hws hz hL S m hi w' hw hw' hC hD hamp hder
  refine ⟨f, P, hP, hf, ?_⟩
  intro A hA ws K J N H Q B Z G E₀ E₁ F hG hF hrow hcol h₀ h₁ hbudget i
  have hs (j k : W) : dirichletCorrelation S ws j.val k.val = K j k + J j k :=
    (add_sub_cancel _ _).symm
  obtain ⟨hZ, he⟩ := henergy hA
  rw [Fintype.card_coe] at hZ he
  exact dirichlet_eigenvalue_le_of_norm_bound S W ws K J hs hG hF hZ hrow hcol he hbudget h₀ h₁ i

/-- Bound a cycle with two copies of a row-controlled kernel by the entry
bound of its third kernel. The estimate applies with the diagonal triples removed. -/
theorem offDiagonalCycle_row_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (K J : ι → ι → ℂ)
    {F M : ℝ} (hF : 0 ≤ F) (hM : 0 ≤ M) (hrow : ∀ i, (∑ j, ‖K i j‖) ≤ F) (hJ : ∀ i j, ‖J i j‖ ≤ M) :
    ‖offDiagonalCycle K K J‖ ≤ (Fintype.card ι : ℝ) * (F ^ 2 * M) := by
  have hpoint (i j k : ι) :
    ‖if i ≠ j ∨ j ≠ k then K i j * (K j k * J k i) else 0‖ ≤ ‖K i j‖ * (‖K j k‖ * M) := by
    by_cases hs : i ≠ j ∨ j ≠ k
    · rw [ite_eq_left hs, norm_mul, norm_mul]
      exact
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hJ k i) (norm_nonneg _))
          (norm_nonneg _)
    · rw [ite_eq_right hs, norm_zero]
      exact mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hM)
  have hi (i j : ι) : (∑ k, ‖K i j‖ * (‖K j k‖ * M)) ≤ ‖K i j‖ * (F * M) := by
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hrow j) hM) (norm_nonneg _)
  unfold offDiagonalCycle
  calc
    _ ≤ ∑ i, ∑ j, ∑ k, ‖K i j‖ * (‖K j k‖ * M) :=
      (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ ↦
          (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ ↦
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hpoint i j k)))
    _ ≤ ∑ _ : ι, F ^ 2 * M :=
      Finset.sum_le_sum fun i _ ↦ by
        refine (Finset.sum_le_sum fun j _ ↦ hi i j).trans ?_
        rw [← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_right (hrow i) (mul_nonneg hF hM)).trans_eq (by ring)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

/-- Each entry of a finite kernel is at most the square root of its total
squared energy. This supplies an entry bound from the Poisson energy estimate. -/
theorem kernel_entry_le_of_energy {ι : Type*} [Fintype ι] (J : ι → ι → ℂ) {Z : ℝ} (hZ : 0 ≤ Z)
    (hE : (∑ i, ∑ j, ‖J i j‖ ^ 2) ≤ Z ^ 2) (i j : ι) : ‖J i j‖ ≤ Z := by
  have hi : (∑ b, ‖J i b‖ ^ 2) ≤ ∑ a, ∑ b, ‖J a b‖ ^ 2 :=
    Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg ‖J a b‖)
      (Finset.mem_univ i)
  have hj : ‖J i j‖ ^ 2 ≤ ∑ b, ‖J i b‖ ^ 2 :=
    Finset.single_le_sum (fun b _ ↦ sq_nonneg ‖J i b‖) (Finset.mem_univ j)
  by_contra! h
  exact (not_lt_of_ge (hj.trans (hi.trans hE))) (pow_lt_pow_left₀ h hZ (by decide))

/-- A kernel supported on equal-character pairs has row sums controlled
by the quadratic height-decay bound on each unit-separated character fiber. -/
theorem character_kernel_row_le {ι G : Type*} [Fintype ι] (χ : ι → G) (t : ι → ℝ) (K : ι → ι → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hsep : ∀ i j, χ i = χ j → i ≠ j → 1 ≤ |t i - t j|)
    (hz : ∀ i j, χ i ≠ χ j → K i j = 0) (hp : ∀ i j, ‖K i j‖ ≤ B * (1 + |t i - t j| ^ 2)⁻¹)
    (i : ι) : (∑ j, ‖K i j‖) ≤ B * ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹ := by
  classical
  let U := Finset.univ.filter (fun j ↦ χ i = χ j)
  rw [←
    Finset.sum_subset (Finset.subset_univ U)
      (fun j _ hj ↦
        (congrArg norm (hz i j (fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))).trans
          norm_zero)]
  refine (Finset.sum_le_sum fun j _ ↦ hp i j).trans ?_
  rw [← Finset.mul_sum]
  simp only [abs_sub_comm (t i)]
  exact
    mul_le_mul_of_nonneg_left
      (separated_quadratic_mass_le U t (t i)
        (fun j hj k hk ↦
          hsep j k ((Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hk).2)))
      hB

/-- For a smooth scaled cutoff and unit-separated heights within each character,
both zero-frequency kernel sums are bounded by the cutoff length times a common constant. -/
theorem exists_scaled_zero_kernel_sums {q : ℕ} [NeZero q] (w : ℝ → ℝ)
    (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w) (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) :
    ∃ D : ℝ,
      0 ≤ D ∧
        ∀ {ι : Type*} [Fintype ι] (χ : ι → DirichletCharacter ℂ q) (t : ι → ℝ)
          (_hsep : ∀ i j, χ i = χ j → i ≠ j → 1 ≤ |t i - t j|) {L : ℝ} (_hL : 0 < L)
          (f : ι → ι → SchwartzMap ℝ ℂ)
          (_hf :
            ∀ i j x,
              f i j x =
                (w (x / L) ^ 2 : ℝ) * Complex.exp ((-((t i - t j) * Real.log x) : ℝ) * Complex.I)),
          let K (i j : ι) :=
            ∑ a : ZMod q,
              (χ i a * star (χ j a)) *
                ((q : ℝ)⁻¹ : ℝ) •
                  ((FourierTransform.fourier (f i j) : ℝ → ℂ) ((0 : ℤ) / (q : ℝ)) *
                    AddCircle.fourier 0 (((a.val : ℝ) / q : ℝ) : UnitAddCircle))
          (∀ i, (∑ j, ‖K i j‖) ≤ L * D) ∧ (∀ j, (∑ i, ‖K i j‖) ≤ L * D) := by
  classical
  obtain ⟨B, hB, hd⟩ := exists_scaled_phase_zero_decay w hw hz
  let S := ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹
  refine ⟨B * S, mul_nonneg hB (tsum_nonneg separated_weight_nonneg), ?_⟩
  intro ι _ χ t hsep L hL f hf K
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hφ : (q.totient : ℝ) * (q : ℝ)⁻¹ ≤ 1 :=
    (mul_inv_le_iff₀ hq).mpr (by simpa only [one_mul] using Nat.cast_le.mpr (Nat.totient_le q))
  have hzero (i j : ι) (h : χ i ≠ χ j) : K i j = 0 := by
    dsimp only [K]
    rw [poisson_zero_correlation, ite_eq_right h]
  have hp (i j : ι) : ‖K i j‖ ≤ (L * B) * (1 + |t i - t j| ^ 2)⁻¹ := by
    by_cases h : χ i = χ j
    · dsimp only [K]
      rw [poisson_zero_correlation, ite_eq_left h, norm_mul, Complex.norm_natCast, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hq.le), ← mul_assoc]
      exact
        ((mul_le_mul_of_nonneg_right hφ (norm_nonneg _)).trans_eq (one_mul _)).trans
          ((hd hL (t i - t j) (f i j) (hf i j)).trans_eq (div_eq_mul_inv _ _))
    · rw [hzero i j h, norm_zero]
      exact mul_nonneg (mul_nonneg hL.le hB) (inv_nonneg.mpr (add_nonneg zero_le_one (sq_nonneg _)))
  rw [← mul_assoc]
  refine ⟨character_kernel_row_le χ t K (mul_nonneg hL.le hB) hsep hzero hp, ?_⟩
  refine
    character_kernel_row_le χ t (fun i j ↦ K j i) (mul_nonneg hL.le hB) hsep
      (fun i j h ↦ hzero j i (fun he ↦ h he.symm)) ?_
  intro i j
  rw [abs_sub_comm]
  exact hp j i

/-- The cubic estimate can use row and column sums of the zero-frequency
kernel and a squared-energy bound for the nonzero-frequency kernel alone. -/
theorem dirichlet_eigenvalue_le_of_kernel_sums {q : ℕ} (S : Finset ℕ)
    (W : Finset (DirichletCharacter ℂ q × ℝ)) [DecidableEq ↥W] (w : ℕ → ℂ) (K J : W → W → ℂ)
    (hs : ∀ i j, dirichletCorrelation S w i.val j.val = K i j + J i j) {G F Z : ℝ} (hG : 0 ≤ G)
    (hF : 0 ≤ F) (hZ : 0 ≤ Z) (hrow : ∀ i, (∑ j, ‖K i j‖) ≤ F) (hcol : ∀ j, (∑ i, ‖K i j‖) ≤ F)
    (he : (∑ i, ∑ j, ‖J i j‖ ^ 2) ≤ Z ^ 2)
    (hb :
      (Fintype.card ↥W : ℝ) * (F ^ 2 * F) + 3 * ((Fintype.card ↥W : ℝ) * (F ^ 2 * Z)) +
          3 * (F * Z ^ 2) +
          Z ^ 3 ≤
        G ^ 3)
    (i : W) :
    (Matrix.isHermitian_mul_conjTranspose_self (dirichletSampleMatrix S W w)).eigenvalues i ≤
      (∑ n ∈ S, if n.Coprime q then ‖w n‖ ^ 2 else 0) + G := by
  have hk (j k : W) : ‖K j k‖ ≤ F :=
    (Finset.single_le_sum (fun l _ ↦ norm_nonneg (K j l)) (Finset.mem_univ k)).trans (hrow j)
  exact
    dirichlet_eigenvalue_le_of_norm_bound S W w K J hs hG hF hZ hrow hcol he hb
      ((Complex.re_le_norm _).trans (offDiagonalCycle_row_bound K K hF hF hrow hk))
      ((Complex.re_le_norm _).trans
        (offDiagonalCycle_row_bound K J hF hZ hrow (kernel_entry_le_of_energy J hZ he)))
      i

/-- Schur's row and column bound controls a kernel quadratic form by F
times the squared vector norm. -/
theorem kernel_quadratic_schur_le {ι : Type*} [Fintype ι] (K : Matrix ι ι ℂ) (x : ι → ℂ) {F : ℝ}
    (hrow : ∀ i, (∑ j, ‖K i j‖) ≤ F) (hcol : ∀ j, (∑ i, ‖K i j‖) ≤ F) :
    ‖dotProduct (star x) (K.mulVec x)‖ ≤ F * ∑ i, ‖x i‖ ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hl : (∑ i, ∑ j, ‖K i j‖ * ‖x i‖ ^ 2) ≤ F * ∑ i, ‖x i‖ ^ 2 := by
    simp only [← Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
  have hr : (∑ i, ∑ j, ‖K i j‖ * ‖x j‖ ^ 2) ≤ F * ∑ j, ‖x j‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    simp only [← Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
  calc
    _ ≤ ∑ i, ∑ j, (‖K i j‖ * ‖x i‖ ^ 2 + ‖K i j‖ * ‖x j‖ ^ 2) / 2 := by
      refine
        (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
      rw [Pi.star_apply, norm_mul, norm_mul, norm_star, ← mul_add, mul_div_assoc, ← mul_left_comm]
      exact
        mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (‖x i‖ - ‖x j‖)]) (norm_nonneg _)
    _ ≤ _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      rw [← Finset.mul_sum]
      linarith only [hl, hr]

/-- Squared kernel energy bounds a quadratic form by a Frobenius norm
bound Z times the squared vector norm. -/
theorem kernel_quadratic_frobenius_le {ι : Type*} [Fintype ι] (J : Matrix ι ι ℂ) (x : ι → ℂ) {Z : ℝ}
    (hZ : 0 ≤ Z) (hE : (∑ i, ∑ j, ‖J i j‖ ^ 2) ≤ Z ^ 2) :
    ‖dotProduct (star x) (J.mulVec x)‖ ≤ Z * ∑ i, ‖x i‖ ^ 2 := by
  have h :=
    Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (ι × ι)) (fun p ↦ ‖J p.1 p.2‖)
      (fun p ↦ ‖x p.1‖ * ‖x p.2‖)
  rw [← Finset.univ_product_univ] at h
  simp only [Finset.sum_product, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul] at h
  rw [← pow_two, Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h
  refine
    (le_trans ?_ h).trans
      (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hE).trans_eq (Real.sqrt_sq hZ))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine
    (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ le_of_eq ?_))
  simp only [Pi.star_apply, norm_mul, norm_star]
  ring

/-- If a Hermitian matrix is the sum of a kernel with row and column bound F
and one with Frobenius bound Z, its eigenvalues are at most F + Z. -/
theorem hermitian_eigenvalues_schur_le {ι : Type*} [Fintype ι] [DecidableEq ι] (K J : Matrix ι ι ℂ)
    (hG : (K + J).IsHermitian) {F Z : ℝ} (hZ : 0 ≤ Z) (hrow : ∀ i, (∑ j, ‖K i j‖) ≤ F)
    (hcol : ∀ j, (∑ i, ‖K i j‖) ≤ F) (hE : (∑ i, ∑ j, ‖J i j‖ ^ 2) ≤ Z ^ 2) (i : ι) :
    hG.eigenvalues i ≤ F + Z := by
  let x : ι → ℂ := ⇑(hG.eigenvectorBasis i)
  have hx : ∑ j, ‖x j‖ ^ 2 = 1 := by
    have h := hG.eigenvectorBasis.norm_eq_one i
    rw [EuclideanSpace.norm_eq] at h
    exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm.trans (by rw [h, one_pow])
  have hnorm : dotProduct (star x) x = 1 := by
    have he (z : ℂ) : star z * z = Complex.ofReal (‖z‖ ^ 2) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    simp only [dotProduct, Pi.star_apply, he, ← Complex.ofReal_sum, hx, Complex.ofReal_one]
  have h :=
    (norm_add_le (dotProduct (star x) (K.mulVec x)) (dotProduct (star x) (J.mulVec x))).trans
      (add_le_add (kernel_quadratic_schur_le K x hrow hcol)
        (kernel_quadratic_frobenius_le J x hZ hE))
  rw [hx, mul_one, mul_one, ← dotProduct_add, ← Matrix.add_mulVec] at h
  rw [hG.mulVec_eigenvectorBasis i, RCLike.real_smul_eq_coe_smul (K := ℂ), dotProduct_smul, hnorm,
    smul_eq_mul, mul_one] at h
  change ‖Complex.ofReal (hG.eigenvalues i)‖ ≤ F + Z at h
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

/-- Apply the Schur and Frobenius bounds directly to the Dirichlet sample Gram
matrix by identifying its entries with the sum of the two correlation kernels. -/
theorem dirichlet_eigenvalues_schur_le {q : ℕ} (S : Finset ℕ)
    (W : Finset (DirichletCharacter ℂ q × ℝ)) [DecidableEq ↥W] (w : ℕ → ℂ) (K J : Matrix W W ℂ)
    (hs : ∀ i j, dirichletCorrelation S w i.val j.val = K i j + J i j) {F Z : ℝ} (hZ : 0 ≤ Z)
    (hrow : ∀ i, (∑ j, ‖K i j‖) ≤ F) (hcol : ∀ j, (∑ i, ‖K i j‖) ≤ F)
    (hE : (∑ i, ∑ j, ‖J i j‖ ^ 2) ≤ Z ^ 2) (i : W) :
    (Matrix.isHermitian_mul_conjTranspose_self (dirichletSampleMatrix S W w)).eigenvalues i ≤
      F + Z := by
  have hbound (G : Matrix W W ℂ) (hG : G.IsHermitian) (he : G = K + J) :
    hG.eigenvalues i ≤ F + Z := by
    subst G
    exact hermitian_eigenvalues_schur_le K J hG hZ hrow hcol hE i
  refine hbound _ _ (Matrix.ext fun j k ↦ ?_)
  exact (dirichlet_gram_entry S W w j k).trans (hs j k)

/-- Bound the eigenvalues of the scaled Dirichlet sample matrix under unit
height separation. The zero-frequency norm is linear in L, and the nonzero
norm is bounded by the finite Poisson block and its tail. -/
theorem exists_scaled_gram_schur_bound {q : ℕ} [NeZero q] (hq : Squarefree q)
    (W : Finset (DirichletCharacter ℂ q × ℝ)) [DecidableEq ↥W] {R : ℝ} (hR : 0 ≤ R)
    (hwindow : ∀ i j : W, |j.val.2 - i.val.2| ≤ R)
    (hsep : ∀ i j : W, i.val.1 = j.val.1 → i ≠ j → 1 ≤ |i.val.2 - j.val.2|) (w : ℝ → ℝ)
    (hws : ContDiff ℝ (↑(⊤ : ℕ∞)) w) (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) {L C D : ℝ}
    (hL : 0 < L) (S : Finset ℕ) (m : ℕ) (hi : ∀ n : ℤ, (∀ j ∈ S, (j : ℤ) ≠ n) → w ((n : ℝ) / L) = 0)
    (w' : ℝ → ℂ) (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt (fun y ↦ Complex.ofReal (w y ^ 2)) (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc 1 2)) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖Complex.ofReal (w x ^ 2)‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    ∃ D₀ P : ℝ,
      0 ≤ D₀ ∧
        0 ≤ P ∧
          ∀ {A : ℝ},
            0 < A →
              let ws (n : ℕ) := (w (n / L) : ℂ)
              let N : ℝ := Fintype.card ↥W
              let H := (1 + (1 : ℝ)⁻¹) * (3 + 2 * Real.log (R / 1 + 2))
              let Q := ((q : ℝ) / (2 * Real.pi * L)) * (R + ((m + 2 : ℕ) : ℝ))
              let B := L * (12 * C + D) * (2 * (q.divisors.card : ℝ))
              let Z := 2 * (Real.sqrt (N * H) * B) * max 1 (A * Q) + N * ((L * P) * (Q ^ 2 / A ^ m))
              ∀ i : W,
                (Matrix.isHermitian_mul_conjTranspose_self
                        (dirichletSampleMatrix S W ws)).eigenvalues
                    i ≤
                  L * D₀ + Z := by
  let χ (i : W) := i.val.1
  let t (i : W) := i.val.2
  obtain ⟨f, P, hP, hf, henergy⟩ :=
    exists_scaled_poisson_cutoff_bound hq χ t zero_lt_one hR hwindow hsep w hws hz hL S m hi w' hw
      hw' hC hD hamp hder
  obtain ⟨D₀, hD₀, hsums⟩ := exists_scaled_zero_kernel_sums (q := q) w hws hz
  refine ⟨D₀, P, hD₀, hP, ?_⟩
  intro A hA ws N H Q B Z i
  let K : Matrix W W ℂ := fun j k ↦
    ∑ a : ZMod q,
      (χ j a * star (χ k a)) *
        ((q : ℝ)⁻¹ : ℝ) •
          ((FourierTransform.fourier (f j k) : ℝ → ℂ) ((0 : ℤ) / (q : ℝ)) *
            AddCircle.fourier 0 (((a.val : ℝ) / q : ℝ) : UnitAddCircle))
  let J : Matrix W W ℂ := fun j k ↦ dirichletCorrelation S ws j.val k.val - K j k
  have hs (j k : W) : dirichletCorrelation S ws j.val k.val = K j k + J j k :=
    (add_sub_cancel _ _).symm
  obtain ⟨hZ, he⟩ := henergy hA
  obtain ⟨hrow, hcol⟩ := hsums χ t hsep hL f hf
  exact dirichlet_eigenvalues_schur_le S W ws K J hs hZ hrow hcol he i

/-- The inner product of a finite complex vector with itself is its squared norm. -/
private theorem dot_star_self_eq_energy {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    dotProduct (star v) v = Complex.ofReal (∑ j, ‖v j‖ ^ 2) := by
  have hp (a : ℂ) : star a * a = Complex.ofReal (‖a‖ ^ 2) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [dotProduct, Pi.star_apply, hp, Complex.ofReal_sum]

/-- A row-Gram eigenvalue bound controls the squared norm of the rectangular
sample matrix on every coefficient vector by duality. -/
theorem mulVec_energy_le_row_spectrum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : Matrix ι κ ℂ) (x : κ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (he : ∀ i, (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues i ≤ B) :
    (∑ i, ‖M.mulVec x i‖ ^ 2) ≤ B * ∑ j, ‖x j‖ ^ 2 := by
  let y := M.mulVec x
  let z := (Matrix.conjTranspose M).mulVec y
  let X := ∑ j, ‖x j‖ ^ 2
  let Y := ∑ i, ‖y i‖ ^ 2
  let Z := ∑ j, ‖z j‖ ^ 2
  have hz : star z = Matrix.vecMul (star y) M := by
    dsimp only [z]
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  have hy : dotProduct (star z) x = Complex.ofReal Y := by
    rw [hz, ← Matrix.dotProduct_mulVec]
    exact dot_star_self_eq_energy y
  have hform :
    dotProduct (star z) z = dotProduct (star y) ((M * Matrix.conjTranspose M).mulVec y) := by
    rw [hz, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have hZ : Z ≤ B * Y := by
    have h := hermitian_quadratic_le (Matrix.isHermitian_mul_conjTranspose_self M) he y
    rw [← hform, dot_star_self_eq_energy z, dot_star_self_eq_energy y, Complex.ofReal_re,
      Complex.ofReal_re] at h
    exact h
  have hy₀ : 0 ≤ Y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hx₀ : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hz₀ : 0 ≤ Z := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc : Y ≤ Real.sqrt Z * Real.sqrt X := by
    have hn := norm_sum_le Finset.univ (fun j ↦ star (z j) * x j)
    simp only [norm_mul, norm_star] at hn
    change ‖dotProduct (star z) x‖ ≤ _ at hn
    rw [hy, Complex.norm_real, Real.norm_of_nonneg hy₀] at hn
    exact hn.trans (Real.sum_mul_le_sqrt_mul_sqrt _ (fun j ↦ ‖z j‖) (fun j ↦ ‖x j‖))
  have hsq := pow_le_pow_left₀ hy₀ hc 2
  rw [mul_pow, Real.sq_sqrt hz₀, Real.sq_sqrt hx₀] at hsq
  change Y ≤ B * X
  obtain hzero | hpos := hy₀.eq_or_lt
  · rw [← hzero]
    exact mul_nonneg hB hx₀
  · have h := hsq.trans (mul_le_mul_of_nonneg_right hZ hx₀)
    rw [pow_two, mul_right_comm] at h
    exact le_of_mul_le_mul_right h hpos

/-- A row-Gram eigenvalue bound controls the number of samples at which
the weighted Dirichlet polynomial exceeds the common threshold. -/
theorem dirichlet_count_of_row_spectrum {q : ℕ} (S : Finset ℕ)
    (W : Finset (DirichletCharacter ℂ q × ℝ)) [DecidableEq ↥W] (w a : ℕ → ℂ) {V B : ℝ} (hV : 0 ≤ V)
    (hB : 0 ≤ B)
    (he :
      ∀ i : W,
        (Matrix.isHermitian_mul_conjTranspose_self (dirichletSampleMatrix S W w)).eigenvalues i ≤ B)
    (hlarge : ∀ v ∈ W, V ≤ ‖hybridDirichletPoly S (fun n ↦ (w n * a n) * v.1 (n : ZMod q)) v.2‖) :
    (W.card : ℝ) * V ^ 2 ≤ B * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  have h := mulVec_energy_le_row_spectrum (dirichletSampleMatrix S W w) (fun n ↦ a n.val) hB he
  have ha : (∑ j : S, ‖a j.val‖ ^ 2) = ∑ n ∈ S, ‖a n‖ ^ 2 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach S (fun n ↦ ‖a n‖ ^ 2)]
  rw [ha] at h
  refine le_trans ?_ h
  rw [← Fintype.card_coe, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rw [dirichlet_sample_mulVec]
  exact pow_le_pow_left₀ hV (hlarge v.val v.property) 2

/-- Absorb the linear tail in a large-value inequality and eliminate the
square-root dependence on the sample count using a completed square. -/
theorem large_value_count_absorb_tail {N V E F α β : ℝ} (hN : 0 ≤ N) (hgap : 0 < V ^ 2 - β * E)
    (h : N * V ^ 2 ≤ (F + α * Real.sqrt N + β * N) * E) :
    N ≤ 2 * (F * E / (V ^ 2 - β * E)) + (α * E / (V ^ 2 - β * E)) ^ 2 := by
  let d := V ^ 2 - β * E
  have hlin : N * d ≤ F * E + (α * E) * Real.sqrt N := by
    dsimp only [d]
    linarith only [h]
  have hdiv := (le_div_iff₀ hgap).mpr hlin
  rw [add_div] at hdiv
  have he : α * E * Real.sqrt N / d = (α * E / d) * Real.sqrt N := by ring
  rw [he] at hdiv
  change N ≤ 2 * (F * E / d) + (α * E / d) ^ 2
  nlinarith only [hdiv, sq_nonneg (Real.sqrt N - α * E / d), Real.sq_sqrt hN]

/-- An eigenvalue estimate with constant, square-root, and linear terms in
the sample count gives an explicit Dirichlet large-value bound after tail absorption. -/
theorem dirichlet_count_absorb_tail {q : ℕ} (S : Finset ℕ) (W : Finset (DirichletCharacter ℂ q × ℝ))
    [DecidableEq ↥W] (w a : ℕ → ℂ) {V F α β : ℝ} (hV : 0 ≤ V) (hF : 0 ≤ F) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (he :
      ∀ i : W,
        (Matrix.isHermitian_mul_conjTranspose_self (dirichletSampleMatrix S W w)).eigenvalues i ≤
          F + α * Real.sqrt (W.card : ℝ) + β * (W.card : ℝ))
    (hlarge : ∀ v ∈ W, V ≤ ‖hybridDirichletPoly S (fun n ↦ (w n * a n) * v.1 (n : ZMod q)) v.2‖) :
    let E := ∑ n ∈ S, ‖a n‖ ^ 2
    let d := V ^ 2 - β * E
    0 < d → (W.card : ℝ) ≤ 2 * (F * E / d) + (α * E / d) ^ 2 := by
  intro E d hd
  exact
    large_value_count_absorb_tail (Nat.cast_nonneg _) hd
      (dirichlet_count_of_row_spectrum S W w a hV
        (add_nonneg (add_nonneg hF (mul_nonneg hα (Real.sqrt_nonneg _)))
          (mul_nonneg hβ (Nat.cast_nonneg _)))
        he hlarge)

/-- The linear coefficient in the Poisson count is nonnegative for positive
length and nonnegative amplitude and derivative bounds. The rounded cutoff
is at least one, and the remaining weight is a root times a divisor count. -/
private theorem smooth_count_coeff_nonneg (q : ℕ) (H X : ℝ) {L C D : ℝ} (hL : 0 < L) (hC : 0 ≤ C)
    (hD : 0 ≤ D) :
    0 ≤ 2 * Real.sqrt H * (L * (12 * C + D) * (2 * (q.divisors.card : ℝ))) * max 1 X := by
  exact
    mul_nonneg
      (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
        (mul_nonneg (mul_nonneg hL.le (smooth_height_nonneg hC hD))
          (mul_nonneg zero_le_two (Nat.cast_nonneg _))))
      (zero_le_one.trans (le_max_left _ _))

/-- The scale-dependent Poisson bounds give an explicit large-value count
once the amplified tail is smaller than the squared threshold per unit energy. -/
theorem exists_scaled_poisson_count_bound {q : ℕ} [NeZero q] (hq : Squarefree q)
    (W : Finset (DirichletCharacter ℂ q × ℝ)) {R : ℝ} (hR : 0 ≤ R)
    (hwindow : ∀ i j : W, |j.val.2 - i.val.2| ≤ R)
    (hsep : ∀ i j : W, i.val.1 = j.val.1 → i ≠ j → 1 ≤ |i.val.2 - j.val.2|) (w : ℝ → ℝ)
    (hws : ContDiff ℝ (↑(⊤ : ℕ∞)) w) (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) {L C D : ℝ}
    (hL : 0 < L) (S : Finset ℕ) (m : ℕ) (hi : ∀ n : ℤ, (∀ j ∈ S, (j : ℤ) ≠ n) → w ((n : ℝ) / L) = 0)
    (w' : ℝ → ℂ) (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt (fun y ↦ Complex.ofReal (w y ^ 2)) (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc 1 2)) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖Complex.ofReal (w x ^ 2)‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    ∃ D₀ P : ℝ,
      0 ≤ D₀ ∧
        0 ≤ P ∧
          ∀ {A V : ℝ},
            0 < A →
              0 ≤ V →
                ∀ a : ℕ → ℂ,
                  let ws (n : ℕ) := (w (n / L) : ℂ)
                  let H := 2 * (3 + 2 * Real.log (R + 2))
                  let Q := ((q : ℝ) / (2 * Real.pi * L)) * (R + ((m + 2 : ℕ) : ℝ))
                  let B := L * (12 * C + D) * (2 * (q.divisors.card : ℝ))
                  let α := 2 * Real.sqrt H * B * max 1 (A * Q)
                  let β := (L * P) * (Q ^ 2 / A ^ m)
                  let E := ∑ n ∈ S, ‖a n‖ ^ 2
                  let d := V ^ 2 - β * E
                  (∀ v ∈ W,
                      V ≤ ‖hybridDirichletPoly S (fun n ↦ (ws n * a n) * v.1 (n : ZMod q)) v.2‖) →
                    0 < d → (W.card : ℝ) ≤ 2 * ((L * D₀) * E / d) + (α * E / d) ^ 2 := by
  classical
  obtain ⟨D₀, P, hD₀, hP, he⟩ :=
    exists_scaled_gram_schur_bound hq W hR hwindow hsep w hws hz hL S m hi w' hw hw' hC hD hamp hder
  refine ⟨D₀, P, hD₀, hP, ?_⟩
  intro A V hA hV a ws H Q B α β E d hlarge hd
  refine dirichlet_count_absorb_tail S W ws a hV (mul_nonneg hL.le hD₀) ?_ ?_ ?_ hlarge hd
  · dsimp only [α, B]
    exact smooth_count_coeff_nonneg q _ _ hL hC hD
  · dsimp only [β]
    exact mul_nonneg (mul_nonneg hL.le hP) (div_nonneg (sq_nonneg _) (pow_nonneg hA.le _))
  · intro i
    have hi := he hA i
    simp only [inv_one, div_one, show (1 : ℝ) + 1 = 2 by ring, Fintype.card_coe] at hi
    change
      _ ≤ L * D₀ + (2 * (Real.sqrt ((W.card : ℝ) * H) * B) * max 1 (A * Q) + (W.card : ℝ) * β) at hi
    rw [Real.sqrt_mul (Nat.cast_nonneg W.card)] at hi
    refine hi.trans_eq ?_
    dsimp only [α]
    ring

/-- The positive m-th root of the required tail ratio gives an amplification
at least one that absorbs the tail into half the squared large-value threshold. -/
theorem poisson_tail_amplification {T E V : ℝ} (hV : 0 < V) {m : ℕ} (hm : 0 < m) :
    let A := (max 1 (2 * T * E / V ^ 2)) ^ (1 / (m : ℝ))
    1 ≤ A ∧ (T / A ^ m) * E ≤ V ^ 2 / 2 := by
  intro A
  let R := max 1 (2 * T * E / V ^ 2)
  have hR : 1 ≤ R := le_max_left _ _
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hA : 1 ≤ A := Real.one_le_rpow hR (div_nonneg zero_le_one hm'.le)
  have he : A ^ m = R := by
    change (R ^ (1 / (m : ℝ))) ^ m = R
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hR), div_mul_cancel₀ 1 hm'.ne',
      Real.rpow_one]
  refine ⟨hA, ?_⟩
  rw [he, div_mul_eq_mul_div]
  have hr := (div_le_iff₀ (pow_pos hV 2)).mp (le_max_right (1 : ℝ) (2 * T * E / V ^ 2))
  apply (div_le_iff₀ (zero_lt_one.trans_le hR)).mpr
  linarith only [hr]

/-- Once the tail uses at most half the threshold, replace the remaining
denominator by half the squared threshold in the explicit count bound. -/
theorem large_value_count_half_tail {N V E F α β : ℝ} (hV : 0 < V) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hα : 0 ≤ α) (ht : β * E ≤ V ^ 2 / 2)
    (hc :
      let d := V ^ 2 - β * E
      0 < d → N ≤ 2 * (F * E / d) + (α * E / d) ^ 2) :
    N ≤ 4 * (F * E / V ^ 2) + (2 * α * E / V ^ 2) ^ 2 := by
  have hp : 0 < V ^ 2 / 2 := div_pos (pow_pos hV _) zero_lt_two
  have hg : V ^ 2 / 2 ≤ V ^ 2 - β * E := by linarith only [ht]
  have hf := div_le_div_of_nonneg_left (mul_nonneg hF hE) hp hg
  have ha := div_le_div_of_nonneg_left (mul_nonneg hα hE) hp hg
  refine
    (hc (hp.trans_le hg)).trans
      ((add_le_add (mul_le_mul_of_nonneg_left hf zero_le_two)
            (pow_le_pow_left₀ (div_nonneg (mul_nonneg hα hE) (hp.trans_le hg).le) ha 2)).trans_eq
        ?_)
  ring

/-- Choose the amplification from the coefficient energy and threshold.
The resulting Poisson large-value estimate has no separate tail hypothesis. -/
theorem exists_scaled_poisson_count_explicit {q : ℕ} [NeZero q] (hq : Squarefree q)
    (W : Finset (DirichletCharacter ℂ q × ℝ)) {R : ℝ} (hR : 0 ≤ R)
    (hwindow : ∀ i j : W, |j.val.2 - i.val.2| ≤ R)
    (hsep : ∀ i j : W, i.val.1 = j.val.1 → i ≠ j → 1 ≤ |i.val.2 - j.val.2|) (w : ℝ → ℝ)
    (hws : ContDiff ℝ (↑(⊤ : ℕ∞)) w) (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, w x = 0) {L C D : ℝ}
    (hL : 0 < L) (S : Finset ℕ) {m : ℕ} (hm : 0 < m)
    (hi : ∀ n : ℤ, (∀ j ∈ S, (j : ℤ) ≠ n) → w ((n : ℝ) / L) = 0) (w' : ℝ → ℂ)
    (hw : ∀ x ∈ Set.Icc 1 2, HasDerivAt (fun y ↦ Complex.ofReal (w y ^ 2)) (w' x) x)
    (hw' : ContinuousOn w' (Set.Icc 1 2)) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hamp : ∀ x ∈ Set.Icc 1 2, ‖Complex.ofReal (w x ^ 2)‖ ≤ C)
    (hder : ∀ x ∈ Set.Icc 1 2, ‖w' x‖ ≤ D) :
    ∃ D₀ P : ℝ,
      0 ≤ D₀ ∧
        0 ≤ P ∧
          ∀ {V : ℝ},
            0 < V →
              ∀ a : ℕ → ℂ,
                let ws (n : ℕ) := (w (n / L) : ℂ)
                let H := 2 * (3 + 2 * Real.log (R + 2))
                let Q := ((q : ℝ) / (2 * Real.pi * L)) * (R + ((m + 2 : ℕ) : ℝ))
                let B := L * (12 * C + D) * (2 * (q.divisors.card : ℝ))
                let E := ∑ n ∈ S, ‖a n‖ ^ 2
                let A := (max 1 (2 * ((L * P) * Q ^ 2) * E / V ^ 2)) ^ (1 / (m : ℝ))
                let α := 2 * Real.sqrt H * B * max 1 (A * Q)
                (∀ v ∈ W,
                    V ≤ ‖hybridDirichletPoly S (fun n ↦ (ws n * a n) * v.1 (n : ZMod q)) v.2‖) →
                  (W.card : ℝ) ≤ 4 * ((L * D₀) * E / V ^ 2) + (2 * α * E / V ^ 2) ^ 2 := by
  obtain ⟨D₀, P, hD₀, hP, hc⟩ :=
    exists_scaled_poisson_count_bound hq W hR hwindow hsep w hws hz hL S m hi w' hw hw' hC hD hamp
      hder
  refine ⟨D₀, P, hD₀, hP, ?_⟩
  intro V hV a ws H Q B E A α hlarge
  obtain ⟨hA, ht⟩ := poisson_tail_amplification (T := (L * P) * Q ^ 2) (E := E) hV hm
  have ht' : ((L * P) * (Q ^ 2 / A ^ m)) * E ≤ V ^ 2 / 2 := by
    rw [← mul_div_assoc]
    exact ht
  refine
    large_value_count_half_tail hV (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg hL.le hD₀)
      ?_ ht' (hc (zero_lt_one.trans_le hA) hV.le a hlarge)
  dsimp only [α, B]
  exact smooth_count_coeff_nonneg q _ _ hL hC hD

/-- With coefficient energy at most L and threshold at least L^σ, the
explicit two-term count separates into powers L^(2−2σ) and L^(2−4σ). -/
theorem poisson_count_at_power_threshold {N L σ V E D α : ℝ} (hL : 0 < L) (hD : 0 ≤ D) (hα : 0 ≤ α)
    (hE : 0 ≤ E) (hEL : E ≤ L) (hV : L ^ σ ≤ V)
    (hc : N ≤ 4 * ((L * D) * E / V ^ 2) + (2 * α * E / V ^ 2) ^ 2) :
    N ≤ 4 * D * L ^ (2 - 2 * σ) + (2 * α) ^ 2 * L ^ (2 - 4 * σ) := by
  have hp : 0 < L ^ σ := Real.rpow_pos_of_pos hL _
  have hv : L ^ (2 * σ) ≤ V ^ 2 := by
    rw [mul_comm (2 : ℝ), Real.rpow_mul hL.le, Real.rpow_two]
    exact pow_le_pow_left₀ hp.le hV 2
  have hr : E / V ^ 2 ≤ L ^ (1 - 2 * σ) := by
    rw [Real.rpow_sub hL, Real.rpow_one]
    exact
      (div_le_div_of_nonneg_right hEL (sq_nonneg V)).trans
        (div_le_div_of_nonneg_left hL.le (Real.rpow_pos_of_pos hL _) hv)
  have h₁ := mul_le_mul_of_nonneg_left hr (mul_nonneg hL.le hD)
  have h₂ := mul_le_mul_of_nonneg_left hr (mul_nonneg zero_le_two hα)
  simp only [← mul_div_assoc] at h₁ h₂
  refine
    hc.trans
      ((add_le_add (mul_le_mul_of_nonneg_left h₁ (zero_le_four))
            (pow_le_pow_left₀ (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hα) hE) (sq_nonneg V))
              h₂ 2)).trans_eq
        ?_)
  have ha : L * L ^ (1 - 2 * σ) = L ^ (2 - 2 * σ) := by
    calc
      _ = L ^ (1 : ℝ) * L ^ (1 - 2 * σ) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add hL]; congr 1; ring
  have hb : (L ^ (1 - 2 * σ)) ^ 2 = L ^ (2 - 4 * σ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, Nat.cast_ofNat]
    congr 1
    ring
  rw [mul_pow, hb]
  calc
    _ = 4 * D * (L * L ^ (1 - 2 * σ)) + (2 * α) ^ 2 * L ^ (2 - 4 * σ) := by ring
    _ = _ := by rw [ha]

/-- The square-modulus term is absorbed by the length term exactly when
the modulus-height parameter is at most the power threshold. -/
theorem poisson_square_term_le_iff {P L σ : ℝ} (hP : 0 ≤ P) (hL : 0 < L) :
    P ^ 2 * L ^ (2 - 4 * σ) ≤ L ^ (2 - 2 * σ) ↔ P ≤ L ^ σ := by
  have hp : 0 < L ^ (2 - 4 * σ) := Real.rpow_pos_of_pos hL _
  have he : L ^ (2 - 2 * σ) = (L ^ σ) ^ 2 * L ^ (2 - 4 * σ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, ← Real.rpow_add hL, Nat.cast_ofNat]
    congr 1
    ring
  rw [he]
  constructor
  · intro h
    have hh := le_of_mul_le_mul_right h hp
    exact
      le_of_not_gt fun hn ↦
        (not_lt_of_ge hh) (pow_lt_pow_left₀ hn (Real.rpow_nonneg hL.le _) (by decide))
  · intro h
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hP h 2) hp.le

/-- At fixed length and threshold exponent, the square-modulus term exceeds
the four-thirds-power term by precisely a factor P^(2/3). -/
theorem poisson_square_term_factor {P L σ : ℝ} (hP : 0 < P) :
    P ^ 2 * L ^ (2 - 4 * σ) = P ^ (2 / 3 : ℝ) * (P ^ (4 / 3 : ℝ) * L ^ (2 - 4 * σ)) := by
  rw [← mul_assoc, ← Real.rpow_add hP]
  rw [show (2 / 3 : ℝ) + 4 / 3 = 2 by ring, Real.rpow_two]

/-- The gcd weight of an integer modulo q is the totient-weighted sum
of the zero-congruence indicators at divisors of q. -/
theorem gcd_weight_eq_congruence_sum {q : ℕ} [NeZero q] (k : ℤ) :
    Int.gcd (q : ℤ) k = ∑ d ∈ q.divisors, if (k : ZMod d) = 0 then d.totient else 0 := by
  classical
  let g := Int.gcd (q : ℤ) k
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hgq : g ∣ q := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _)
  have hg : g ≠ 0 := (Nat.pos_of_dvd_of_pos hgq hq).ne'
  have hfilter : q.divisors.filter (fun d ↦ (k : ZMod d) = 0) = g.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact
      ⟨fun h ↦
        ⟨Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd (Int.natCast_dvd_natCast.mpr h.1.1) h.2), hg⟩,
        fun h ↦
        ⟨⟨h.1.trans hgq, hq.ne'⟩, (Int.natCast_dvd_natCast.mpr h.1).trans (Int.gcd_dvd_right _ _)⟩⟩
  rw [← Finset.sum_filter, hfilter, Nat.sum_totient]

/-- Expand a finite gcd-twisted affine sum into sums restricted by congruences.
This preserves the summand before the affine averages are squared. -/
theorem gcd_twisted_affine_sum_eq {ι : Type*} {q : ℕ} [NeZero q] (U : Finset ι) (a b : ℤ)
    (m₁ m₂ m₃ : ι → ℤ) (F : ι → ℝ) :
    (∑ i ∈ U, (Int.gcd (q : ℤ) (a * m₁ i + b * m₂ i + m₃ i) : ℝ) * F i) =
      ∑ d ∈ q.divisors,
        (d.totient : ℝ) *
          ∑ i ∈ U.filter (fun i ↦ ((a * m₁ i + b * m₂ i + m₃ i : ℤ) : ZMod d) = 0), F i := by
  let k (i : ι) := a * m₁ i + b * m₂ i + m₃ i
  simp only [gcd_weight_eq_congruence_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : (k i : ZMod d) = 0
  · simp only [k, ite_eq_left h]
  · simp only [k, ite_eq_right h, zero_mul]

/-- A bounded sequence of nonnegative second moments satisfying a uniform
square-root recurrence is bounded by twice the constant term plus the
square of the coefficient of the recursive term. -/
theorem affine_moment_recurrence_le (J : ℕ → ℝ) {A B : ℝ} (hJ : ∀ n, 0 ≤ J n)
    (hbounded : BddAbove (Set.range J)) (hB : 0 ≤ B)
    (hrec : ∀ n, J n ≤ A + B * Real.sqrt (J (n + 1))) : ∀ n, J n ≤ 2 * A + B ^ 2 := by
  let S := sSup (Set.range J)
  have hle (n : ℕ) : J n ≤ S := le_csSup hbounded (Set.mem_range_self n)
  have hS : 0 ≤ S := (hJ 0).trans (hle 0)
  have hf : S ≤ A + B * Real.sqrt S := by
    apply csSup_le (Set.range_nonempty J)
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact
      (hrec n).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hle (n + 1))) hB) A)
  have hb : S ≤ 2 * A + B ^ 2 := by
    nlinarith only [hf, Real.sq_sqrt hS, sq_nonneg (Real.sqrt S - B)]
  exact fun n ↦ (hle n).trans hb

/-- In the affine-moment recurrence, a common loss K contributes one power
to the mass-squared term and two powers to the squared-mass term. -/
theorem affine_moment_bound_of_iteration (J : ℕ → ℝ) {K A B : ℝ} (hJ : ∀ n, 0 ≤ J n)
    (hbounded : BddAbove (Set.range J)) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hrec : ∀ n, J n ≤ K * (A + Real.sqrt B * Real.sqrt (J (n + 1)))) :
    ∀ n, J n ≤ 2 * (K * A) + K ^ 2 * B := by
  have hr (n : ℕ) : J n ≤ K * A + (K * Real.sqrt B) * Real.sqrt (J (n + 1)) := by
    rw [mul_assoc, ← mul_add]
    exact hrec n
  intro n
  have h := affine_moment_recurrence_le J hJ hbounded (mul_nonneg hK (Real.sqrt_nonneg B)) hr n
  rwa [mul_pow, Real.sq_sqrt hB] at h

/-- A finite affine sum over a frequency block. The index of the block also
records the residue b selecting the function and entering the gcd weight. -/
noncomputable def affineGcdSum {ι : Type*} (q : ℕ) (U : Finset ι) (b m₁ m₂ m₃ : ι → ℤ)
    (f : ℤ → ℝ → ℝ) (a : ℤ) (x : ℝ) : ℝ :=
  ∑ i ∈ U,
    (Int.gcd (q : ℤ) (a * m₁ i + b i * m₂ i + m₃ i) : ℝ) *
      f (b i) (((m₁ i : ℝ) * x + (m₃ i : ℝ)) / (m₂ i : ℝ))

/-- The second moment of an affine gcd sum integrates its square and sums
over the outer residues. The frequency and residue blocks are finite. -/
noncomputable def affineGcdMoment {ι : Type*} (q : ℕ) (U : Finset ι) (b m₁ m₂ m₃ : ι → ℤ)
    (V : Finset ℤ) (f : ℤ → ℝ → ℝ) : ℝ :=
  ∑ a ∈ V, ∫ x : ℝ, affineGcdSum q U b m₁ m₂ m₃ f a x ^ 2

/-- A uniform amplitude bound and a common support interval give a crude
second-moment bound, uniformly over the function family used in smoothing. -/
theorem affineGcdMoment_le_of_support {ι : Type*} {q : ℕ} [NeZero q] (U : Finset ι)
    (b m₁ m₂ m₃ : ι → ℤ) (V : Finset ℤ) (f : ℤ → ℝ → ℝ) {B l r : ℝ} (hlr : l ≤ r)
    (hf : ∀ a x, ‖f a x‖ ≤ B)
    (hs : ∀ a ∈ V, ∀ x ∉ Set.Icc l r, affineGcdSum q U b m₁ m₂ m₃ f a x = 0) :
    affineGcdMoment q U b m₁ m₂ m₃ V f ≤
      (V.card : ℝ) * (((U.card : ℝ) * ((q : ℝ) * B)) ^ 2 * (r - l)) := by
  let C := (U.card : ℝ) * ((q : ℝ) * B)
  have hb (a : ℤ) (x : ℝ) : ‖affineGcdSum q U b m₁ m₂ m₃ f a x‖ ≤ C := by
    unfold affineGcdSum
    refine (norm_sum_le _ _).trans ?_
    dsimp only [C]
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hd : Int.gcd (q : ℤ) (a * m₁ i + b i * m₂ i + m₃ i) ∣ q :=
      Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _)
    have hq := Nat.pos_of_ne_zero (NeZero.ne q)
    rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact
      mul_le_mul (Nat.cast_le.mpr (Nat.le_of_dvd hq hd)) (hf _ _) (norm_nonneg _)
        (Nat.cast_nonneg _)
  have hi (a : ℤ) (ha : a ∈ V) :
    (∫ x : ℝ, affineGcdSum q U b m₁ m₂ m₃ f a x ^ 2) ≤ C ^ 2 * (r - l) := by
    rw [←
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc l r)
        (fun x hx ↦ by
          rw [hs a ha x hx]; exact zero_pow (by decide)),
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlr]
    have h :=
      intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := r) (C := C ^ 2) (f :=
        fun x ↦ affineGcdSum q U b m₁ m₂ m₃ f a x ^ 2)
        (fun x _ ↦ by
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb a x) 2)
    rw [abs_of_nonneg (sub_nonneg.mpr hlr)] at h
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using h)
  unfold affineGcdMoment
  exact (Finset.sum_le_sum hi).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])

/-- For a sequence of affine function families with common support and
amplitude bounds, close the second-moment recurrence without a separate
boundedness hypothesis on the sequence of moments. -/
theorem affineGcdMoment_le_of_iteration {ι : Type*} {q : ℕ} [NeZero q] (U : Finset ι)
    (b m₁ m₂ m₃ : ι → ℤ) (V : Finset ℤ) (f : ℕ → ℤ → ℝ → ℝ) {C l r K A B : ℝ} (hlr : l ≤ r)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hf : ∀ n a x, ‖f n a x‖ ≤ C)
    (hs : ∀ n a, a ∈ V → ∀ x ∉ Set.Icc l r, affineGcdSum q U b m₁ m₂ m₃ (f n) a x = 0) :
    let J (n : ℕ) := affineGcdMoment q U b m₁ m₂ m₃ V (f n)
    (∀ n, J n ≤ K * (A + Real.sqrt B * Real.sqrt (J (n + 1)))) →
      ∀ n, J n ≤ 2 * (K * A) + K ^ 2 * B := by
  intro J hrec
  have hJ (n : ℕ) : 0 ≤ J n :=
    Finset.sum_nonneg fun _ _ ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hb : BddAbove (Set.range J) := by
    refine ⟨(V.card : ℝ) * (((U.card : ℝ) * ((q : ℝ) * C)) ^ 2 * (r - l)), ?_⟩
    rintro _ ⟨n, rfl⟩
    exact affineGcdMoment_le_of_support U b m₁ m₂ m₃ V (f n) hlr (hf n) (hs n)
  exact affine_moment_bound_of_iteration J hJ hb hK hB hrec

/-- A nondegenerate affine change of variable preserves integrability and
scales the integral by the reciprocal absolute value of the slope. -/
theorem affine_integral_change (f : ℝ → ℝ) (hf : MeasureTheory.Integrable f) {a b : ℝ}
    (ha : a ≠ 0) :
    MeasureTheory.Integrable (fun x ↦ f (a * x + b)) ∧
      (∫ x : ℝ, f (a * x + b)) = |a|⁻¹ * ∫ x : ℝ, f x := by
  have h :=
    MeasureTheory.MeasurePreserving.integrable_comp_of_integrable
      (MeasureTheory.measurePreserving_add_right MeasureTheory.volume b) hf
  refine ⟨h.comp_mul_left' ha, ?_⟩
  rw [MeasureTheory.Measure.integral_comp_mul_left (fun x ↦ f (x + b)), abs_inv, smul_eq_mul,
    MeasureTheory.integral_add_right_eq_self]

/-- An affine second moment is bounded by the product of a uniform amplitude
bound and the weighted L¹ integral of the input functions. No common support is needed. -/
theorem affineGcdMoment_le_of_mass {ι : Type*} {q : ℕ} [NeZero q] (U : Finset ι)
    (b m₁ m₂ m₃ : ι → ℤ) (V : Finset ℤ) (f : ℤ → ℝ → ℝ) {B M : ℝ} (hB : 0 ≤ B)
    (hf : ∀ a, MeasureTheory.Integrable (f a)) (hn : ∀ a x, 0 ≤ f a x) (hamp : ∀ a x, f a x ≤ B)
    (hmass : ∀ a, (∫ x, f a x) ≤ M) (h₁ : ∀ i ∈ U, m₁ i ≠ 0) (h₂ : ∀ i ∈ U, m₂ i ≠ 0) :
    affineGcdMoment q U b m₁ m₂ m₃ V f ≤
      (V.card : ℝ) *
        (((U.card : ℝ) * ((q : ℝ) * B)) *
          ∑ i ∈ U, (q : ℝ) * (|((m₁ i : ℝ) / (m₂ i : ℝ))|⁻¹ * M)) := by
  let C := (U.card : ℝ) * ((q : ℝ) * B)
  let g (a : ℤ) := affineGcdSum q U b m₁ m₂ m₃ f a
  let k (a : ℤ) (i : ι) : ℝ := Int.gcd (q : ℤ) (a * m₁ i + b i * m₂ i + m₃ i)
  let s (i : ι) := (m₁ i : ℝ) / (m₂ i : ℝ)
  let v (i : ι) := (m₃ i : ℝ) / (m₂ i : ℝ)
  have hg (a : ℤ) (x : ℝ) : g a x = ∑ i ∈ U, k a i * f (b i) (s i * x + v i) := by
    dsimp only [g, affineGcdSum, k, s, v]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun y ↦ k a i * f (b i) y) ?_
    ring
  have hk (a : ℤ) (i : ι) : 0 ≤ k a i ∧ k a i ≤ (q : ℝ) := by
    refine ⟨Nat.cast_nonneg _, Nat.cast_le.mpr ?_⟩
    exact
      Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q))
        (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _))
  have ha (i : ι) (hi : i ∈ U) :=
    affine_integral_change (f (b i)) (hf _) (b := v i)
      (div_ne_zero (Int.cast_ne_zero.mpr (h₁ i hi)) (Int.cast_ne_zero.mpr (h₂ i hi)))
  have hterm (a : ℤ) (i : ι) (hi : i ∈ U) :
    MeasureTheory.Integrable (fun x ↦ k a i * f (b i) (s i * x + v i)) := (ha i hi).1.const_mul _
  have hgi (a : ℤ) : MeasureTheory.Integrable (g a) := by
    simp only [show g a = _ from funext (hg a)]
    exact MeasureTheory.integrable_finsetSum U (hterm a)
  have hpoint (a : ℤ) (x : ℝ) : 0 ≤ g a x ∧ g a x ≤ C := by
    rw [hg]
    refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (hk a i).1 (hn _ _), ?_⟩
    dsimp only [C]
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul (hk a i).2 (hamp _ _) (hn _ _) (Nat.cast_nonneg _)
  have hi (a : ℤ) : (∫ x, g a x ^ 2) ≤ C * ∑ i ∈ U, (q : ℝ) * (|s i|⁻¹ * M) := by
    have hp (x : ℝ) : g a x ^ 2 ≤ C * g a x := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hpoint a x).2 (hpoint a x).1
    have hc := (hgi a).const_mul C
    have hs : MeasureTheory.Integrable (fun x ↦ g a x ^ 2) :=
      hc.mono' ((hgi a).aestronglyMeasurable.pow 2)
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hp x)
    refine (MeasureTheory.integral_mono hs hc hp).trans ?_
    rw [MeasureTheory.integral_const_mul]
    apply
      mul_le_mul_of_nonneg_left _
        (by
          dsimp only [C]; exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hB))
    simp_rw [hg]
    rw [MeasureTheory.integral_finsetSum U (hterm a)]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [MeasureTheory.integral_const_mul, (ha i hi).2]
    apply
      mul_le_mul (hk a i).2 (mul_le_mul_of_nonneg_left (hmass _) (inv_nonneg.mpr (abs_nonneg _)))
        (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (MeasureTheory.integral_nonneg (hn _)))
        (Nat.cast_nonneg _)
  unfold affineGcdMoment
  exact (Finset.sum_le_sum fun a _ ↦ hi a).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])

/-- Close the affine-moment iteration under uniform mass and amplitude bounds,
even when the supports of the successive smoothed functions grow. -/
theorem affineGcdMoment_iterate_of_mass {ι : Type*} {q : ℕ} [NeZero q] (U : Finset ι)
    (b m₁ m₂ m₃ : ι → ℤ) (V : Finset ℤ) (f : ℕ → ℤ → ℝ → ℝ) {C M K A B : ℝ} (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hf : ∀ n a, MeasureTheory.Integrable (f n a))
    (hn : ∀ n a x, 0 ≤ f n a x) (hamp : ∀ n a x, f n a x ≤ C) (hmass : ∀ n a, (∫ x, f n a x) ≤ M)
    (h₁ : ∀ i ∈ U, m₁ i ≠ 0) (h₂ : ∀ i ∈ U, m₂ i ≠ 0) :
    let J (n : ℕ) := affineGcdMoment q U b m₁ m₂ m₃ V (f n)
    (∀ n, J n ≤ K * (A + Real.sqrt B * Real.sqrt (J (n + 1)))) →
      ∀ n, J n ≤ 2 * (K * A) + K ^ 2 * B := by
  intro J hrec
  have hJ (n : ℕ) : 0 ≤ J n :=
    Finset.sum_nonneg fun _ _ ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hb : BddAbove (Set.range J) := by
    refine
      ⟨(V.card : ℝ) *
          (((U.card : ℝ) * ((q : ℝ) * C)) * ∑ i ∈ U, (q : ℝ) * (|((m₁ i : ℝ) / (m₂ i : ℝ))|⁻¹ * M)),
        ?_⟩
    rintro _ ⟨n, rfl⟩
    exact affineGcdMoment_le_of_mass U b m₁ m₂ m₃ V (f n) hC (hf n) (hn n) (hamp n) (hmass n) h₁ h₂
  exact affine_moment_bound_of_iteration J hJ hb hK hB hrec

/-- Smooth a real function by convolution with a real kernel against Lebesgue measure. -/
noncomputable def affineSmooth (ψ f : ℝ → ℝ) : ℝ → ℝ :=
  MeasureTheory.convolution ψ f (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume

/-- Convolution by a nonnegative probability kernel preserves the integral,
integrability, and the interval of pointwise values from zero to B. -/
theorem affineSmooth_preserves_mass (ψ f : ℝ → ℝ) {B : ℝ} (hψ : MeasureTheory.Integrable ψ)
    (hψ₀ : ∀ x, 0 ≤ ψ x) (hψ₁ : (∫ x, ψ x) = 1) (hf : MeasureTheory.Integrable f)
    (hf₀ : ∀ x, 0 ≤ f x) (hB : 0 ≤ B) (hfB : ∀ x, f x ≤ B) :
    MeasureTheory.Integrable (affineSmooth ψ f) ∧
      (∫ x, affineSmooth ψ f x) = (∫ x, f x) ∧
      ∀ x, 0 ≤ affineSmooth ψ f x ∧ affineSmooth ψ f x ≤ B := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  refine ⟨hψ.integrable_convolution L hf, ?_, ?_⟩
  · unfold affineSmooth
    rw [MeasureTheory.integral_convolution _ hψ hf, hψ₁, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul, one_mul]
  · intro x
    have hconst : MeasureTheory.ConvolutionExistsAt ψ (fun _ ↦ B) x L MeasureTheory.volume := by
      change MeasureTheory.Integrable (fun y ↦ L (ψ y) B)
      simpa only [L, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hψ.mul_const B
    have hle := MeasureTheory.convolution_mono_right_of_nonneg hconst hψ₀ hfB (fun _ ↦ hB)
    have h₀ : 0 ≤ affineSmooth ψ f x := by
      unfold affineSmooth
      rw [MeasureTheory.convolution_def]
      exact MeasureTheory.integral_nonneg fun y ↦ mul_nonneg (hψ₀ y) (hf₀ _)
    refine ⟨h₀, hle.trans_eq ?_⟩
    rw [MeasureTheory.convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, MeasureTheory.integral_mul_const, hψ₁,
      one_mul]

/-- Apply the affine moment iteration to successive convolutions with one
nonnegative probability kernel, using only the initial mass and amplitude bounds. -/
theorem affineGcdMoment_iterate_smooth {ι : Type*} {q : ℕ} [NeZero q] (U : Finset ι)
    (b m₁ m₂ m₃ : ι → ℤ) (V : Finset ℤ) (f : ℤ → ℝ → ℝ) (ψ : ℝ → ℝ)
    (hψ : MeasureTheory.Integrable ψ) (hψ₀ : ∀ x, 0 ≤ ψ x) (hψ₁ : (∫ x, ψ x) = 1) {C M K A B : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hB : 0 ≤ B) (hf : ∀ a, MeasureTheory.Integrable (f a))
    (hn : ∀ a x, 0 ≤ f a x) (hamp : ∀ a x, f a x ≤ C) (hmass : ∀ a, (∫ x, f a x) ≤ M)
    (h₁ : ∀ i ∈ U, m₁ i ≠ 0) (h₂ : ∀ i ∈ U, m₂ i ≠ 0) :
    let g (n : ℕ) (a : ℤ) := (affineSmooth ψ)^[n] (f a)
    let J (n : ℕ) := affineGcdMoment q U b m₁ m₂ m₃ V (g n)
    (∀ n, J n ≤ K * (A + Real.sqrt B * Real.sqrt (J (n + 1)))) →
      ∀ n, J n ≤ 2 * (K * A) + K ^ 2 * B := by
  intro g J hrec
  have hg (n : ℕ) (a : ℤ) :
    MeasureTheory.Integrable (g n a) ∧ (∫ x, g n a x) ≤ M ∧ ∀ x, 0 ≤ g n a x ∧ g n a x ≤ C := by
    induction n with
    | zero => exact ⟨hf a, hmass a, fun x ↦ ⟨hn a x, hamp a x⟩⟩
    | succ n
      ih =>
      obtain ⟨hi, he, hs⟩ :=
        affineSmooth_preserves_mass ψ (g n a) hψ hψ₀ hψ₁ ih.1 (fun x ↦ (ih.2.2 x).1) hC
          (fun x ↦ (ih.2.2 x).2)
      dsimp only [g] at *
      rw [Function.iterate_succ_apply']
      exact ⟨hi, he.le.trans ih.2.1, hs⟩
  exact
    affineGcdMoment_iterate_of_mass U b m₁ m₂ m₃ V g hC hK hB (fun n a ↦ (hg n a).1)
      (fun n a x ↦ ((hg n a).2.2 x).1) (fun n a x ↦ ((hg n a).2.2 x).2) (fun n a ↦ (hg n a).2.1) h₁
      h₂ hrec

/-- Smoothing by a nonnegative probability kernel contracts the squared
integral of a bounded integrable function. Pointwise this is the variance inequality. -/
theorem affineSmooth_sq_integral_le (ψ f : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hψ : MeasureTheory.Integrable ψ) (hψ₀ : ∀ x, 0 ≤ ψ x) (hψ₁ : (∫ x, ψ x) = 1)
    (hf : MeasureTheory.Integrable f) (hfC : ∀ x, ‖f x‖ ≤ C) :
    (∫ x, affineSmooth ψ f x ^ 2) ≤ ∫ x, f x ^ 2 := by
  let g (x : ℝ) := f x ^ 2
  have hg : MeasureTheory.Integrable g := by
    refine
      (hf.norm.const_mul C).mono' (hf.aestronglyMeasurable.pow 2)
        (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [norm_pow, pow_two]
    exact mul_le_mul_of_nonneg_right (hfC x) (norm_nonneg _)
  have hk {s : ℝ → ℝ} {D : ℝ} (hs : MeasureTheory.Integrable s) (hD : 0 ≤ D) (h : ∀ x, ‖s x‖ ≤ D)
    (x : ℝ) : MeasureTheory.Integrable (fun y ↦ ψ y * s (x - y)) := by
    refine
      (hψ.mul_const D).mono' (hψ.aestronglyMeasurable.mul (hs.comp_sub_left x).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hψ₀ y)]
    exact mul_le_mul_of_nonneg_left (h _) (hψ₀ y)
  have hpt (x : ℝ) : affineSmooth ψ f x ^ 2 ≤ affineSmooth ψ g x := by
    let a := affineSmooth ψ f x
    have h1 := hk hf hC hfC x
    have h2 :=
      hk hg (sq_nonneg C)
        (fun y ↦ by
          rw [show g y = f y ^ 2 from rfl, norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hfC y) 2)
        x
    have hv : 0 ≤ ∫ y, ψ y * (f (x - y) - a) ^ 2 :=
      MeasureTheory.integral_nonneg fun y ↦ mul_nonneg (hψ₀ y) (sq_nonneg _)
    have he (y : ℝ) :
      ψ y * (f (x - y) - a) ^ 2 = ψ y * g (x - y) - (2 * a) * (ψ y * f (x - y)) + a ^ 2 * ψ y := by
      dsimp only [g]
      ring
    simp only [he] at hv
    have hsub : MeasureTheory.Integrable (fun y ↦ ψ y * g (x - y) - (2 * a) * (ψ y * f (x - y))) :=
      h2.sub (h1.const_mul _)
    rw [MeasureTheory.integral_add hsub (hψ.const_mul _),
      MeasureTheory.integral_sub h2 (h1.const_mul _), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, hψ₁, mul_one] at hv
    change 0 ≤ affineSmooth ψ g x - 2 * a * a + a ^ 2 at hv
    change a ^ 2 ≤ _
    nlinarith only [hv]
  have hi : MeasureTheory.Integrable (affineSmooth ψ g) :=
    hψ.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg
  have hf' : MeasureTheory.Integrable (affineSmooth ψ f) :=
    hψ.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf
  have hs : MeasureTheory.Integrable (fun x ↦ affineSmooth ψ f x ^ 2) :=
    hi.mono' (hf'.aestronglyMeasurable.pow 2)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt x)
  refine (MeasureTheory.integral_mono hs hi hpt).trans_eq ?_
  unfold affineSmooth
  rw [MeasureTheory.integral_convolution _ hψ hg, hψ₁, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
    one_mul]

/-- Every iterate of probability smoothing retains the initial squared
integral as an upper bound, as required when applying the moment recurrence. -/
theorem affineSmooth_iterate_sq_le (ψ f : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hψ : MeasureTheory.Integrable ψ) (hψ₀ : ∀ x, 0 ≤ ψ x) (hψ₁ : (∫ x, ψ x) = 1)
    (hf : MeasureTheory.Integrable f) (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) (n : ℕ) :
    let g := (affineSmooth ψ)^[n] f
    MeasureTheory.Integrable g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ C) ∧ (∫ x, g x ^ 2) ≤ ∫ x, f x ^ 2 := by
  induction n with
  | zero => exact ⟨hf, fun x ↦ ⟨hf₀ x, hfC x⟩, le_rfl⟩
  | succ n ih =>
    let g := (affineSmooth ψ)^[n] f
    obtain ⟨hi, _, hp⟩ :=
      affineSmooth_preserves_mass ψ g hψ hψ₀ hψ₁ ih.1 (fun x ↦ (ih.2.1 x).1) hC
        (fun x ↦ (ih.2.1 x).2)
    have hs :=
      affineSmooth_sq_integral_le ψ g hC hψ hψ₀ hψ₁ ih.1
        (fun x ↦ by
          rw [Real.norm_of_nonneg (ih.2.1 x).1]; exact (ih.2.1 x).2)
    dsimp only
    rw [Function.iterate_succ_apply']
    exact ⟨hi, hp, hs.trans ih.2.2⟩

/-- Under the affine substitution x ↦ ax+b, the Fourier transform acquires
the Jacobian |a|⁻¹ and a scalar phase, and is evaluated at ξ/a. -/
theorem fourier_comp_affine (f : ℝ → ℂ) {a : ℝ} (ha : a ≠ 0) (b ξ : ℝ) :
    FourierTransform.fourier (fun x : ℝ ↦ f (a * x + b)) ξ =
      (|a|⁻¹ : ℝ) •
        (Complex.exp ((2 * Real.pi * b * (ξ / a) : ℝ) * Complex.I) *
          FourierTransform.fourier f (ξ / a)) := by
  let p := Complex.exp ((2 * Real.pi * b * (ξ / a) : ℝ) * Complex.I)
  let g (x : ℝ) := Complex.exp ((-2 * Real.pi * x * (ξ / a) : ℝ) * Complex.I) * f x
  have hp (x : ℝ) :
    -2 * Real.pi * x * ξ = 2 * Real.pi * b * (ξ / a) + -2 * Real.pi * (a * x + b) * (ξ / a) := by
    have h := (mul_div_cancel₀ ξ ha)
    calc
      _ = -2 * Real.pi * x * (a * (ξ / a)) := by rw [h]
      _ = _ := by ring
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have he (x : ℝ) :
    Complex.exp (Complex.ofReal (-2 * Real.pi * x * ξ) * Complex.I) * f (a * x + b) =
      p * g (a * x + b) := by
    rw [hp, Complex.ofReal_add, add_mul, Complex.exp_add]
    exact mul_assoc _ _ _
  simp only [smul_eq_mul]
  change
    (∫ x : ℝ, Complex.exp (Complex.ofReal (-2 * Real.pi * x * ξ) * Complex.I) * f (a * x + b)) =
      (|a|⁻¹ : ℝ) • (p * ∫ x : ℝ, g x)
  simp only [he]
  rw [MeasureTheory.Measure.integral_comp_mul_left (fun x ↦ p * g (x + b)), abs_inv,
    MeasureTheory.integral_add_right_eq_self (fun x ↦ p * g x) b, MeasureTheory.integral_const_mul]

/-- The Fourier transform commutes with finite integrable linear combinations. -/
theorem fourier_finset_linear {ι : Type*} (U : Finset ι) (c : ι → ℂ) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ U, MeasureTheory.Integrable (f i)) (ξ : ℝ) :
    FourierTransform.fourier (fun x : ℝ ↦ ∑ i ∈ U, c i * f i x) ξ =
      ∑ i ∈ U, c i * FourierTransform.fourier (f i) ξ := by
  let e (x : ℝ) := Complex.exp (Complex.ofReal (-2 * Real.pi * x * ξ) * Complex.I)
  have he : Continuous e := by
    dsimp only [e]
    fun_prop
  have hi (i : ι) (h : i ∈ U) : MeasureTheory.Integrable (fun x ↦ e x * f i x) := by
    refine
      (hf i h).norm.mono' (he.aestronglyMeasurable.mul (hf i h).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [e, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      mul_zero, zero_mul, sub_zero, Real.exp_zero, one_mul, le_rfl]
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  change (∫ x : ℝ, e x * ∑ i ∈ U, c i * f i x) = ∑ i ∈ U, c i * ∫ x : ℝ, e x * f i x
  have hm (x : ℝ) : (∑ i ∈ U, e x * (c i * f i x)) = ∑ i ∈ U, c i * (e x * f i x) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  simp only [Finset.mul_sum, hm]
  rw [MeasureTheory.integral_finsetSum U (fun i h ↦ (hi i h).const_mul (c i))]
  exact Finset.sum_congr rfl fun i _ ↦ MeasureTheory.integral_const_mul _ _

/-- Expand the Fourier transform of a finite gcd-twisted affine sum.
Each term retains its residue factor, Jacobian, and translation phase. -/
theorem fourier_affineGcdSum {ι : Type*} (q : ℕ) (U : Finset ι) (b m₁ m₂ m₃ : ι → ℤ) (f : ℤ → ℝ → ℝ)
    (a : ℤ) (ξ : ℝ) (hf : ∀ j, MeasureTheory.Integrable (fun x : ℝ ↦ Complex.ofReal (f j x)))
    (h₁ : ∀ i ∈ U, m₁ i ≠ 0) (h₂ : ∀ i ∈ U, m₂ i ≠ 0) :
    let s (i : ι) := (m₁ i : ℝ) / (m₂ i : ℝ)
    let v (i : ι) := (m₃ i : ℝ) / (m₂ i : ℝ)
    FourierTransform.fourier (fun x ↦ Complex.ofReal (affineGcdSum q U b m₁ m₂ m₃ f a x)) ξ =
      ∑ i ∈ U,
        (Int.gcd (q : ℤ) (a * m₁ i + b i * m₂ i + m₃ i) : ℂ) *
          ((|s i|⁻¹ : ℝ) •
            (Complex.exp ((2 * Real.pi * v i * (ξ / s i) : ℝ) * Complex.I) *
              FourierTransform.fourier (fun x ↦ Complex.ofReal (f (b i) x)) (ξ / s i))) := by
  intro s v
  let g (i : ι) (x : ℝ) := Complex.ofReal (f (b i) (s i * x + v i))
  let c (i : ι) : ℂ := Int.gcd (q : ℤ) (a * m₁ i + b i * m₂ i + m₃ i)
  have hs (i : ι) (hi : i ∈ U) : s i ≠ 0 :=
    div_ne_zero (Int.cast_ne_zero.mpr (h₁ i hi)) (Int.cast_ne_zero.mpr (h₂ i hi))
  have hg : ∀ i ∈ U, MeasureTheory.Integrable (g i) := by
    intro i hi
    have h :=
      MeasureTheory.MeasurePreserving.integrable_comp_of_integrable
        (MeasureTheory.measurePreserving_add_right MeasureTheory.volume (v i)) (hf (b i))
    exact h.comp_mul_left' (hs i hi)
  have he :
    (fun x ↦ Complex.ofReal (affineGcdSum q U b m₁ m₂ m₃ f a x)) = fun x ↦
      ∑ i ∈ U, c i * g i x := by
    funext x
    simp only [affineGcdSum, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun y ↦ c i * Complex.ofReal (f (b i) y)) ?_
    dsimp only [s, v]
    ring
  rw [he, fourier_finset_linear U c g hg]
  exact
    Finset.sum_congr rfl fun i hi ↦
      congrArg (c i * ·)
        (fourier_comp_affine (fun x ↦ Complex.ofReal (f (b i) x)) (hs i hi) (v i) ξ)

/-- A nondegenerate affine pullback stays in Schwartz space.
Translation and dilation are applied in that order to the argument. -/
private noncomputable def affineSchwartz (f : SchwartzMap ℝ ℂ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun x : ℝ ↦ a * x) (by fun_prop)
    (antilipschitzWith_mul_left ha) (f.compSubConstCLM ℂ (-b))

/-- Evaluate the affine pullback of a Schwartz function. -/
private theorem affineSchwartz_apply (f : SchwartzMap ℝ ℂ) {a : ℝ} (ha : a ≠ 0) (b x : ℝ) :
    affineSchwartz f ha b x = f (a * x + b) := by
  change f (a * x - -b) = f (a * x + b)
  rw [sub_neg_eq_add]

/-- A finite affine gcd sum with Schwartz inputs satisfies Plancherel.
The second moment equals the sum of integrals of squared Fourier magnitudes. -/
theorem affineGcdMoment_eq_fourier {ι : Type*} (q : ℕ) (U : Finset ι) (b m₁ m₂ m₃ : ι → ℤ)
    (V : Finset ℤ) (f : ℤ → ℝ → ℝ) (F : ℤ → SchwartzMap ℝ ℂ)
    (hF : ∀ j x, F j x = Complex.ofReal (f j x)) (h₁ : ∀ i ∈ U, m₁ i ≠ 0) (h₂ : ∀ i ∈ U, m₂ i ≠ 0) :
    affineGcdMoment q U b m₁ m₂ m₃ V f =
      ∑ a ∈ V,
        ∫ ξ : ℝ,
          ‖FourierTransform.fourier (fun x ↦ Complex.ofReal (affineGcdSum q U b m₁ m₂ m₃ f a x))
                ξ‖ ^
            2 := by
  let s (i : ι) := (m₁ i : ℝ) / (m₂ i : ℝ)
  let v (i : ι) := (m₃ i : ℝ) / (m₂ i : ℝ)
  have hs (i : U) : s i.val ≠ 0 :=
    div_ne_zero (Int.cast_ne_zero.mpr (h₁ i.val i.property))
      (Int.cast_ne_zero.mpr (h₂ i.val i.property))
  unfold affineGcdMoment
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let c (i : ι) : ℂ := Int.gcd (q : ℤ) (a * m₁ i + b i * m₂ i + m₃ i)
  let G : SchwartzMap ℝ ℂ := ∑ i ∈ U.attach, c i.val • affineSchwartz (F (b i.val)) (hs i) (v i.val)
  have hG (x : ℝ) : G x = Complex.ofReal (affineGcdSum q U b m₁ m₂ m₃ f a x) := by
    simp only [G, sum_apply, smul_apply, affineSchwartz_apply, hF, smul_eq_mul, affineGcdSum,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [Finset.sum_attach U (fun i ↦ c i * Complex.ofReal (f (b i) (s i * x + v i)))]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun y ↦ c i * Complex.ofReal (f (b i) y)) ?_
    dsimp only [s, v]
    ring
  have he : (G : ℝ → ℂ) = fun x ↦ Complex.ofReal (affineGcdSum q U b m₁ m₂ m₃ f a x) := funext hG
  have h := (SchwartzMap.integral_norm_sq_fourier G).symm
  change (∫ x : ℝ, ‖G x‖ ^ 2) = ∫ ξ : ℝ, ‖FourierTransform.fourier (G : ℝ → ℂ) ξ‖ ^ 2 at h
  rw [he] at h
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

/-- Complete residue summation makes distinct additive frequencies orthogonal. -/
theorem stdAddChar_pair_sum {q : ℕ} [NeZero q] (r s : ZMod q) :
    (∑ a : ZMod q, ZMod.stdAddChar (a * r) * star (ZMod.stdAddChar (a * s) : ℂ)) =
      if r = s then (q : ℂ) else 0 := by
  have he (a : ZMod q) :
    ZMod.stdAddChar (a * r) * star (ZMod.stdAddChar (a * s) : ℂ) =
      (ZMod.stdAddChar (a * (r - s)) : ℂ) := by
    simp only [ZMod.stdAddChar_apply, Complex.star_def, ← Circle.coe_inv_eq_conj,
      ← AddChar.map_neg_eq_inv, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, sub_eq_add_neg, mul_add,
      mul_neg]
  simp only [he]
  have h := AddChar.sum_mulShift (r - s) (ZMod.isPrimitive_stdAddChar q)
  simpa only [AddChar.mulShift_apply, mul_comm (r - s), sub_eq_zero, ZMod.card, Nat.cast_ite,
    Nat.cast_zero] using h

/-- The complete residue average of the squared magnitude of a finite exponential
sum retains precisely the cross terms with matching frequencies modulo q. -/
theorem residue_exponential_square_eq {ι : Type*} {q : ℕ} [NeZero q] (U : Finset ι) (r : ι → ZMod q)
    (c : ι → ℂ) :
    (∑ a : ZMod q, Complex.ofReal (‖∑ i ∈ U, c i * (ZMod.stdAddChar (a * r i) : ℂ)‖ ^ 2)) =
      (q : ℂ) * ∑ i ∈ U, ∑ j ∈ U, if r j = r i then c j * star (c i) else 0 := by
  have he (z : ℂ) : Complex.ofReal (‖z‖ ^ 2) = z * star z := by
    rw [Complex.ofReal_pow, Complex.star_def, Complex.mul_conj']
  simp only [he, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hm (a : ZMod q) :
    (c j * (ZMod.stdAddChar (a * r j) : ℂ)) * (star (ZMod.stdAddChar (a * r i) : ℂ) * star (c i)) =
      (c j * star (c i)) *
        ((ZMod.stdAddChar (a * r j) : ℂ) * star (ZMod.stdAddChar (a * r i) : ℂ)) := by
    ring
  simp only [hm, ← Finset.mul_sum]
  rw [stdAddChar_pair_sum]
  by_cases h : r j = r i
  · simp only [ite_eq_left h]
    ring
  · simp only [ite_eq_right h, mul_zero]

/-- Restricting the outer residue sum, in particular to units, is bounded
by the complete orthogonality sum with only matching-frequency terms. -/
theorem residue_exponential_square_le {ι : Type*} {q : ℕ} [NeZero q] (V : Finset (ZMod q))
    (U : Finset ι) (r : ι → ZMod q) (c : ι → ℂ) :
    (∑ a ∈ V, ‖∑ i ∈ U, c i * (ZMod.stdAddChar (a * r i) : ℂ)‖ ^ 2) ≤
      (q : ℝ) * (∑ i ∈ U, ∑ j ∈ U, if r j = r i then c j * star (c i) else 0).re := by
  have h := congrArg Complex.re (residue_exponential_square_eq U r c)
  simp only [Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero] at h
  simp only [Complex.re_sum]
  exact
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ V)
          (fun _ _ _ ↦ sq_nonneg _)).trans_eq
      h

/-- Apply the finite periodic Poisson formula to a translated gcd weight.
The residue shift is moved from the gcd to the dual additive character. -/
theorem shifted_gcd_sum_poisson {q : ℕ} [NeZero q] (U : Finset ℤ) (f : SchwartzMap ℝ ℂ) (c : ℤ)
    (hf : ∀ n : ℤ, n ∉ U → f n = 0) :
    (∑ n ∈ U, (Int.gcd (q : ℤ) (n + c) : ℂ) * f n) =
      ∑ d : ZMod q,
        (q.gcd d.val : ℂ) *
          ∑' k : ℤ,
            ((q : ℝ)⁻¹ : ℝ) •
              ((FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / q) *
                ZMod.stdAddChar ((k : ZMod q) * (d - (c : ZMod q)))) := by
  let g (d : ZMod q) := (q.gcd d.val : ℂ)
  have he (n : ℤ) : (Int.gcd (q : ℤ) (n + c) : ℂ) = g ((n : ZMod q) + c) := by
    dsimp only [g]
    rw [← Int.cast_add, gcd_frequency_residue (dvd_refl q)]
    rfl
  simp only [he]
  rw [finite_periodic_sum_poisson U f (fun d : ZMod q ↦ g (d + (c : ZMod q))) hf]
  simp only [poisson_phase_eq_stdAddChar]
  classical
  refine Fintype.sum_equiv (Equiv.addRight (c : ZMod q)) _ _ fun d ↦ ?_
  simp only [show (Equiv.addRight (c : ZMod q)) d = d + (c : ZMod q) from rfl, add_sub_cancel_right,
    g]

/-- A linear modulation of the input shifts the Fourier transform by its frequency. -/
theorem fourier_mul_linear_phase (f : ℝ → ℂ) (η ξ : ℝ) :
    FourierTransform.fourier (fun x ↦ Complex.exp ((2 * Real.pi * x * η : ℝ) * Complex.I) * f x) ξ =
      FourierTransform.fourier f (ξ - η) := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  congr 3
  apply congrArg Complex.ofReal
  ring

/-- The finite additive Fourier coefficient of the gcd weight on residues modulo q. -/
noncomputable def gcdFourierCoefficient (q : ℕ) [NeZero q] (k : ℤ) : ℂ :=
  ∑ d : ZMod q, (q.gcd d.val : ℂ) * ZMod.stdAddChar ((k : ZMod q) * d)

/-- Reorder the shifted gcd Poisson expansion by dual frequency. The entire
dependence on the translating integer c is a single additive phase. -/
theorem shifted_gcd_sum_poisson_dual {q : ℕ} [NeZero q] (U : Finset ℤ) (f : SchwartzMap ℝ ℂ) (c : ℤ)
    (hf : ∀ n : ℤ, n ∉ U → f n = 0) :
    (∑ n ∈ U, (Int.gcd (q : ℤ) (n + c) : ℂ) * f n) =
      ∑' k : ℤ,
        (((q : ℝ)⁻¹ : ℝ) • (FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / q)) *
          gcdFourierCoefficient q k *
          ZMod.stdAddChar (-((k : ZMod q) * (c : ZMod q))) := by
  rw [shifted_gcd_sum_poisson U f c hf]
  let H (d : ZMod q) (k : ℤ) :=
    ((q : ℝ)⁻¹ : ℝ) •
      ((FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / q) *
        ZMod.stdAddChar ((k : ZMod q) * (d - (c : ZMod q))))
  have hs (d : ZMod q) : Summable (H d) := by
    apply summable_poisson_terms f (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
    intro k
    rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  change (∑ d : ZMod q, (q.gcd d.val : ℂ) * ∑' k, H d k) = _
  simp only [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun d _ ↦ (hs d).mul_left (q.gcd d.val : ℂ))]
  refine tsum_congr fun k ↦ ?_
  unfold gcdFourierCoefficient
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have he :
    ZMod.stdAddChar ((k : ZMod q) * (d - (c : ZMod q))) =
      ZMod.stdAddChar ((k : ZMod q) * d) * ZMod.stdAddChar (-((k : ZMod q) * (c : ZMod q))) := by
    rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
  simp only [H, he, Complex.real_smul]
  ring

/-- The shift in the affine Poisson formula separates into the outer-residue
frequency −km₁ and a factor independent of the outer residue. -/
theorem affine_dual_phase_factor {q : ℕ} [NeZero q] (a b m₁ m₂ k : ℤ) :
    ZMod.stdAddChar (-((k : ZMod q) * ((a * m₁ + b * m₂ : ℤ) : ZMod q))) =
      ZMod.stdAddChar ((a : ZMod q) * (-((k : ZMod q) * (m₁ : ZMod q)))) *
        ZMod.stdAddChar (-((k : ZMod q) * ((b * m₂ : ℤ) : ZMod q))) := by
  have he :
    -((k : ZMod q) * ((a * m₁ + b * m₂ : ℤ) : ZMod q)) =
      (a : ZMod q) * (-((k : ZMod q) * (m₁ : ZMod q))) +
        -((k : ZMod q) * ((b * m₂ : ℤ) : ZMod q)) := by
    simp only [Int.cast_add, Int.cast_mul]
    ring
  rw [he, AddChar.map_add_eq_mul]

/-- A nonzero integer product has at most twice as many ordered factorizations
as the absolute value has positive divisors. The sign and magnitude of the
first factor determine the pair. -/
theorem signed_product_fiber_card_le (U : Finset (ℤ × ℤ)) {n : ℤ} (hn : n ≠ 0) :
    (U.filter (fun p ↦ p.1 * p.2 = n)).card ≤ 2 * n.natAbs.divisors.card := by
  let V := U.filter (fun p ↦ p.1 * p.2 = n)
  have hprod (p : V) : p.val.1 * p.val.2 = n := (Finset.mem_filter.mp p.property).2
  have hd (p : V) : p.val.1.natAbs ∈ n.natAbs.divisors := by
    refine Nat.mem_divisors.mpr ⟨⟨p.val.2.natAbs, ?_⟩, fun h ↦ hn (Int.natAbs_eq_zero.mp h)⟩
    rw [← Int.natAbs_mul, hprod p]
  let g (p : V) : Bool × ↥n.natAbs.divisors := (decide (0 ≤ p.val.1), ⟨p.val.1.natAbs, hd p⟩)
  have hg : Function.Injective g := by
    intro p r he
    have hab : p.val.1.natAbs = r.val.1.natAbs := congrArg (fun z ↦ z.2.val) he
    have hsign : decide (0 ≤ p.val.1) = decide (0 ≤ r.val.1) := congrArg Prod.fst he
    have hab' := congrArg Int.ofNat hab
    change (p.val.1.natAbs : ℤ) = (r.val.1.natAbs : ℤ) at hab'
    rw [Int.natCast_natAbs, Int.natCast_natAbs] at hab'
    have hfirst : p.val.1 = r.val.1 := by
      by_cases hp : 0 ≤ p.val.1
      · have hr : 0 ≤ r.val.1 := by simpa only [hp, decide_true, decide_eq_true_eq] using hsign.symm
        simpa only [abs_of_nonneg hp, abs_of_nonneg hr] using hab'
      · have hr : ¬0 ≤ r.val.1 := by
          simpa only [hp, decide_false, decide_eq_false_iff_not] using hsign.symm
        apply neg_injective
        simpa only [abs_of_neg (lt_of_not_ge hp), abs_of_neg (lt_of_not_ge hr)] using hab'
    have hp₀ : p.val.1 ≠ 0 := fun h ↦ hn (by simpa only [h, zero_mul] using (hprod p).symm)
    have hsecond : p.val.2 = r.val.2 := by
      apply mul_left_cancel₀ hp₀
      rw [hprod p, hfirst, hprod r]
    exact Subtype.ext (Prod.ext hfirst hsecond)
  have h := Fintype.card_le_of_injective g hg
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, V] using h

/-- Inside a product window narrower than the modulus, membership in a
nonzero product's residue class forces equality of the integer products. -/
theorem signed_product_residue_card_le {q : ℕ} [NeZero q] (U : Finset (ℤ × ℤ)) {n : ℤ} (hn : n ≠ 0)
    (hw : ∀ p ∈ U, |p.1 * p.2 - n| < (q : ℤ)) :
    (U.filter (fun p ↦ ((p.1 * p.2 : ℤ) : ZMod q) = (n : ZMod q))).card ≤
      2 * n.natAbs.divisors.card := by
  refine (Finset.card_le_card ?_).trans (signed_product_fiber_card_le U hn)
  intro p hp
  obtain ⟨hpU, he⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨hpU, sub_eq_zero.mp ?_⟩
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub n (p.1 * p.2) q).mp he.symm
  by_cases hk₀ : k = 0
  · rw [hk, hk₀, mul_zero]
  · have h := hw p hpU
    rw [hk, abs_mul, abs_of_nonneg (Int.natCast_nonneg q)] at h
    have h₁ : (1 : ℤ) ≤ |k| := Int.add_one_le_iff.mpr (abs_pos.mpr hk₀)
    have hle := mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg q)
    rw [mul_one] at hle
    exact (not_lt_of_ge hle h).elim

/-- A bound on the multiplicity of each residue frequency controls the
quadratic average without taking absolute values before residue orthogonality. -/
theorem residue_square_le_of_multiplicity {ι : Type*} {q : ℕ} [NeZero q] (V : Finset (ZMod q))
    (U : Finset ι) (r : ι → ZMod q) (c : ι → ℂ) (M : ℕ)
    (hm : ∀ d, (U.filter (fun i ↦ r i = d)).card ≤ M) :
    (∑ a ∈ V, ‖∑ i ∈ U, c i * (ZMod.stdAddChar (a * r i) : ℂ)‖ ^ 2) ≤
      (q : ℝ) * M * ∑ i ∈ U, ‖c i‖ ^ 2 := by
  let C (d : ZMod q) := ∑ i ∈ U.filter (fun i ↦ r i = d), c i
  have he (a : ZMod q) :
    (∑ i ∈ U, c i * ZMod.stdAddChar (a * r i)) = ∑ d, C d * ZMod.stdAddChar (a * d) := by
    rw [←
      Finset.sum_fiberwise_of_maps_to (g := r) (t := Finset.univ)
        (fun i (_ : i ∈ U) ↦ Finset.mem_univ (r i))]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    dsimp only [C]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  simp only [he]
  have h := residue_exponential_square_le V Finset.univ id C
  simp only [id_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Complex.re_sum, Complex.star_def,
    Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re] at h
  refine h.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [←
    Finset.sum_fiberwise_of_maps_to (g := r) (t := Finset.univ)
      (fun i (_ : i ∈ U) ↦ Finset.mem_univ (r i)) (fun i ↦ ‖c i‖ ^ 2),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  let W := U.filter (fun i ↦ r i = d)
  have hc := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le W c) 2
  have hs := Finset.sum_mul_sq_le_sq_mul_sq W (fun i ↦ ‖c i‖) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_comm (∑ i ∈ W, ‖c i‖ ^ 2)] at hs
  exact
    (hc.trans hs).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm d))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- If the nonzero products in a Fourier window occupy an interval shorter
than q, the residue second moment loses only twice the maximum divisor count. -/
theorem product_window_residue_square_le {q M : ℕ} [NeZero q] (V : Finset (ZMod q))
    (U : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) {ξ R : ℝ} (hR : 2 * R < (q : ℝ))
    (hw : ∀ p ∈ U, |((p.1 * p.2 : ℤ) : ℝ) - (q : ℝ) * ξ| ≤ R) (h₀ : ∀ p ∈ U, p.1 * p.2 ≠ 0)
    (hτ : ∀ p ∈ U, (p.1 * p.2).natAbs.divisors.card ≤ M) :
    (∑ a ∈ V, ‖∑ p ∈ U, c p * ZMod.stdAddChar (a * (-((p.1 * p.2 : ℤ) : ZMod q)))‖ ^ 2) ≤
      (q : ℝ) * (2 * M : ℕ) * ∑ p ∈ U, ‖c p‖ ^ 2 := by
  refine
    residue_square_le_of_multiplicity V U (fun p ↦ -((p.1 * p.2 : ℤ) : ZMod q)) c (2 * M) fun d ↦ ?_
  let S := U.filter (fun p ↦ -((p.1 * p.2 : ℤ) : ZMod q) = d)
  obtain hS | ⟨p, hp⟩ := S.eq_empty_or_nonempty
  · change S.card ≤ _
    rw [hS, Finset.card_empty]
    exact Nat.zero_le _
  have hpU := (Finset.mem_filter.mp hp).1
  have hres : S ⊆ U.filter (fun j ↦ ((j.1 * j.2 : ℤ) : ZMod q) = ((p.1 * p.2 : ℤ) : ZMod q)) :=
    fun j hj ↦
    Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hj).1,
        neg_injective ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hp).2.symm)⟩
  have hwidth (j : ℤ × ℤ) (hj : j ∈ U) : |j.1 * j.2 - p.1 * p.2| < (q : ℤ) := by
    apply Int.cast_lt (R := ℝ) |>.mp
    rw [Int.cast_abs, Int.cast_sub, Int.cast_natCast]
    have he :
      ((j.1 * j.2 : ℤ) : ℝ) - ((p.1 * p.2 : ℤ) : ℝ) =
        (((j.1 * j.2 : ℤ) : ℝ) - (q : ℝ) * ξ) - (((p.1 * p.2 : ℤ) : ℝ) - (q : ℝ) * ξ) := by
      ring
    rw [he]
    exact ((abs_sub _ _).trans (add_le_add (hw j hj) (hw p hpU))).trans_lt (by linarith only [hR])
  exact
    (Finset.card_le_card hres).trans
      ((signed_product_residue_card_le U (h₀ p hpU) hwidth).trans
        (Nat.mul_le_mul_left 2 (hτ p hpU)))

/-- The shifted quadratic kernel has a positive denominator at every
real displacement. Its reciprocal is therefore nonnegative, including
at the lattice point nearest the shift. -/
private theorem shifted_kernel_nonneg (x : ℝ) : 0 ≤ (1 + x ^ 2)⁻¹ := by
  exact inv_nonneg.mpr (add_nonneg zero_le_one (sq_nonneg x))

/-- The quadratic envelope on the integer lattice is summable uniformly in
its real center. This allows Poisson tails centered at a noninteger frequency. -/
theorem shifted_lattice_quadratic_mass (v : ℝ) :
    Summable (fun k : ℤ ↦ (1 + |(k : ℝ) - v| ^ 2)⁻¹) ∧
      (∑' k : ℤ, (1 + |(k : ℝ) - v| ^ 2)⁻¹) ≤
        ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹ := by
  have hf (U : Finset ℤ) :
    (∑ k ∈ U, (1 + |(k : ℝ) - v| ^ 2)⁻¹) ≤
      ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹ := by
    refine separated_quadratic_mass_le U (fun k ↦ (k : ℝ)) v fun i _ j _ hne ↦ ?_
    have hi : (1 : ℤ) ≤ |i - j| := Int.add_one_le_iff.mpr (abs_pos.mpr (sub_ne_zero.mpr hne))
    have h := Int.cast_le (R := ℝ) |>.mpr hi
    simpa only [Int.cast_one, Int.cast_abs, Int.cast_sub] using h
  have hs := summable_of_sum_le (fun k : ℤ ↦ shifted_kernel_nonneg |(k : ℝ) - v|) hf
  exact ⟨hs, hs.tsum_le_of_sum_le hf⟩

/-- A shifted lattice tail with pointwise decay of order m+2 is bounded
uniformly in the center by an inverse m-th power of the window radius. -/
theorem shifted_lattice_tail_le (g : ℤ → ℂ) (v : ℝ) (m : ℕ) {R C : ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hg : ∀ k : ℤ, R ≤ |(k : ℝ) - v| → ‖g k‖ ≤ C * (|(k : ℝ) - v| ^ (m + 2))⁻¹) :
    ‖∑' k : ℤ, if R ≤ |(k : ℝ) - v| then g k else 0‖ ≤
      (2 * C * (R ^ m)⁻¹) * ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹ := by
  let F (k : ℤ) := if R ≤ |(k : ℝ) - v| then g k else 0
  let U (k : ℤ) := (1 + |(k : ℝ) - v| ^ 2)⁻¹
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hscale := mul_nonneg (mul_nonneg zero_le_two hC) (inv_nonneg.mpr (pow_nonneg hR₀.le m))
  have hp (k : ℤ) : ‖F k‖ ≤ (2 * C * (R ^ m)⁻¹) * U k := by
    by_cases hk : R ≤ |(k : ℝ) - v|
    · let x := |(k : ℝ) - v|
      have hx : 0 < x := hR₀.trans_le hk
      have hb : (x ^ 2)⁻¹ ≤ 2 * U k := by
        change (x ^ 2)⁻¹ ≤ 2 * (1 + x ^ 2)⁻¹
        rw [← one_div, ← div_eq_mul_inv]
        apply
          (div_le_div_iff₀ (pow_pos hx _) (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).mpr
        have htwo := pow_le_pow_left₀ zero_le_one (hR.trans hk) 2
        linarith only [htwo]
      rw [show F k = g k from ite_eq_left hk]
      calc
        _ ≤ C * (x ^ (m + 2))⁻¹ := hg k hk
        _ = (C * (x ^ m)⁻¹) * (x ^ 2)⁻¹ := by
          rw [pow_add, mul_inv_rev]; ring
        _ ≤ (C * (R ^ m)⁻¹) * (2 * U k) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hR₀ _) (pow_le_pow_left₀ hR₀.le hk _))
              hC)
            hb (inv_nonneg.mpr (sq_nonneg _)) (mul_nonneg hC (inv_nonneg.mpr (pow_nonneg hR₀.le _)))
        _ = _ := by ring
    · rw [show F k = 0 from ite_eq_right hk, norm_zero]
      dsimp only [U]
      exact mul_nonneg hscale (shifted_kernel_nonneg _)
  obtain ⟨hs, hb⟩ := shifted_lattice_quadratic_mass v
  have hmaj := hs.mul_left (2 * C * (R ^ m)⁻¹)
  have hn := Summable.of_nonneg_of_le (fun k ↦ norm_nonneg (F k)) hp hmaj
  have ht := hn.tsum_le_tsum hp hmaj
  rw [tsum_mul_left] at ht
  exact (norm_tsum_le_tsum_norm hn).trans (ht.trans (mul_le_mul_of_nonneg_left hb (hscale)))

/-- The scaled derivative mass of a Schwartz function is nonnegative
at every order. Its weight is a reciprocal power of twice pi and the
integrand is a norm, as required by both shifted Fourier tail estimates. -/
private theorem smooth_deriv_mass_nonneg (f : SchwartzMap ℝ ℂ) (n : ℕ) :
    0 ≤ ((2 * Real.pi) ^ n)⁻¹ * ∫ x : ℝ, ‖iteratedDeriv n f x‖ := by
  exact
    mul_nonneg (inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _))
      (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)

/-- Apply the shifted lattice tail bound to a Schwartz Fourier cutoff
with any bounded coefficient sequence. Both the scale and window losses are explicit. -/
theorem shifted_fourier_tail_le (f : SchwartzMap ℝ ℂ) (z : ℤ → ℂ) (v : ℝ) (m : ℕ) {s R B : ℝ}
    (hs : 0 < s) (hR : 1 ≤ R) (hB : 0 ≤ B) (hz : ∀ k, ‖z k‖ ≤ B) :
    let D := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) f x‖
    ‖∑' k : ℤ,
          if R ≤ |(k : ℝ) - v| then z k * (FourierTransform.fourier f : ℝ → ℂ) (s * ((k : ℝ) - v))
          else 0‖ ≤
      (2 * (B * D * (s ^ (m + 2))⁻¹) * (R ^ m)⁻¹) *
        ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹ := by
  intro D
  have hD : 0 ≤ D := by exact smooth_deriv_mass_nonneg f _
  refine
    shifted_lattice_tail_le _ v m hR
      (mul_nonneg (mul_nonneg hB hD) (inv_nonneg.mpr (pow_nonneg hs.le _))) fun k hk ↦ ?_
  let ξ := s * ((k : ℝ) - v)
  have hξ : 0 < |ξ| := by
    dsimp only [ξ]
    rw [abs_mul, abs_of_pos hs]
    exact mul_pos hs (zero_lt_one.trans_le (hR.trans hk))
  have h := schwartz_fourier_deriv_le f (m + 2) ξ
  have hdec : ‖(FourierTransform.fourier f : ℝ → ℂ) ξ‖ ≤ D * (|ξ| ^ (m + 2))⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hξ _)).mpr
    have hc : 0 < (2 * Real.pi) ^ (m + 2) := pow_pos (mul_pos zero_lt_two Real.pi_pos) _
    dsimp only [D]
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hc).mpr
    simpa only [mul_pow, mul_comm, mul_left_comm, mul_assoc] using h
  rw [norm_mul]
  refine (mul_le_mul (hz k) hdec (norm_nonneg _) hB).trans_eq ?_
  dsimp only [ξ]
  rw [abs_mul, abs_of_pos hs, mul_pow, mul_inv_rev]
  ring

/-- Dilate a Schwartz cutoff by a nonzero width, keeping its center at zero.
The result at `x` is the original cutoff at `L⁻¹ * x`. -/
noncomputable def scaledSchwartzCutoff (f : SchwartzMap ℝ ℂ) {L : ℝ} (hL : L ≠ 0) :
    SchwartzMap ℝ ℂ :=
  affineSchwartz f (inv_ne_zero hL) 0

/-- Evaluate the dilated cutoff by dividing its input by the width. -/
theorem scaledSchwartzCutoff_apply (f : SchwartzMap ℝ ℂ) {L : ℝ} (hL : L ≠ 0) (x : ℝ) :
    scaledSchwartzCutoff f hL x = f (x / L) := by
  change affineSchwartz f (inv_ne_zero hL) 0 x = _
  rw [affineSchwartz_apply, add_zero, div_eq_inv_mul]

/-- A cutoff vanishing outside the unit interval of radius one has, after
dilation, integer samples supported between the ceiling and floor of its endpoints. -/
theorem scaled_cutoff_integer_support (f : SchwartzMap ℝ ℂ) {L : ℝ} (hL : 0 < L)
    (hf : ∀ x : ℝ, 1 < |x| → f x = 0) (n : ℤ) (hn : n ∉ Finset.Icc ⌈-L⌉ ⌊L⌋) :
    scaledSchwartzCutoff f hL.ne' n = 0 := by
  rw [scaledSchwartzCutoff_apply]
  apply hf
  by_contra h
  have ha : |(n : ℝ)| ≤ L := by
    have hb := le_of_not_gt h
    rw [abs_div, abs_of_pos hL] at hb
    simpa only [one_mul] using (div_le_iff₀ hL).mp hb
  exact
    hn (Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (abs_le.mp ha).1, Int.le_floor.mpr (abs_le.mp ha).2⟩)

/-- Dilating the argument of a Schwartz cutoff multiplies the derivative
integral by one power of the width and one inverse power per derivative. -/
theorem integral_scaled_cutoff_deriv (f : SchwartzMap ℝ ℂ) (m : ℕ) {L : ℝ} (hL : 0 < L) :
    let W := scaledSchwartzCutoff f hL.ne'
    (∫ x : ℝ, ‖iteratedDeriv m (W : ℝ → ℂ) x‖) =
      L * (L ^ m)⁻¹ * ∫ x : ℝ, ‖iteratedDeriv m f x‖ := by
  intro W
  have he : (W : ℝ → ℂ) = fun x : ℝ ↦ f (L⁻¹ * x) := by
    funext x
    change affineSchwartz f (inv_ne_zero hL.ne') 0 x = _
    rw [affineSchwartz_apply, add_zero]
  rw [he, iteratedDeriv_comp_const_smul (f.smooth m) L⁻¹]
  simp only [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hL.le)]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.Measure.integral_comp_inv_mul_left (fun x : ℝ ↦ ‖iteratedDeriv m f x‖) L,
    smul_eq_mul, abs_of_pos hL, ← inv_pow]
  ring

/-- The first-power norm of a cutoff grows linearly with its dilation width. -/
theorem norm_scaled_cutoff_toLp_one (f : SchwartzMap ℝ ℂ) {L : ℝ} (hL : 0 < L) :
    ‖(scaledSchwartzCutoff f hL.ne').toLp 1‖ = L * ‖f.toLp 1‖ := by
  simpa only [iteratedDeriv_zero, pow_zero, inv_one, mul_one, SchwartzMap.norm_toLp_one] using
    integral_scaled_cutoff_deriv f 0 hL

/-- For a dilated cutoff, the same Poisson tail estimate retains every inverse
power of the cutoff width from the derivative integral. -/
theorem shifted_scaled_cutoff_tail_le (f : SchwartzMap ℝ ℂ) (z : ℤ → ℂ) (v : ℝ) (m : ℕ)
    {L s R B : ℝ} (hL : 0 < L) (hs : 0 < s) (hR : 1 ≤ R) (hB : 0 ≤ B) (hz : ∀ k, ‖z k‖ ≤ B) :
    let W := scaledSchwartzCutoff f hL.ne'
    let D :=
      ((2 * Real.pi) ^ (m + 2))⁻¹ * (L * (L ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) f x‖)
    ‖∑' k : ℤ,
          if R ≤ |(k : ℝ) - v| then z k * FourierTransform.fourier (W : ℝ → ℂ) (s * ((k : ℝ) - v))
          else 0‖ ≤
      (2 * (B * D * (s ^ (m + 2))⁻¹) * (R ^ m)⁻¹) *
        ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹ := by
  intro W D
  have h := shifted_fourier_tail_le W z v m hs hR hB hz
  have he :
    (∫ x : ℝ, ‖iteratedDeriv (m + 2) (W : ℝ → ℂ) x‖) =
      L * (L ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) f x‖ :=
    integral_scaled_cutoff_deriv f (m + 2) hL
  simpa only [SchwartzMap.fourier_coe, he, D] using h

/-- When (4M le q), the window (q/(4M)) has radius at least one and
the corresponding product window has diameter strictly below the modulus. -/
theorem poisson_window_radius_valid {q M : ℝ} (hM : 0 < M) (hq : 4 * M ≤ q) :
    1 ≤ q / (4 * M) ∧ 2 * (M * (q / (4 * M))) < q := by
  have h₄ := mul_pos (show (0 : ℝ) < 4 by norm_num only) hM
  refine ⟨(le_div_iff₀ h₄).mpr (by rwa [one_mul]), ?_⟩
  have he : 2 * (M * (q / (4 * M))) = q / 2 := by
    rw [← mul_div_assoc, ← mul_div_assoc]
    apply Eq.symm
    apply (eq_div_iff h₄.ne').mpr
    rw [div_eq_mul_inv]
    ring
  rw [he]
  linarith only [h₄.trans_le hq]

/-- Factor the modulus and width dependence of the narrow-window Poisson tail. -/
private theorem narrow_poisson_scale (q L M : ℝ) (hq : q ≠ 0) (m : ℕ) :
    (L ^ (m + 2))⁻¹ * (q⁻¹ ^ (m + 2))⁻¹ * ((q / (4 * M)) ^ m)⁻¹ =
      (q / L) ^ 2 * (4 * M / L) ^ m := by
  have he : (q / L) * (q / (4 * M))⁻¹ = 4 * M / L := by
    rw [inv_div, div_mul_div_comm, mul_comm L, mul_div_mul_left _ _ hq]
  rw [← he, mul_pow (q / L), ← inv_pow (q / (4 * M)), ← inv_pow q⁻¹, inv_inv, ← inv_pow L,
    pow_add L⁻¹, pow_add q]
  simp only [div_eq_mul_inv]
  ring

/-- With dual spacing (1/q) and radius (q/(4M)), the scaled cutoff tail
has geometric factor ((4M/L)^m). This isolates the condition on cutoff width. -/
theorem shifted_cutoff_narrow_tail_le (f : SchwartzMap ℝ ℂ) (z : ℤ → ℂ) (v : ℝ) (m : ℕ)
    {L q M B : ℝ} (hL : 0 < L) (hM : 0 < M) (hqM : 4 * M ≤ q) (hB : 0 ≤ B) (hz : ∀ k, ‖z k‖ ≤ B) :
    let W := scaledSchwartzCutoff f hL.ne'
    let D := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) f x‖
    ‖∑' k : ℤ,
          if q / (4 * M) ≤ |(k : ℝ) - v| then
            z k * FourierTransform.fourier (W : ℝ → ℂ) (q⁻¹ * ((k : ℝ) - v))
          else 0‖ ≤
      (2 * B * D * L * (q / L) ^ 2 * (4 * M / L) ^ m) *
        ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹ := by
  intro W D
  have hq : 0 < q := (mul_pos (show (0 : ℝ) < 4 by norm_num only) hM).trans_le hqM
  have h :=
    shifted_scaled_cutoff_tail_le f z v m hL (inv_pos.mpr hq) (poisson_window_radius_valid hM hqM).1
      hB hz
  refine h.trans_eq ?_
  dsimp only [D]
  conv_rhs =>
    arg 1; rw [mul_assoc]
  rw [← narrow_poisson_scale q L M hq.ne' m]
  ring

/-- The finite set of integers strictly within radius R of a real center v. -/
noncomputable def shiftedFrequencyBlock (v R : ℝ) : Finset ℤ :=
  (Finset.Icc ⌈v - R⌉ ⌊v + R⌋).filter (fun k ↦ |(k : ℝ) - v| < R)

/-- Membership in the finite shifted block is exactly the strict distance condition. -/
theorem mem_shiftedFrequencyBlock {v R : ℝ} {k : ℤ} :
    k ∈ shiftedFrequencyBlock v R ↔ |(k : ℝ) - v| < R := by
  simp only [shiftedFrequencyBlock, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨And.right, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · exact Int.ceil_le.mpr (by linarith only [(abs_lt.mp h).1])
  · exact Int.le_floor.mpr (by linarith only [(abs_lt.mp h).2])

/-- A closed real window of radius R contains at most 2R + 1 integers,
uniformly in its center v. -/
theorem int_closed_window_card_le (v : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ((Finset.Icc ⌈v - R⌉ ⌊v + R⌋).card : ℝ) ≤ 2 * R + 1 := by
  rw [Int.card_Icc]
  by_cases h : 0 ≤ ⌊v + R⌋ + 1 - ⌈v - R⌉
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg h, Int.cast_sub, Int.cast_add, Int.cast_one]
    linarith only [Int.floor_le (v + R), Int.le_ceil (v - R)]
  · rw [Int.toNat_of_nonpos (le_of_not_ge h), Nat.cast_zero]
    linarith only [hR]

/-- A strict window of nonnegative radius contains at most 2R + 1 integers,
uniformly in its center. The bound controls the pointwise multiplicity of dual terms. -/
theorem shiftedFrequencyBlock_card_le (v : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ((shiftedFrequencyBlock v R).card : ℝ) ≤ 2 * R + 1 :=
  (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (int_closed_window_card_le v hR)

/-- The norm of a gcd-weight Fourier coefficient is bounded by q squared. -/
theorem norm_gcdFourierCoefficient_le {q : ℕ} [NeZero q] (k : ℤ) :
    ‖gcdFourierCoefficient q k‖ ≤ (q : ℝ) ^ 2 := by
  unfold gcdFourierCoefficient
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : ZMod q, (q : ℝ) :=
      Finset.sum_le_sum fun d _ ↦ by
        rw [norm_mul, Complex.norm_natCast, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
        exact
          Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (Nat.gcd_dvd_left _ _))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ZMod.card, pow_two]

/-- The gcd Fourier coefficient is bounded uniformly by the modulus times its
number of divisors. Use a complete period of positive representatives for the gcd sum. -/
theorem norm_gcdFourierCoefficient_le_divisors {q : ℕ} [NeZero q] (k : ℤ) :
    ‖gcdFourierCoefficient q k‖ ≤ (q : ℝ) * (q.divisors.card : ℝ) := by
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have he : (∑ d : ZMod q, q.gcd d.val) = ∑ n ∈ Finset.range q, q.gcd n := by
    refine Finset.sum_bij (fun d _ ↦ d.val) (fun d _ ↦ Finset.mem_range.mpr d.val_lt) ?_ ?_ ?_
    · exact fun a _ b _ h ↦ ZMod.val_injective q h
    · intro n hn
      exact ⟨(n : ZMod q), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩
    · intro d _
      rfl
  have hperiod : (∑ n ∈ Finset.range q, q.gcd n) = ∑ n ∈ Finset.range q, q.gcd (n + 1) := by
    obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    have h0 : q.gcd 0 = q := Nat.gcd_zero_right q
    have h1 : q.gcd (l + 1) = q := by
      change q.gcd l.succ = q
      rw [← hl, Nat.gcd_self]
    conv_lhs => rw [hl, Finset.sum_range_succ']
    conv_rhs => rw [hl, Finset.sum_range_succ]
    rw [← hl, h0, h1]
  unfold gcdFourierCoefficient
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_natCast, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
  rw [← Nat.cast_sum, he, hperiod, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (sum_frequency_gcd_le q q hq)

/-- The dual series of the shifted gcd Poisson formula is absolutely summable. -/
theorem summable_shifted_gcd_dual {q : ℕ} [NeZero q] (f : SchwartzMap ℝ ℂ) (c : ℤ) :
    Summable
      (fun k : ℤ ↦
        (((q : ℝ)⁻¹ : ℝ) • (FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / q)) *
          gcdFourierCoefficient q k *
          ZMod.stdAddChar (-((k : ZMod q) * (c : ZMod q)))) := by
  have hs :=
    summable_poisson_terms f (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))) (fun _ ↦ 1)
      (fun _ ↦ by rw [norm_one])
  simp only [mul_one] at hs
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_ (hs.norm.mul_right ((q : ℝ) ^ 2))
  intro k
  simp only [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
  exact mul_le_mul_of_nonneg_left (norm_gcdFourierCoefficient_le k) (norm_nonneg _)

/-- Bound a shifted lattice tail outside any positive radius. The inverse
square of the radius controls the part of the quadratic envelope near the center. -/
theorem shifted_lattice_tail_le_pos (g : ℤ → ℂ) (v : ℝ) (m : ℕ) {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hg : ∀ k : ℤ, R ≤ |(k : ℝ) - v| → ‖g k‖ ≤ C * (|(k : ℝ) - v| ^ (m + 2))⁻¹) :
    ‖∑' k : ℤ, if R ≤ |(k : ℝ) - v| then g k else 0‖ ≤
      ((1 + (R ^ 2)⁻¹) * C * (R ^ m)⁻¹) * ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹ := by
  let F (k : ℤ) := if R ≤ |(k : ℝ) - v| then g k else 0
  let U (k : ℤ) := (1 + |(k : ℝ) - v| ^ 2)⁻¹
  have hR₀ : 0 < R := hR
  have hscale :=
    mul_nonneg (mul_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr (sq_nonneg R))) hC)
      (inv_nonneg.mpr (pow_nonneg hR₀.le m))
  have hp (k : ℤ) : ‖F k‖ ≤ ((1 + (R ^ 2)⁻¹) * C * (R ^ m)⁻¹) * U k := by
    by_cases hk : R ≤ |(k : ℝ) - v|
    · let x := |(k : ℝ) - v|
      have hx : 0 < x := hR₀.trans_le hk
      have hb : (x ^ 2)⁻¹ ≤ (1 + (R ^ 2)⁻¹) * U k := by
        change (x ^ 2)⁻¹ ≤ (1 + (R ^ 2)⁻¹) * (1 + x ^ 2)⁻¹
        rw [← one_div, ← div_eq_mul_inv]
        apply
          (div_le_div_iff₀ (pow_pos hx _) (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).mpr
        have hone : 1 ≤ (R ^ 2)⁻¹ * x ^ 2 := by
          calc
            1 = (R ^ 2)⁻¹ * R ^ 2 := (inv_mul_cancel₀ (pow_ne_zero 2 hR.ne')).symm
            _ ≤ _ :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hk 2) (inv_nonneg.mpr (sq_nonneg R))
        nlinarith only [hone]
      rw [show F k = g k from ite_eq_left hk]
      calc
        _ ≤ C * (x ^ (m + 2))⁻¹ := hg k hk
        _ = (C * (x ^ m)⁻¹) * (x ^ 2)⁻¹ := by
          rw [pow_add, mul_inv_rev]; ring
        _ ≤ (C * (R ^ m)⁻¹) * ((1 + (R ^ 2)⁻¹) * U k) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hR₀ _) (pow_le_pow_left₀ hR₀.le hk _))
              hC)
            hb (inv_nonneg.mpr (sq_nonneg _)) (mul_nonneg hC (inv_nonneg.mpr (pow_nonneg hR₀.le _)))
        _ = _ := by ring
    · rw [show F k = 0 from ite_eq_right hk, norm_zero]
      dsimp only [U]
      exact mul_nonneg hscale (shifted_kernel_nonneg _)
  obtain ⟨hs, hb⟩ := shifted_lattice_quadratic_mass v
  have hmaj := hs.mul_left ((1 + (R ^ 2)⁻¹) * C * (R ^ m)⁻¹)
  have hn := Summable.of_nonneg_of_le (fun k ↦ norm_nonneg (F k)) hp hmaj
  have ht := hn.tsum_le_tsum hp hmaj
  rw [tsum_mul_left] at ht
  exact (norm_tsum_le_tsum_norm hn).trans (ht.trans (mul_le_mul_of_nonneg_left hb (hscale)))

/-- Apply the positive-radius tail bound to a scaled Schwartz Fourier cutoff. -/
theorem shifted_fourier_tail_le_pos (f : SchwartzMap ℝ ℂ) (z : ℤ → ℂ) (v : ℝ) (m : ℕ) {s R B : ℝ}
    (hs : 0 < s) (hR : 0 < R) (hB : 0 ≤ B) (hz : ∀ k, ‖z k‖ ≤ B) :
    let D := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) f x‖
    ‖∑' k : ℤ,
          if R ≤ |(k : ℝ) - v| then z k * (FourierTransform.fourier f : ℝ → ℂ) (s * ((k : ℝ) - v))
          else 0‖ ≤
      ((1 + (R ^ 2)⁻¹) * (B * D * (s ^ (m + 2))⁻¹) * (R ^ m)⁻¹) *
        ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹ := by
  intro D
  have hD : 0 ≤ D := by exact smooth_deriv_mass_nonneg f _
  refine
    shifted_lattice_tail_le_pos _ v m hR
      (mul_nonneg (mul_nonneg hB hD) (inv_nonneg.mpr (pow_nonneg hs.le _))) fun k hk ↦ ?_
  let ξ := s * ((k : ℝ) - v)
  have hξ : 0 < |ξ| := by
    dsimp only [ξ]
    rw [abs_mul, abs_of_pos hs]
    exact mul_pos hs (hR.trans_le hk)
  have h := schwartz_fourier_deriv_le f (m + 2) ξ
  have hdec : ‖(FourierTransform.fourier f : ℝ → ℂ) ξ‖ ≤ D * (|ξ| ^ (m + 2))⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hξ _)).mpr
    have hc : 0 < (2 * Real.pi) ^ (m + 2) := pow_pos (mul_pos zero_lt_two Real.pi_pos) _
    dsimp only [D]
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hc).mpr
    simpa only [mul_pow, mul_comm, mul_left_comm, mul_assoc] using h
  rw [norm_mul]
  refine (mul_le_mul (hz k) hdec (norm_nonneg _) hB).trans_eq ?_
  dsimp only [ξ]
  rw [abs_mul, abs_of_pos hs, mul_pow, mul_inv_rev]
  ring

/-- The first-Poisson radius factor retains the classical factor two
for radii at least one and accounts for shorter radii explicitly. -/
noncomputable def poissonFirstRadiusFactor (R : ℝ) : ℝ :=
  max 2 (1 + (R ^ 2)⁻¹)

/-- At radii at least one the short-radius correction is bounded by two. -/
theorem poissonFirstRadiusFactor_eq_two {R : ℝ} (hR : 1 ≤ R) : poissonFirstRadiusFactor R = 2 := by
  have hp : 1 ≤ R ^ 2 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hR 2
  have hi : (R ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  exact max_eq_left (by linarith only [hi])

/-- Bound the first-Poisson lattice factor by a constant and one inverse square,
so the two contributions can be estimated separately after scaling. -/
theorem poissonFirstRadiusFactor_le (R : ℝ) : poissonFirstRadiusFactor R ≤ 2 + (R ^ 2)⁻¹ := by
  refine max_le (le_add_of_nonneg_right (inv_nonneg.mpr (sq_nonneg R))) ?_
  exact add_le_add_left (by norm_num only : (1 : ℝ) ≤ 2) _

/-- Truncate the dual expansion of a modulated gcd-weight sum in a window
centered at qη. The remainder is bounded by the shifted Fourier tail. -/
theorem shifted_gcd_poisson_truncation_le {q : ℕ} [NeZero q] (U : Finset ℤ) (f ψ : SchwartzMap ℝ ℂ)
    (c : ℤ) (η : ℝ) (hf : ∀ n : ℤ, n ∉ U → f n = 0)
    (hmod : ∀ x : ℝ, f x = Complex.exp ((2 * Real.pi * x * η : ℝ) * Complex.I) * ψ x) (m : ℕ)
    {R : ℝ} (hR : 0 < R) :
    let v := (q : ℝ) * η
    let g (k : ℤ) :=
      (((q : ℝ)⁻¹ : ℝ) • (FourierTransform.fourier f : ℝ → ℂ) ((k : ℝ) / q)) *
        gcdFourierCoefficient q k *
        ZMod.stdAddChar (-((k : ZMod q) * (c : ZMod q)))
    let D := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) ψ x‖
    ‖(∑ n ∈ U, (Int.gcd (q : ℤ) (n + c) : ℂ) * f n) - (∑ k ∈ shiftedFrequencyBlock v R, g k)‖ ≤
      poissonFirstRadiusFactor R * ((q.divisors.card : ℝ) * D * (((q : ℝ)⁻¹) ^ (m + 2))⁻¹) *
        (R ^ m)⁻¹ *
        ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹ := by
  intro v g D
  rw [shifted_gcd_sum_poisson_dual U f c hf]
  change ‖(∑' k, g k) - (∑ k ∈ shiftedFrequencyBlock v R, g k)‖ ≤ _
  rw [tsum_sub_frequency_block g (summable_shifted_gcd_dual f c)]
  simp only [mem_shiftedFrequencyBlock, ← not_le, ite_not]
  let z (k : ℤ) :=
    Complex.ofReal ((q : ℝ)⁻¹) * gcdFourierCoefficient q k *
      ZMod.stdAddChar (-((k : ZMod q) * (c : ZMod q)))
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hZ (k : ℤ) : ‖z k‖ ≤ (q.divisors.card : ℝ) := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hq.le),
      ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
    have h :=
      mul_le_mul_of_nonneg_left (norm_gcdFourierCoefficient_le_divisors (q := q) k)
        (inv_nonneg.mpr hq.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul] at h
  have he (k : ℤ) :
    g k = z k * (FourierTransform.fourier ψ : ℝ → ℂ) ((q : ℝ)⁻¹ * ((k : ℝ) - v)) := by
    have harg : (k : ℝ) / q - η = (q : ℝ)⁻¹ * ((k : ℝ) - v) := by
      dsimp only [v]
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul, div_eq_inv_mul]
    have hF := fourier_mul_linear_phase (ψ : ℝ → ℂ) η ((k : ℝ) / q)
    rw [← show (f : ℝ → ℂ) = _ from funext hmod, harg] at hF
    change
      ((q : ℝ)⁻¹ : ℝ) • (FourierTransform.fourier (f : ℝ → ℂ) ((k : ℝ) / q)) *
          gcdFourierCoefficient q k *
          ZMod.stdAddChar (-((k : ZMod q) * (c : ZMod q))) =
        z k * FourierTransform.fourier (ψ : ℝ → ℂ) ((q : ℝ)⁻¹ * ((k : ℝ) - v))
    rw [hF]
    simp only [z, Complex.real_smul]
    ring
  simp only [he]
  have htail := shifted_fourier_tail_le_pos ψ z v m (inv_pos.mpr hq) hR (Nat.cast_nonneg _) hZ
  refine htail.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · refine
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)
        (inv_nonneg.mpr (pow_nonneg hR.le _))
    exact
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (smooth_deriv_mass_nonneg ψ _))
        (inv_nonneg.mpr (pow_nonneg (inv_nonneg.mpr hq.le) _))
  · exact tsum_nonneg separated_weight_nonneg

/-- Combine a localized nonzero-frequency block with the residue-independent
part and the discarded Poisson tail in the outer residue second moment. -/
theorem product_window_square_with_tail {q M : ℕ} [NeZero q] (V : Finset (ZMod q))
    (U : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) (G : ZMod q → ℂ) (g₀ : ℂ) {ξ R E : ℝ}
    (hR : 2 * R < (q : ℝ)) (hw : ∀ p ∈ U, |((p.1 * p.2 : ℤ) : ℝ) - (q : ℝ) * ξ| ≤ R)
    (h₀ : ∀ p ∈ U, p.1 * p.2 ≠ 0) (hτ : ∀ p ∈ U, (p.1 * p.2).natAbs.divisors.card ≤ M)
    (happrox :
      ∀ a ∈ V,
        ‖G a - (g₀ + ∑ p ∈ U, c p * ZMod.stdAddChar (a * (-((p.1 * p.2 : ℤ) : ZMod q))))‖ ≤ E) :
    (∑ a ∈ V, ‖G a‖ ^ 2) ≤
      3 * ((V.card : ℝ) * (‖g₀‖ ^ 2 + E ^ 2) + (q : ℝ) * (2 * M : ℕ) * ∑ p ∈ U, ‖c p‖ ^ 2) := by
  let S (a : ZMod q) := ∑ p ∈ U, c p * ZMod.stdAddChar (a * (-((p.1 * p.2 : ℤ) : ZMod q)))
  have hp (a : ZMod q) (ha : a ∈ V) : ‖G a‖ ^ 2 ≤ 3 * ((‖g₀‖ ^ 2 + E ^ 2) + ‖S a‖ ^ 2) := by
    have h :=
      (norm_add_le (G a - (g₀ + S a)) (g₀ + S a)).trans
        (add_le_add (happrox a ha) (norm_add_le g₀ (S a)))
    rw [sub_add_cancel] at h
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    nlinarith only [sq_nonneg (E - ‖g₀‖), sq_nonneg (E - ‖S a‖), sq_nonneg (‖g₀‖ - ‖S a‖)]
  calc
    _ ≤ ∑ a ∈ V, 3 * ((‖g₀‖ ^ 2 + E ^ 2) + ‖S a‖ ^ 2) := Finset.sum_le_sum hp
    _ = 3 * ((V.card : ℝ) * (‖g₀‖ ^ 2 + E ^ 2) + ∑ a ∈ V, ‖S a‖ ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        (add_le_add_right (product_window_residue_square_le V U c hR hw h₀ hτ) _) (by norm_num only)

/-- Split the localized Poisson terms according to whether q divides the
dual frequency. The divisible part has no outer-residue phase. -/
theorem product_window_square_of_truncation {q M : ℕ} [NeZero q] (V : Finset (ZMod q))
    (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) (G : ZMod q → ℂ) {ξ R E : ℝ} (hR : 2 * R < (q : ℝ))
    (hw : ∀ p ∈ S, |((p.1 * p.2 : ℤ) : ℝ) - (q : ℝ) * ξ| ≤ R) (h₁ : ∀ p ∈ S, p.1 ≠ 0)
    (hτ : ∀ p ∈ S, ¬(q : ℤ) ∣ p.2 → (p.1 * p.2).natAbs.divisors.card ≤ M)
    (happrox :
      ∀ a ∈ V, ‖G a - ∑ p ∈ S, c p * ZMod.stdAddChar (a * (-((p.1 * p.2 : ℤ) : ZMod q)))‖ ≤ E) :
    let U := S.filter (fun p ↦ ¬(q : ℤ) ∣ p.2)
    let g₀ := ∑ p ∈ S with (q : ℤ) ∣ p.2, c p
    (∑ a ∈ V, ‖G a‖ ^ 2) ≤
      3 * ((V.card : ℝ) * (‖g₀‖ ^ 2 + E ^ 2) + (q : ℝ) * (2 * M : ℕ) * ∑ p ∈ U, ‖c p‖ ^ 2) := by
  intro U g₀
  refine
    product_window_square_with_tail V U c G g₀ hR (fun p hp ↦ hw p (Finset.mem_filter.mp hp).1) ?_
      ?_ ?_
  · intro p hp
    obtain ⟨hpS, hnd⟩ := Finset.mem_filter.mp hp
    exact mul_ne_zero (h₁ p hpS) (fun h ↦ hnd (h ▸ dvd_zero _))
  · intro p hp
    obtain ⟨hpS, hnd⟩ := Finset.mem_filter.mp hp
    exact hτ p hpS hnd
  · intro a ha
    have he :
      (∑ p ∈ S, c p * ZMod.stdAddChar (a * (-((p.1 * p.2 : ℤ) : ZMod q)))) =
        g₀ + ∑ p ∈ U, c p * ZMod.stdAddChar (a * (-((p.1 * p.2 : ℤ) : ZMod q))) := by
      rw [← Finset.sum_filter_add_sum_filter_not (p := fun p : ℤ × ℤ ↦ (q : ℤ) ∣ p.2)]
      refine congrArg (· + _) (Finset.sum_congr rfl fun p hp ↦ ?_)
      have hzero : (p.2 : ZMod q) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Finset.mem_filter.mp hp).2
      simp only [Int.cast_mul, hzero, mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one]
    rw [← he]
    exact happrox a ha

/-- A shifted Poisson window for a nonzero affine slope localizes the
integer product to the corresponding common Fourier window. -/
theorem affine_shifted_window_le {m k : ℤ} (hm : m ≠ 0) {ξ R M : ℝ} (hM : |(m : ℝ)| ≤ M)
    (hk : k ∈ shiftedFrequencyBlock (ξ / (m : ℝ)) R) : |((m * k : ℤ) : ℝ) - ξ| ≤ M * R := by
  have hs : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have he : ((m * k : ℤ) : ℝ) - ξ = (m : ℝ) * ((k : ℝ) - ξ / (m : ℝ)) := by
    rw [Int.cast_mul, mul_sub, mul_div_cancel₀ _ hs]
  rw [he, abs_mul]
  exact mul_le_mul hM (mem_shiftedFrequencyBlock.mp hk).le (abs_nonneg _) ((abs_nonneg _).trans hM)

/-- The finite set of affine slope and dual frequency pairs retained by the
shifted windows at a given Fourier frequency. -/
noncomputable def affinePoissonWindow (U : Finset ℤ) (ξ R : ℝ) : Finset (ℤ × ℤ) :=
  U.biUnion fun m ↦ (shiftedFrequencyBlock (ξ / (m : ℝ)) R).image (Prod.mk m)

/-- Membership specifies the affine slope and its shifted dual window. -/
theorem mem_affinePoissonWindow {U : Finset ℤ} {ξ R : ℝ} {p : ℤ × ℤ} :
    p ∈ affinePoissonWindow U ξ R ↔ p.1 ∈ U ∧ p.2 ∈ shiftedFrequencyBlock (ξ / (p.1 : ℝ)) R := by
  constructor
  · intro h
    obtain ⟨m, hm, hmem⟩ := Finset.mem_biUnion.mp h
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hmem
    subst p
    exact ⟨hm, hk⟩
  · intro h
    exact Finset.mem_biUnion.mpr ⟨p.1, h.1, Finset.mem_image.mpr ⟨p.2, h.2, rfl⟩⟩

/-- Flatten the nested shifted Poisson windows without introducing
multiplicity from the indexing change. -/
theorem sum_affinePoissonWindow {α : Type*} [AddCommMonoid α] (U : Finset ℤ) (ξ R : ℝ)
    (c : ℤ × ℤ → α) :
    (∑ p ∈ affinePoissonWindow U ξ R, c p) =
      ∑ m ∈ U, ∑ k ∈ shiftedFrequencyBlock (ξ / (m : ℝ)) R, c (m, k) := by
  unfold affinePoissonWindow
  rw [Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h)
  · intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hq
    exact hab (congrArg Prod.fst (hk.trans hj.symm))

/-- A window of diameter less than a positive modulus contains at most one
multiple of that modulus for each slope. -/
theorem affine_divisible_window_card_le {q : ℕ} [NeZero q] (U : Finset ℤ) (ξ : ℝ) {R : ℝ}
    (hR : 2 * R ≤ (q : ℝ)) :
    ((affinePoissonWindow U ξ R).filter (fun p ↦ (q : ℤ) ∣ p.2)).card ≤ U.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · exact fun p hp ↦ mem_affinePoissonWindow.mp (Finset.mem_filter.mp hp).1 |>.1
  · intro p hp r hr he
    have hp' := Finset.mem_filter.mp hp
    have hr' := Finset.mem_filter.mp hr
    have hpk := mem_shiftedFrequencyBlock.mp (mem_affinePoissonWindow.mp hp'.1).2
    have hrk := mem_shiftedFrequencyBlock.mp (mem_affinePoissonWindow.mp hr'.1).2
    rw [← he] at hrk
    have hd : |(p.2 : ℝ) - (r.2 : ℝ)| < (q : ℝ) := by
      have hsub :
        (p.2 : ℝ) - (r.2 : ℝ) = ((p.2 : ℝ) - ξ / (p.1 : ℝ)) - ((r.2 : ℝ) - ξ / (p.1 : ℝ)) := by ring
      rw [hsub]
      exact
        ((abs_sub _ _).trans_lt (add_lt_add hpk hrk)).trans_le
          (by
            rw [← two_mul]; exact hR)
    refine Prod.ext he ?_
    by_contra hne
    obtain ⟨k, hk⟩ := dvd_sub hp'.2 hr'.2
    have hk₀ : k ≠ 0 := by
      intro hz
      exact hne (sub_eq_zero.mp (by rw [hk, hz, mul_zero]))
    have hk₁ : (1 : ℤ) ≤ |k| := Int.add_one_le_iff.mpr (abs_pos.mpr hk₀)
    have hreal : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk₁
    have hcast : (p.2 : ℝ) - (r.2 : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
    rw [hcast, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)] at hd
    exact
      (not_lt_of_ge
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hreal (Nat.cast_nonneg q)))
        hd

/-- The divisible-frequency main term loses at most the number of slopes in
a narrow Poisson window, by the uniqueness of its multiple on each slope. -/
theorem affine_divisible_window_square_le {q : ℕ} [NeZero q] (U : Finset ℤ) (ξ : ℝ) {R : ℝ}
    (hR : 2 * R ≤ (q : ℝ)) (g : ℤ × ℤ → ℂ) :
    ‖∑ p ∈ affinePoissonWindow U ξ R with (q : ℤ) ∣ p.2, g p‖ ^ 2 ≤
      (U.card : ℝ) * ∑ p ∈ affinePoissonWindow U ξ R with (q : ℤ) ∣ p.2, ‖g p‖ ^ 2 := by
  refine
    ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
          (sq_sum_le_card_mul_sum_sq (f := fun p ↦ ‖g p‖))).trans
      ?_
  exact
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (affine_divisible_window_card_le U ξ hR))
      (Finset.sum_nonneg fun p _ ↦ sq_nonneg ‖g p‖)

/-- Apply complete-residue orthogonality to nested shifted affine Poisson windows,
retaining the divisible-frequency contribution and the pointwise truncation error. -/
theorem affine_poisson_window_square_le {q T : ℕ} [NeZero q] (V : Finset (ZMod q)) (U : Finset ℤ)
    (c : ℤ × ℤ → ℂ) (G : ZMod q → ℂ) {ξ R M E : ℝ} (hwidth : 2 * (M * R) < (q : ℝ))
    (hM : ∀ m ∈ U, |(m : ℝ)| ≤ M) (hm : ∀ m ∈ U, m ≠ 0)
    (hτ :
      ∀ p ∈ affinePoissonWindow U ((q : ℝ) * ξ) R,
        ¬(q : ℤ) ∣ p.2 → (p.1 * p.2).natAbs.divisors.card ≤ T)
    (happrox :
      ∀ a ∈ V,
        ‖G a -
              ∑ m ∈ U,
                ∑ k ∈ shiftedFrequencyBlock (((q : ℝ) * ξ) / (m : ℝ)) R,
                  c (m, k) * ZMod.stdAddChar (a * (-((m * k : ℤ) : ZMod q)))‖ ≤
          E) :
    let S := affinePoissonWindow U ((q : ℝ) * ξ) R
    let g₀ := ∑ p ∈ S with (q : ℤ) ∣ p.2, c p
    (∑ a ∈ V, ‖G a‖ ^ 2) ≤
      3 *
        ((V.card : ℝ) * (‖g₀‖ ^ 2 + E ^ 2) +
          (q : ℝ) * (2 * T : ℕ) * ∑ p ∈ S with ¬(q : ℤ) ∣ p.2, ‖c p‖ ^ 2) := by
  intro S g₀
  refine product_window_square_of_truncation V S c G (ξ := ξ) hwidth ?_ ?_ hτ ?_
  · intro p hp
    obtain ⟨hmem, hk⟩ := mem_affinePoissonWindow.mp hp
    exact affine_shifted_window_le (hm p.1 hmem) (hM p.1 hmem) hk
  · intro p hp
    exact hm p.1 (mem_affinePoissonWindow.mp hp).1
  · intro a ha
    rw [sum_affinePoissonWindow]
    exact happrox a ha

/-- Sum the localized gcd Poisson expansions over slopes and additional shifts.
The coefficients of the outer residue phases are independent of that residue. -/
theorem affine_poisson_window_approx {ι : Type*} {q : ℕ} [NeZero q] (U S : Finset ℤ) (V : Finset ι)
    (d : ι → ℤ) (w : ℤ → ι → ℂ) (f ψ : ℤ → SchwartzMap ℝ ℂ) (ξ : ℝ) (m : ℕ) {R : ℝ} (hR : 0 < R)
    (hf : ∀ j ∈ U, ∀ n : ℤ, n ∉ S → f j n = 0)
    (hmod :
      ∀ j ∈ U,
        ∀ x : ℝ, f j x = Complex.exp ((2 * Real.pi * x * (ξ / (j : ℝ)) : ℝ) * Complex.I) * ψ j x) :
    let Z (j k : ℤ) :=
      (((q : ℝ)⁻¹ : ℝ) • (FourierTransform.fourier (f j) : ℝ → ℂ) ((k : ℝ) / q)) *
        gcdFourierCoefficient q k
    let C (j k : ℤ) := Z j k * ∑ b ∈ V, w j b * ZMod.stdAddChar (-((k : ZMod q) * (d b : ZMod q)))
    let D (j : ℤ) := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) (ψ j) x‖
    let E (j : ℤ) :=
      poissonFirstRadiusFactor R * ((q.divisors.card : ℝ) * D j * (((q : ℝ)⁻¹) ^ (m + 2))⁻¹) *
        (R ^ m)⁻¹ *
        ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹
    ∀ a : ℤ,
      ‖(∑ j ∈ U, ∑ b ∈ V, w j b * ∑ n ∈ S, (Int.gcd (q : ℤ) (n + (a * j + d b)) : ℂ) * f j n) -
            (∑ j ∈ U,
              ∑ k ∈ shiftedFrequencyBlock (((q : ℝ) * ξ) / (j : ℝ)) R,
                C j k * ZMod.stdAddChar ((a : ZMod q) * (-((j * k : ℤ) : ZMod q))))‖ ≤
        ∑ j ∈ U, ∑ b ∈ V, ‖w j b‖ * E j := by
  intro Z C D E a
  let K (j : ℤ) := shiftedFrequencyBlock (((q : ℝ) * ξ) / (j : ℝ)) R
  let P (j : ℤ) (b : ι) := ∑ n ∈ S, (Int.gcd (q : ℤ) (n + (a * j + d b)) : ℂ) * f j n
  let Q (j : ℤ) (b : ι) :=
    ∑ k ∈ K j, Z j k * ZMod.stdAddChar (-((k : ZMod q) * ((a * j + d b : ℤ) : ZMod q)))
  have ht (j : ℤ) (hj : j ∈ U) (b : ι) : ‖P j b - Q j b‖ ≤ E j := by
    have h :=
      shifted_gcd_poisson_truncation_le (q := q) S (f j) (ψ j) (a * j + d b) (ξ / (j : ℝ)) (hf j hj)
        (hmod j hj) m hR
    dsimp only at h
    rw [← mul_div_assoc] at h
    exact h
  have he (j : ℤ) :
    (∑ b ∈ V, w j b * Q j b) =
      ∑ k ∈ K j, C j k * ZMod.stdAddChar ((a : ZMod q) * (-((j * k : ℤ) : ZMod q))) := by
    simp only [Q, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [C]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hh := affine_dual_phase_factor (q := q) a (d b) j 1 k
    simp only [mul_one, Int.cast_mul, mul_comm (j : ZMod q)] at hh ⊢
    rw [hh]
    ring
  change ‖(∑ j ∈ U, ∑ b ∈ V, w j b * P j b) - (∑ j ∈ U, ∑ k ∈ K j, C j k * _)‖ ≤ _
  simp only [← he, ← Finset.sum_sub_distrib, ← mul_sub]
  exact
    (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j hj ↦
        (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun b _ ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (ht j hj b) (norm_nonneg _)))

/-- The Fourier transform of a finite weighted affine sum factors into
the transforms of the input functions and a modulated integer translation sum.
The latter is the input to the shifted gcd Poisson formula. -/
theorem fourier_weighted_affine_sum {ι : Type*} (q : ℕ) (U S : Finset ℤ) (V : Finset ι)
    (d ℓ : ι → ℤ) (F : ι → SchwartzMap ℝ ℂ) (ψ : ℤ → ℂ) (a : ℤ) (ξ : ℝ) (hU : ∀ j ∈ U, j ≠ 0)
    (hℓ : ∀ b ∈ V, ℓ b ≠ 0) :
    let G (x : ℝ) :=
      ∑ j ∈ U,
        ∑ b ∈ V,
          ∑ n ∈ S,
            ((Int.gcd (q : ℤ) (n + (a * j + d b)) : ℂ) * ψ n) *
              F b (((j : ℝ) * x + (n : ℝ)) / (ℓ b : ℝ))
    let w (j : ℤ) (b : ι) :=
      (|((j : ℝ) / (ℓ b : ℝ))|⁻¹ : ℝ) •
        (FourierTransform.fourier (F b) : ℝ → ℂ) (ξ / ((j : ℝ) / (ℓ b : ℝ)))
    FourierTransform.fourier G ξ =
      ∑ j ∈ U,
        ∑ b ∈ V,
          w j b *
            ∑ n ∈ S,
              (Int.gcd (q : ℤ) (n + (a * j + d b)) : ℂ) *
                (Complex.exp ((2 * Real.pi * (n : ℝ) * (ξ / (j : ℝ)) : ℝ) * Complex.I) * ψ n) := by
  intro G w
  let c (j : ℤ) (b : ι) (n : ℤ) := (Int.gcd (q : ℤ) (n + (a * j + d b)) : ℂ) * ψ n
  let g (j : ℤ) (b : ι) (n : ℤ) (x : ℝ) := F b (((j : ℝ) * x + (n : ℝ)) / (ℓ b : ℝ))
  have hI (j : ℤ) (hj : j ∈ U) (b : ι) (hb : b ∈ V) (n : ℤ) :
    MeasureTheory.Integrable (g j b n) := by
    have h₀ : (j : ℝ) / (ℓ b : ℝ) ≠ 0 :=
      div_ne_zero (Int.cast_ne_zero.mpr (hU j hj)) (Int.cast_ne_zero.mpr (hℓ b hb))
    let A := affineSchwartz (F b) h₀ ((n : ℝ) / (ℓ b : ℝ))
    have he (x : ℝ) : g j b n x = A x := by
      rw [show A x = F b (((j : ℝ) / (ℓ b : ℝ)) * x + (n : ℝ) / (ℓ b : ℝ)) from
          affineSchwartz_apply _ h₀ _ _]
      apply congrArg (F b : ℝ → ℂ)
      ring
    exact A.integrable.congr (Filter.Eventually.of_forall fun x ↦ (he x).symm)
  have hInner (j : ℤ) (hj : j ∈ U) (b : ι) (hb : b ∈ V) :
    MeasureTheory.Integrable (fun x ↦ ∑ n ∈ S, c j b n * g j b n x) :=
    MeasureTheory.integrable_finsetSum S (fun n _ ↦ (hI j hj b hb n).const_mul _)
  have hOuter (j : ℤ) (hj : j ∈ U) :
    MeasureTheory.Integrable (fun x ↦ ∑ b ∈ V, ∑ n ∈ S, c j b n * g j b n x) :=
    MeasureTheory.integrable_finsetSum V (hInner j hj)
  change FourierTransform.fourier (fun x ↦ ∑ j ∈ U, ∑ b ∈ V, ∑ n ∈ S, c j b n * g j b n x) ξ = _
  have hG :
    (fun x ↦ ∑ j ∈ U, ∑ b ∈ V, ∑ n ∈ S, c j b n * g j b n x) = fun x ↦
      ∑ j ∈ U, (1 : ℂ) * ∑ b ∈ V, ∑ n ∈ S, c j b n * g j b n x := by
    simp only [one_mul]
  rw [hG, fourier_finset_linear U (fun _ ↦ 1) _ hOuter]
  simp only [one_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have he :
    (fun x ↦ ∑ b ∈ V, ∑ n ∈ S, c j b n * g j b n x) = fun x ↦
      ∑ b ∈ V, (1 : ℂ) * ∑ n ∈ S, c j b n * g j b n x := by
    simp only [one_mul]
  rw [he, fourier_finset_linear V (fun _ ↦ 1) _ (hInner j hj)]
  simp only [one_mul]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [fourier_finset_linear S (c j b) (g j b) (fun n _ ↦ hI j hj b hb n), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hj₀ : (j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hU j hj)
  have hℓ₀ : (ℓ b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hℓ b hb)
  have hg : g j b n = fun x ↦ F b (((j : ℝ) / (ℓ b : ℝ)) * x + (n : ℝ) / (ℓ b : ℝ)) := by
    funext x
    apply congrArg (F b : ℝ → ℂ)
    ring
  have hp : ((n : ℝ) / (ℓ b : ℝ)) * (ξ / ((j : ℝ) / (ℓ b : ℝ))) = (n : ℝ) * (ξ / (j : ℝ)) := by
    rw [div_div_eq_mul_div]
    calc
      _ = (n : ℝ) * (ξ / (j : ℝ)) * ((ℓ b : ℝ) * (ℓ b : ℝ)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hℓ₀, mul_one]
  rw [hg, fourier_comp_affine _ (div_ne_zero hj₀ hℓ₀)]
  simp only [c, w, Complex.real_smul, SchwartzMap.fourier_coe]
  have hphase :
    2 * Real.pi * ((n : ℝ) / (ℓ b : ℝ)) * (ξ / ((j : ℝ) / (ℓ b : ℝ))) =
      2 * Real.pi * (n : ℝ) * (ξ / (j : ℝ)) := by
    rw [mul_assoc (2 * Real.pi), hp, ← mul_assoc]
  rw [hphase]
  ring

/-- A closed interval of radius R contains at most 2R/q + 1 integer
representatives of a fixed residue modulo q. Count the progression indices
in an interval of radius R/q. -/
theorem residue_window_card_le {q : ℕ} [NeZero q] (S : Finset ℤ) (d : ZMod q) (v : ℝ) {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ n ∈ S, (n : ZMod q) = d ∧ |(n : ℝ) - v| ≤ R) :
    (S.card : ℝ) ≤ 2 * (R / (q : ℝ)) + 1 := by
  let z : ℤ := d.val
  let k (n : ℤ) := (n - z) / (q : ℤ)
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have he (n : ℤ) (hn : n ∈ S) : (q : ℤ) * k n = n - z := by
    have hz : (z : ZMod q) = d := by simp only [z, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact
      Int.mul_ediv_cancel'
        ((ZMod.intCast_eq_intCast_iff_dvd_sub z n q).mp (hz.trans (h n hn).1.symm))
  have hinj : Set.InjOn k S := by
    intro n hn m hm hh
    have heq := congrArg ((q : ℤ) * ·) hh
    rw [he n hn, he m hm] at heq
    exact sub_left_injective heq
  let a := (v - (z : ℝ)) / (q : ℝ)
  let r := R / (q : ℝ)
  have hsub : S.image k ⊆ Finset.Icc ⌈a - r⌉ ⌊a + r⌋ := by
    intro j hj
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
    have hk : (k n : ℝ) = ((n : ℝ) - (z : ℝ)) / (q : ℝ) := by
      apply (eq_div_iff hq.ne').mpr
      rw [mul_comm]
      exact_mod_cast he n hn
    have hdiff : (k n : ℝ) - a = ((n : ℝ) - v) / (q : ℝ) := by
      dsimp only [a]
      rw [hk, ← sub_div]
      congr 1
      abel
    have ha : |(k n : ℝ) - a| ≤ r := by
      rw [hdiff, abs_div, abs_of_pos hq]
      exact div_le_div_of_nonneg_right (h n hn).2 hq.le
    have ha' := abs_le.mp ha
    exact
      Finset.mem_Icc.mpr
        ⟨Int.ceil_le.mpr (by linarith only [ha'.1]), Int.le_floor.mpr (by linarith only [ha'.2])⟩
  rw [← Finset.card_image_of_injOn hinj]
  exact
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (int_closed_window_card_le a (div_nonneg hR hq.le))

/-- Count pairs in one product residue without assuming the product interval
fits in a single period. For each distinct product there are at most twice
as many signed factorizations as positive divisors of its magnitude. -/
theorem product_residue_window_card_le {q T : ℕ} [NeZero q] (U : Finset (ℤ × ℤ)) (d : ZMod q)
    (v : ℝ) {R : ℝ} (hR : 0 ≤ R) (h : ∀ p ∈ U, |((p.1 * p.2 : ℤ) : ℝ) - v| ≤ R)
    (h₀ : ∀ p ∈ U, p.1 * p.2 ≠ 0) (hτ : ∀ p ∈ U, (p.1 * p.2).natAbs.divisors.card ≤ T) :
    (U.filter (fun p ↦ -((p.1 * p.2 : ℤ) : ZMod q) = d)).card ≤
      ⌊2 * (R / (q : ℝ)) + 1⌋₊ * (2 * T) := by
  let V := U.filter (fun p ↦ -((p.1 * p.2 : ℤ) : ZMod q) = d)
  let f (p : ℤ × ℤ) := p.1 * p.2
  let S := V.image f
  have hS : S.card ≤ ⌊2 * (R / (q : ℝ)) + 1⌋₊ := by
    apply
      (Nat.le_floor_iff
          (add_nonneg (mul_nonneg zero_le_two (div_nonneg hR (Nat.cast_nonneg _))) zero_le_one)).mpr
    refine residue_window_card_le S (-d) v hR fun n hn ↦ ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
    exact ⟨neg_eq_iff_eq_neg.mp hd, h p hp⟩
  change V.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := S) (fun _ ↦ Finset.mem_image_of_mem f)]
  calc
    _ ≤ ∑ n ∈ S, 2 * T := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hn
      have hpU := (Finset.mem_filter.mp hp).1
      have hn₀ : n ≠ 0 := he ▸ h₀ p hpU
      have hnτ : n.natAbs.divisors.card ≤ T := he ▸ hτ p hpU
      exact (signed_product_fiber_card_le V hn₀).trans (Nat.mul_le_mul_left 2 hnτ)
    _ = S.card * (2 * T) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hS

/-- Orthogonality bounds the nonzero-product energy for a window of any
nonnegative radius, with an explicit factor for the number of periods. -/
theorem product_window_residue_square_wide {q T : ℕ} [NeZero q] (V : Finset (ZMod q))
    (U : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) {v R : ℝ} (hR : 0 ≤ R)
    (hw : ∀ p ∈ U, |((p.1 * p.2 : ℤ) : ℝ) - v| ≤ R) (h₀ : ∀ p ∈ U, p.1 * p.2 ≠ 0)
    (hτ : ∀ p ∈ U, (p.1 * p.2).natAbs.divisors.card ≤ T) :
    (∑ a ∈ V, ‖∑ p ∈ U, c p * ZMod.stdAddChar (a * (-((p.1 * p.2 : ℤ) : ZMod q)))‖ ^ 2) ≤
      (q : ℝ) * (⌊2 * (R / (q : ℝ)) + 1⌋₊ * (2 * T) : ℕ) * ∑ p ∈ U, ‖c p‖ ^ 2 :=
  residue_square_le_of_multiplicity V U (fun p ↦ -((p.1 * p.2 : ℤ) : ZMod q)) c _
    (fun d ↦ product_residue_window_card_le U d v hR hw h₀ hτ)

/-- The divisible dual-frequency block has at most the number of slopes
times the number of multiples of q that can occur on each slope. -/
theorem divisible_window_card_wide {q : ℕ} [NeZero q] (U : Finset ℤ) (ξ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ((affinePoissonWindow U ξ R).filter (fun p ↦ (q : ℤ) ∣ p.2)).card ≤
      U.card * ⌊2 * (R / (q : ℝ)) + 1⌋₊ := by
  let V := (affinePoissonWindow U ξ R).filter (fun p ↦ (q : ℤ) ∣ p.2)
  have hm (p : ℤ × ℤ) (hp : p ∈ V) : p.1 ∈ U :=
    (mem_affinePoissonWindow.mp (Finset.mem_filter.mp hp).1).1
  change V.card ≤ _
  have hsum : (∑ _ ∈ U, ⌊2 * (R / (q : ℝ)) + 1⌋₊) = U.card * ⌊2 * (R / (q : ℝ)) + 1⌋₊ := by
    rw [Finset.sum_const, smul_eq_mul]
  rw [Finset.card_eq_sum_card_fiberwise hm, ← hsum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let S := (shiftedFrequencyBlock (ξ / (j : ℝ)) R).filter (fun k ↦ (q : ℤ) ∣ k)
  have hs : (V.filter (fun p ↦ p.1 = j)).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro p hp
      obtain ⟨hp, h⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨h ▸ (mem_affinePoissonWindow.mp hp).2, hd⟩
    · intro p hp p' hp' h
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp').2.symm) h
  refine
    hs.trans
      ((Nat.le_floor_iff
            (add_nonneg (mul_nonneg zero_le_two (div_nonneg hR (Nat.cast_nonneg _)))
              zero_le_one)).mpr
        ?_)
  refine residue_window_card_le S (0 : ZMod q) (ξ / (j : ℝ)) hR fun k hk ↦ ?_
  obtain ⟨hk, hd⟩ := Finset.mem_filter.mp hk
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd, (mem_shiftedFrequencyBlock.mp hk).le⟩

/-- Bound the divisible-frequency contribution in a window of any
nonnegative radius, keeping the cost of the extra multiples on each slope. -/
theorem divisible_window_square_wide {q : ℕ} [NeZero q] (U : Finset ℤ) (ξ : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (g : ℤ × ℤ → ℂ) :
    ‖∑ p ∈ affinePoissonWindow U ξ R with (q : ℤ) ∣ p.2, g p‖ ^ 2 ≤
      ((U.card * ⌊2 * (R / (q : ℝ)) + 1⌋₊ : ℕ) : ℝ) *
        ∑ p ∈ affinePoissonWindow U ξ R with (q : ℤ) ∣ p.2, ‖g p‖ ^ 2 := by
  let S := (affinePoissonWindow U ξ R).filter (fun p ↦ (q : ℤ) ∣ p.2)
  have hs :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S g) 2).trans
      (sq_sum_le_card_mul_sum_sq (s := S) (f := fun p ↦ ‖g p‖))
  exact
    hs.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (divisible_window_card_wide (q := q) U ξ hR))
        (Finset.sum_nonneg fun p _ ↦ sq_nonneg ‖g p‖))

/-- Split the full first-Poisson energy in a wide window into divisible
frequencies, nondivisible frequencies, and the truncation remainder. -/
theorem affine_poisson_window_square_wide {q T : ℕ} [NeZero q] (A : Finset (ZMod q)) (U : Finset ℤ)
    (c : ℤ × ℤ → ℂ) (G : ZMod q → ℂ) {ξ R M E : ℝ} (hR : 0 ≤ R) (hM₀ : 0 ≤ M)
    (hM : ∀ j ∈ U, |(j : ℝ)| ≤ M) (hU : ∀ j ∈ U, j ≠ 0)
    (hτ :
      ∀ p ∈ affinePoissonWindow U ((q : ℝ) * ξ) R,
        ¬(q : ℤ) ∣ p.2 → (p.1 * p.2).natAbs.divisors.card ≤ T) :
    let W := affinePoissonWindow U ((q : ℝ) * ξ) R
    let D := W.filter (fun p ↦ (q : ℤ) ∣ p.2)
    let N := W.filter (fun p ↦ ¬(q : ℤ) ∣ p.2)
    (∀ a ∈ A, ‖G a - ∑ p ∈ W, c p * ZMod.stdAddChar (a * (-((p.1 * p.2 : ℤ) : ZMod q)))‖ ≤ E) →
      (∑ a ∈ A, ‖G a‖ ^ 2) ≤
        3 *
          ((A.card : ℝ) *
              (((U.card * ⌊2 * (R / (q : ℝ)) + 1⌋₊ : ℕ) : ℝ) * (∑ p ∈ D, ‖c p‖ ^ 2) + E ^ 2) +
            (q : ℝ) * (⌊2 * ((M * R) / (q : ℝ)) + 1⌋₊ * (2 * T) : ℕ) * ∑ p ∈ N, ‖c p‖ ^ 2) := by
  intro W D N h
  let g := ∑ p ∈ D, c p
  let S (a : ZMod q) := ∑ p ∈ N, c p * ZMod.stdAddChar (a * (-((p.1 * p.2 : ℤ) : ZMod q)))
  have he (a : ZMod q) :
    (∑ p ∈ W, c p * ZMod.stdAddChar (a * (-((p.1 * p.2 : ℤ) : ZMod q)))) = g + S a := by
    rw [← Finset.sum_filter_add_sum_filter_not (p := fun p : ℤ × ℤ ↦ (q : ℤ) ∣ p.2)]
    refine congrArg (· + S a) (Finset.sum_congr rfl fun p hp ↦ ?_)
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Finset.mem_filter.mp hp).2
    simp only [Int.cast_mul, hz, mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one]
  have hp (a : ZMod q) (ha : a ∈ A) : ‖G a‖ ^ 2 ≤ 3 * ((‖g‖ ^ 2 + E ^ 2) + ‖S a‖ ^ 2) := by
    have hh := h a ha
    rw [he a] at hh
    have ht := (norm_add_le (G a - (g + S a)) (g + S a)).trans (add_le_add hh (norm_add_le g (S a)))
    rw [sub_add_cancel] at ht
    exact
      (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
        (by nlinarith only [sq_nonneg (E - ‖g‖), sq_nonneg (E - ‖S a‖), sq_nonneg (‖g‖ - ‖S a‖)])
  have hD := divisible_window_square_wide (q := q) U ((q : ℝ) * ξ) hR c
  have hN :=
    product_window_residue_square_wide A N c (v := (q : ℝ) * ξ) (mul_nonneg hM₀ hR)
      (fun p hp ↦ by
        obtain ⟨hj, hk⟩ := mem_affinePoissonWindow.mp (Finset.mem_filter.mp hp).1
        exact affine_shifted_window_le (hU p.1 hj) (hM p.1 hj) hk)
      (fun p hp ↦ by
        obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hp
        exact
          mul_ne_zero (hU p.1 (mem_affinePoissonWindow.mp hm).1) (fun hz ↦ hd (hz ▸ dvd_zero _)))
      (fun p hp ↦ hτ p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
  calc
    _ ≤ ∑ a ∈ A, 3 * ((‖g‖ ^ 2 + E ^ 2) + ‖S a‖ ^ 2) := Finset.sum_le_sum hp
    _ = 3 * ((A.card : ℝ) * (‖g‖ ^ 2 + E ^ 2) + ∑ a ∈ A, ‖S a‖ ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hD le_rfl) (Nat.cast_nonneg _)) hN)
        (Nat.cast_nonneg (α := ℝ) 3)

/-- Approximate the Fourier transform of the affine sum by its retained
first-Poisson coefficients. This estimate does not use a product-window
multiplicity bound. -/
theorem weighted_affine_fourier_approx {ι : Type*} {q : ℕ} [NeZero q] (U S : Finset ℤ)
    (V : Finset ι) (A : Finset (ZMod q)) (d ℓ : ι → ℤ) (F : ι → SchwartzMap ℝ ℂ)
    (ψ : SchwartzMap ℝ ℂ) (f : ℤ → SchwartzMap ℝ ℂ) (ξ : ℝ) (m : ℕ) {R : ℝ} (hR : 0 < R)
    (hU : ∀ j ∈ U, j ≠ 0) (hℓ : ∀ b ∈ V, ℓ b ≠ 0) (hs : ∀ n : ℤ, n ∉ S → ψ n = 0)
    (hmod :
      ∀ j ∈ U,
        ∀ x : ℝ, f j x = Complex.exp ((2 * Real.pi * x * (ξ / (j : ℝ)) : ℝ) * Complex.I) * ψ x) :
    let G (a : ZMod q) (x : ℝ) :=
      ∑ j ∈ U,
        ∑ b ∈ V,
          ∑ n ∈ S,
            ((Int.gcd (q : ℤ) (n + ((a.val : ℤ) * j + d b)) : ℂ) * ψ n) *
              F b (((j : ℝ) * x + (n : ℝ)) / (ℓ b : ℝ))
    let w (j : ℤ) (b : ι) :=
      (|((j : ℝ) / (ℓ b : ℝ))|⁻¹ : ℝ) •
        (FourierTransform.fourier (F b) : ℝ → ℂ) (ξ / ((j : ℝ) / (ℓ b : ℝ)))
    let C (p : ℤ × ℤ) :=
      ((((q : ℝ)⁻¹ : ℝ) • (FourierTransform.fourier (ψ : ℝ → ℂ) ((p.2 : ℝ) / q - ξ / (p.1 : ℝ)))) *
          gcdFourierCoefficient q p.2) *
        ∑ b ∈ V, w p.1 b * ZMod.stdAddChar (-((p.2 : ZMod q) * (d b : ZMod q)))
    let D := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) ψ x‖
    let E :=
      poissonFirstRadiusFactor R * ((q.divisors.card : ℝ) * D * (((q : ℝ)⁻¹) ^ (m + 2))⁻¹) *
        (R ^ m)⁻¹ *
        ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹
    let e := ∑ j ∈ U, ∑ b ∈ V, ‖w j b‖ * E
    ∀ a ∈ A,
      ‖FourierTransform.fourier (G a) ξ -
            ∑ j ∈ U,
              ∑ k ∈ shiftedFrequencyBlock (((q : ℝ) * ξ) / (j : ℝ)) R,
                C (j, k) * ZMod.stdAddChar (a * (-((j * k : ℤ) : ZMod q)))‖ ≤
        e := by
  intro G w C D E e a _
  have hf (j : ℤ) (hj : j ∈ U) (n : ℤ) (hn : n ∉ S) : f j n = 0 := by
    rw [hmod j hj, hs n hn, mul_zero]
  have hg := fourier_weighted_affine_sum q U S V d ℓ F (fun n ↦ ψ n) (a.val : ℤ) ξ hU hℓ
  change FourierTransform.fourier (G a) ξ = _ at hg
  have hg' :
    FourierTransform.fourier (G a) ξ =
      ∑ j ∈ U,
        ∑ b ∈ V, w j b * ∑ n ∈ S, (Int.gcd (q : ℤ) (n + ((a.val : ℤ) * j + d b)) : ℂ) * f j n := by
    refine
      hg.trans
        (Finset.sum_congr rfl fun j hj ↦
          Finset.sum_congr rfl fun b _ ↦ congrArg (w j b * ·) (Finset.sum_congr rfl fun n _ ↦ ?_))
    rw [hmod j hj]
  rw [hg']
  have h := affine_poisson_window_approx (q := q) U S V d w f (fun _ ↦ ψ) ξ m hR hf hmod (a.val : ℤ)
  have hshift (j : ℤ) (hj : j ∈ U) (k : ℤ) :
    FourierTransform.fourier (f j : ℝ → ℂ) ((k : ℝ) / q) =
      FourierTransform.fourier (ψ : ℝ → ℂ) ((k : ℝ) / q - ξ / (j : ℝ)) := by
    rw [show (f j : ℝ → ℂ) = _ from funext (hmod j hj), fourier_mul_linear_phase]
  have hsum :
    (∑ j ∈ U,
        ∑ k ∈ shiftedFrequencyBlock (((q : ℝ) * ξ) / (j : ℝ)) R,
          (((q : ℝ)⁻¹ • FourierTransform.fourier (f j : ℝ → ℂ) ((k : ℝ) / q)) *
              gcdFourierCoefficient q k *
              ∑ b ∈ V, w j b * ZMod.stdAddChar (-((k : ZMod q) * (d b : ZMod q)))) *
            ZMod.stdAddChar (((a.val : ℤ) : ZMod q) * (-((j * k : ℤ) : ZMod q)))) =
      ∑ j ∈ U,
        ∑ k ∈ shiftedFrequencyBlock (((q : ℝ) * ξ) / (j : ℝ)) R,
          C (j, k) * ZMod.stdAddChar (((a.val : ℤ) : ZMod q) * (-((j * k : ℤ) : ZMod q))) := by
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hshift j hj k]
  change
    ‖(∑ j ∈ U,
            ∑ b ∈ V, w j b * ∑ n ∈ S, (Int.gcd (q : ℤ) (n + ((a.val : ℤ) * j + d b)) : ℂ) * f j n) -
          (∑ j ∈ U,
            ∑ k ∈ shiftedFrequencyBlock (((q : ℝ) * ξ) / (j : ℝ)) R,
              (((q : ℝ)⁻¹ • FourierTransform.fourier (f j : ℝ → ℂ) ((k : ℝ) / q)) *
                  gcdFourierCoefficient q k *
                  ∑ b ∈ V, w j b * ZMod.stdAddChar (-((k : ZMod q) * (d b : ZMod q)))) *
                ZMod.stdAddChar (((a.val : ℤ) : ZMod q) * (-((j * k : ℤ) : ZMod q))))‖ ≤
      e at h
  rw [hsum, Int.cast_natCast, ZMod.natCast_zmod_val] at h
  exact h

/-- The outer-residue second moment of the Fourier transform of a weighted
affine sum is bounded by the two parts of its localized Poisson expansion and its tail. -/
theorem weighted_affine_fourier_square_le {ι : Type*} {q T : ℕ} [NeZero q] (U S : Finset ℤ)
    (V : Finset ι) (A : Finset (ZMod q)) (d ℓ : ι → ℤ) (F : ι → SchwartzMap ℝ ℂ)
    (ψ : SchwartzMap ℝ ℂ) (f : ℤ → SchwartzMap ℝ ℂ) (ξ : ℝ) (m : ℕ) {R M : ℝ} (hR : 1 ≤ R)
    (hwidth : 2 * (M * R) < (q : ℝ)) (hM : ∀ j ∈ U, |(j : ℝ)| ≤ M) (hU : ∀ j ∈ U, j ≠ 0)
    (hℓ : ∀ b ∈ V, ℓ b ≠ 0) (hs : ∀ n : ℤ, n ∉ S → ψ n = 0)
    (hmod :
      ∀ j ∈ U,
        ∀ x : ℝ, f j x = Complex.exp ((2 * Real.pi * x * (ξ / (j : ℝ)) : ℝ) * Complex.I) * ψ x)
    (hτ :
      ∀ p ∈ affinePoissonWindow U ((q : ℝ) * ξ) R,
        ¬(q : ℤ) ∣ p.2 → (p.1 * p.2).natAbs.divisors.card ≤ T) :
    let G (a : ZMod q) (x : ℝ) :=
      ∑ j ∈ U,
        ∑ b ∈ V,
          ∑ n ∈ S,
            ((Int.gcd (q : ℤ) (n + ((a.val : ℤ) * j + d b)) : ℂ) * ψ n) *
              F b (((j : ℝ) * x + (n : ℝ)) / (ℓ b : ℝ))
    let w (j : ℤ) (b : ι) :=
      (|((j : ℝ) / (ℓ b : ℝ))|⁻¹ : ℝ) •
        (FourierTransform.fourier (F b) : ℝ → ℂ) (ξ / ((j : ℝ) / (ℓ b : ℝ)))
    let C (p : ℤ × ℤ) :=
      ((((q : ℝ)⁻¹ : ℝ) • (FourierTransform.fourier (ψ : ℝ → ℂ) ((p.2 : ℝ) / q - ξ / (p.1 : ℝ)))) *
          gcdFourierCoefficient q p.2) *
        ∑ b ∈ V, w p.1 b * ZMod.stdAddChar (-((p.2 : ZMod q) * (d b : ZMod q)))
    let D := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) ψ x‖
    let E :=
      (2 * ((q.divisors.card : ℝ) * D * ((q : ℝ)⁻¹ ^ (m + 2))⁻¹) * (R ^ m)⁻¹) *
        ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹
    let e := ∑ j ∈ U, ∑ b ∈ V, ‖w j b‖ * E
    let P := affinePoissonWindow U ((q : ℝ) * ξ) R
    (∑ a ∈ A, ‖FourierTransform.fourier (G a) ξ‖ ^ 2) ≤
      3 *
        ((A.card : ℝ) * ((U.card : ℝ) * (∑ p ∈ P with (q : ℤ) ∣ p.2, ‖C p‖ ^ 2) + e ^ 2) +
          (q : ℝ) * (2 * T : ℕ) * ∑ p ∈ P with ¬(q : ℤ) ∣ p.2, ‖C p‖ ^ 2) := by
  intro G w C D E e P
  have hmain :
    ‖∑ p ∈ P with (q : ℤ) ∣ p.2, C p‖ ^ 2 ≤
      (U.card : ℝ) * ∑ p ∈ P with (q : ℤ) ∣ p.2, ‖C p‖ ^ 2 := by
    obtain rfl | ⟨j, hj⟩ := U.eq_empty_or_nonempty
    · simp only [P, affinePoissonWindow, Finset.biUnion_empty, Finset.filter_empty,
        Finset.sum_empty, Finset.card_empty, Nat.cast_zero, norm_zero, zero_pow two_ne_zero,
        mul_zero, le_refl]
    have hj₁ : (1 : ℤ) ≤ |j| := Int.add_one_le_iff.mpr (abs_pos.mpr (hU j hj))
    have hj₂ : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast hj₁
    have hMR := mul_le_mul_of_nonneg_right (hj₂.trans (hM j hj)) (zero_le_one.trans hR)
    have hR' : 2 * R ≤ (q : ℝ) := by
      rw [one_mul] at hMR
      linarith only [hMR, hwidth]
    exact affine_divisible_window_square_le U ((q : ℝ) * ξ) hR' C
  exact
    (affine_poisson_window_square_le A U C (fun a ↦ FourierTransform.fourier (G a) ξ) (E := e)
          hwidth hM hU hτ
          (by
            simpa only [poissonFirstRadiusFactor_eq_two hR] using
              weighted_affine_fourier_approx U S V A d ℓ F ψ f ξ m (zero_lt_one.trans_le hR) hU hℓ
                hs hmod)).trans
      (mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left hmain _) (Nat.cast_nonneg _))
          _)
        (Nat.cast_nonneg (α := ℝ) 3))

/-- Bound the affine Fourier energy in a wide Poisson window. The two
main blocks retain their separate period multiplicities. -/
theorem weighted_affine_fourier_wide {ι : Type*} {q T : ℕ} [NeZero q] (U S : Finset ℤ)
    (V : Finset ι) (A : Finset (ZMod q)) (d ℓ : ι → ℤ) (F : ι → SchwartzMap ℝ ℂ)
    (ψ : SchwartzMap ℝ ℂ) (f : ℤ → SchwartzMap ℝ ℂ) (ξ : ℝ) (m : ℕ) {R M : ℝ} (hR : 1 ≤ R)
    (hM₀ : 0 ≤ M) (hM : ∀ j ∈ U, |(j : ℝ)| ≤ M) (hU : ∀ j ∈ U, j ≠ 0) (hℓ : ∀ b ∈ V, ℓ b ≠ 0)
    (hs : ∀ n : ℤ, n ∉ S → ψ n = 0)
    (hmod :
      ∀ j ∈ U,
        ∀ x : ℝ, f j x = Complex.exp ((2 * Real.pi * x * (ξ / (j : ℝ)) : ℝ) * Complex.I) * ψ x)
    (hτ :
      ∀ p ∈ affinePoissonWindow U ((q : ℝ) * ξ) R,
        ¬(q : ℤ) ∣ p.2 → (p.1 * p.2).natAbs.divisors.card ≤ T) :
    let G (a : ZMod q) (x : ℝ) :=
      ∑ j ∈ U,
        ∑ b ∈ V,
          ∑ n ∈ S,
            ((Int.gcd (q : ℤ) (n + ((a.val : ℤ) * j + d b)) : ℂ) * ψ n) *
              F b (((j : ℝ) * x + (n : ℝ)) / (ℓ b : ℝ))
    let w (j : ℤ) (b : ι) :=
      (|((j : ℝ) / (ℓ b : ℝ))|⁻¹ : ℝ) •
        (FourierTransform.fourier (F b) : ℝ → ℂ) (ξ / ((j : ℝ) / (ℓ b : ℝ)))
    let C (p : ℤ × ℤ) :=
      ((((q : ℝ)⁻¹ : ℝ) • (FourierTransform.fourier (ψ : ℝ → ℂ) ((p.2 : ℝ) / q - ξ / (p.1 : ℝ)))) *
          gcdFourierCoefficient q p.2) *
        ∑ b ∈ V, w p.1 b * ZMod.stdAddChar (-((p.2 : ZMod q) * (d b : ZMod q)))
    let D := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) ψ x‖
    let E :=
      (2 * ((q.divisors.card : ℝ) * D * ((q : ℝ)⁻¹ ^ (m + 2))⁻¹) * (R ^ m)⁻¹) *
        ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹
    let e := ∑ j ∈ U, ∑ b ∈ V, ‖w j b‖ * E
    let P := affinePoissonWindow U ((q : ℝ) * ξ) R
    let D₀ := (U.card * ⌊2 * (R / (q : ℝ)) + 1⌋₊ : ℕ)
    let N₀ := (⌊2 * ((M * R) / (q : ℝ)) + 1⌋₊ * (2 * T) : ℕ)
    (∑ a ∈ A, ‖FourierTransform.fourier (G a) ξ‖ ^ 2) ≤
      3 *
        ((A.card : ℝ) * ((D₀ : ℝ) * (∑ p ∈ P with (q : ℤ) ∣ p.2, ‖C p‖ ^ 2) + e ^ 2) +
          (q : ℝ) * (N₀ : ℝ) * ∑ p ∈ P with ¬(q : ℤ) ∣ p.2, ‖C p‖ ^ 2) := by
  intro G w C D E e P D₀ N₀
  refine
    affine_poisson_window_square_wide A U C (fun a ↦ FourierTransform.fourier (G a) ξ)
      (zero_le_one.trans hR) hM₀ hM hU hτ ?_
  intro a ha
  rw [sum_affinePoissonWindow]
  simpa only [poissonFirstRadiusFactor_eq_two hR] using
    weighted_affine_fourier_approx U S V A d ℓ F ψ f ξ m (zero_lt_one.trans_le hR) hU hℓ hs hmod a
      ha

/-- An integrable almost-everywhere Fourier majorant bounds the spatial second moment
of a finite family of Schwartz functions by Plancherel. -/
theorem schwartz_moment_le_of_fourier {ι : Type*} (A : Finset ι) (G : ι → SchwartzMap ℝ ℂ)
    (B : ℝ → ℝ) (hB : MeasureTheory.Integrable B)
    (h : ∀ᵐ ξ : ℝ, (∑ a ∈ A, ‖FourierTransform.fourier (G a : ℝ → ℂ) ξ‖ ^ 2) ≤ B ξ) :
    (∑ a ∈ A, ∫ x : ℝ, ‖G a x‖ ^ 2) ≤ ∫ ξ : ℝ, B ξ := by
  have hI (a : ι) (_ : a ∈ A) :
    MeasureTheory.Integrable (fun ξ : ℝ ↦ ‖FourierTransform.fourier (G a : ℝ → ℂ) ξ‖ ^ 2) := by
    rw [← SchwartzMap.fourier_coe]
    exact
      ((FourierTransform.fourier (G a)).memLp 2 two_ne_zero).integrable_norm_pow
        (Nat.succ_ne_zero 1)
  simp only [← SchwartzMap.integral_norm_sq_fourier, SchwartzMap.fourier_coe]
  rw [← MeasureTheory.integral_finsetSum A hI]
  exact MeasureTheory.integral_mono_ae (MeasureTheory.integrable_finsetSum A hI) hB h

/-- The finite weighted affine sum has a Schwartz representative whenever the two
scales on each summand are nonzero. This permits Plancherel on the spatial moment. -/
theorem weighted_affine_sum_is_schwartz {ι : Type*} (q : ℕ) (U S : Finset ℤ) (V : Finset ι)
    (d ℓ : ι → ℤ) (F : ι → SchwartzMap ℝ ℂ) (ψ : ℤ → ℂ) (a : ℤ) (hU : ∀ j ∈ U, j ≠ 0)
    (hℓ : ∀ b ∈ V, ℓ b ≠ 0) :
    ∃ G : SchwartzMap ℝ ℂ,
      ∀ x : ℝ,
        G x =
          ∑ j ∈ U,
            ∑ b ∈ V,
              ∑ n ∈ S,
                ((Int.gcd (q : ℤ) (n + (a * j + d b)) : ℂ) * ψ n) *
                  F b (((j : ℝ) * x + (n : ℝ)) / (ℓ b : ℝ)) := by
  let s (j : U) (b : V) := (j.val : ℝ) / (ℓ b.val : ℝ)
  have hs (j : U) (b : V) : s j b ≠ 0 :=
    div_ne_zero (Int.cast_ne_zero.mpr (hU j.val j.property))
      (Int.cast_ne_zero.mpr (hℓ b.val b.property))
  let c (j : ℤ) (b : ι) (n : ℤ) := (Int.gcd (q : ℤ) (n + (a * j + d b)) : ℂ) * ψ n
  refine
    ⟨∑ j ∈ U.attach,
        ∑ b ∈ V.attach,
          ∑ n ∈ S, c j.val b.val n • affineSchwartz (F b.val) (hs j b) ((n : ℝ) / (ℓ b.val : ℝ)),
      ?_⟩
  intro x
  simp only [sum_apply, smul_apply, smul_eq_mul, affineSchwartz_apply, s, div_mul_eq_mul_div,
    ← add_div]
  rw [Finset.sum_attach U
      (fun j ↦
        ∑ b ∈ V.attach, ∑ n ∈ S, c j b.val n * F b.val (((j : ℝ) * x + (n : ℝ)) / (ℓ b.val : ℝ)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Finset.sum_attach V (fun b ↦ ∑ n ∈ S, c j b n * F b (((j : ℝ) * x + (n : ℝ)) / (ℓ b : ℝ)))

/-- An integrable bound on the Fourier second moment of the weighted affine sums
also bounds their integrated spatial second moment over the selected residues. -/
theorem weighted_affine_moment_le_of_fourier {ι : Type*} {q : ℕ} (U S : Finset ℤ) (V : Finset ι)
    (A : Finset (ZMod q)) (d ℓ : ι → ℤ) (F : ι → SchwartzMap ℝ ℂ) (ψ : ℤ → ℂ) (B : ℝ → ℝ)
    (hB : MeasureTheory.Integrable B) (hU : ∀ j ∈ U, j ≠ 0) (hℓ : ∀ b ∈ V, ℓ b ≠ 0) :
    let G (a : ZMod q) (x : ℝ) :=
      ∑ j ∈ U,
        ∑ b ∈ V,
          ∑ n ∈ S,
            ((Int.gcd (q : ℤ) (n + ((a.val : ℤ) * j + d b)) : ℂ) * ψ n) *
              F b (((j : ℝ) * x + (n : ℝ)) / (ℓ b : ℝ))
    (∀ᵐ ξ : ℝ, (∑ a ∈ A, ‖FourierTransform.fourier (G a) ξ‖ ^ 2) ≤ B ξ) →
      (∑ a ∈ A, ∫ x : ℝ, ‖G a x‖ ^ 2) ≤ ∫ ξ : ℝ, B ξ := by
  intro G
  choose H hH using fun a : ZMod q ↦
    weighted_affine_sum_is_schwartz q U S V d ℓ F ψ (a.val : ℤ) hU hℓ
  have he (a : ZMod q) : (H a : ℝ → ℂ) = G a := funext (hH a)
  have hh := schwartz_moment_le_of_fourier A H B hB
  simpa only [he] using hh

/-- The squared Fourier weight for a nonzero affine scale is integrable. -/
theorem affine_fourier_weight_sq_integrable (F : SchwartzMap ℝ ℂ) {s : ℝ} (hs : s ≠ 0) :
    MeasureTheory.Integrable
      (fun ξ : ℝ ↦ (|s|⁻¹ * ‖FourierTransform.fourier (F : ℝ → ℂ) (ξ / s)‖) ^ 2) := by
  simp only [mul_pow, ← SchwartzMap.fourier_coe, div_eq_mul_inv, mul_comm _ s⁻¹]
  let g : ℝ → ℝ := fun x ↦ ‖(FourierTransform.fourier F) x‖ ^ 2
  have hg : MeasureTheory.Integrable g :=
    ((FourierTransform.fourier F).memLp 2 two_ne_zero).integrable_norm_pow (Nat.succ_ne_zero 1)
  exact ((MeasureTheory.integrable_comp_mul_left_iff g (inv_ne_zero hs)).mpr hg).const_mul _

/-- The integral of the squared Fourier weight is the spatial energy multiplied
by the inverse absolute scale. This accounts for the dilation in the tail bound. -/
theorem integral_affine_fourier_weight_sq (F : SchwartzMap ℝ ℂ) {s : ℝ} (hs : s ≠ 0) :
    (∫ ξ : ℝ, (|s|⁻¹ * ‖FourierTransform.fourier (F : ℝ → ℂ) (ξ / s)‖) ^ 2) =
      |s|⁻¹ * ∫ x : ℝ, ‖F x‖ ^ 2 := by
  simp only [mul_pow, ← SchwartzMap.fourier_coe, div_eq_mul_inv]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.Measure.integral_comp_inv_mul_right
      (fun x : ℝ ↦ ‖(FourierTransform.fourier F) x‖ ^ 2) s,
    smul_eq_mul, SchwartzMap.integral_norm_sq_fourier, pow_two, mul_assoc |s|⁻¹ |s|⁻¹, ←
    mul_assoc |s|⁻¹ |s|, inv_mul_cancel₀ (abs_ne_zero.mpr hs), one_mul]

/-- The squared sum of scaled Fourier weights, multiplied by a constant Poisson
tail bound, is integrable. Finite Cauchy–Schwarz bounds its integral by spatial energies. -/
theorem affine_fourier_tail_integral {ι : Type*} (A : Finset ι) (s : ι → ℝ)
    (F : ι → SchwartzMap ℝ ℂ) (E : ℝ) (hs : ∀ a ∈ A, s a ≠ 0) :
    let w (a : ι) (ξ : ℝ) := |s a|⁻¹ * ‖FourierTransform.fourier (F a : ℝ → ℂ) (ξ / s a)‖
    let e (ξ : ℝ) := (∑ a ∈ A, w a ξ * E) ^ 2
    MeasureTheory.Integrable e ∧
      (∫ ξ : ℝ, e ξ) ≤ E ^ 2 * (A.card : ℝ) * ∑ a ∈ A, |s a|⁻¹ * ∫ x : ℝ, ‖F a x‖ ^ 2 := by
  intro w e
  let B (ξ : ℝ) := (E ^ 2 * (A.card : ℝ)) * ∑ a ∈ A, w a ξ ^ 2
  have hI (a : ι) (ha : a ∈ A) : MeasureTheory.Integrable (fun ξ ↦ w a ξ ^ 2) :=
    affine_fourier_weight_sq_integrable (F a) (hs a ha)
  have hB : MeasureTheory.Integrable B := (MeasureTheory.integrable_finsetSum A hI).const_mul _
  have hle (ξ : ℝ) : e ξ ≤ B ξ := by
    dsimp only [e, B]
    rw [← Finset.sum_mul, mul_pow, mul_comm _ (E ^ 2), mul_assoc]
    exact
      mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq (s := A) (f := fun a ↦ w a ξ))
        (sq_nonneg E)
  have hc (a : ι) : Continuous (w a) := by
    simp only [w, ← SchwartzMap.fourier_coe, div_eq_mul_inv]
    exact
      continuous_const.mul
        (((FourierTransform.fourier (F a)).continuous.comp
            (continuous_id.mul continuous_const)).norm)
  have he : Continuous e := (continuous_finsetSum A fun a _ ↦ (hc a).mul continuous_const).pow 2
  have hi : MeasureTheory.Integrable e :=
    hB.mono' he.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hle ξ)
  refine ⟨hi, (MeasureTheory.integral_mono hi hB hle).trans_eq ?_⟩
  dsimp only [B]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum A hI]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun a ha ↦ ?_)
  exact integral_affine_fourier_weight_sq _ (hs a ha)

/-- Integrate the squared error envelope from the affine Poisson approximation.
The finite sum ranges over the same pairs of affine scales and Schwartz inputs. -/
theorem affine_poisson_tail_integral {ι : Type*} (U : Finset ℤ) (V : Finset ι) (ℓ : ι → ℤ)
    (F : ι → SchwartzMap ℝ ℂ) (E : ℝ) (hU : ∀ j ∈ U, j ≠ 0) (hℓ : ∀ b ∈ V, ℓ b ≠ 0) :
    let s (j : ℤ) (b : ι) := (j : ℝ) / (ℓ b : ℝ)
    let w (j : ℤ) (b : ι) (ξ : ℝ) :=
      (|s j b|⁻¹ : ℝ) • (FourierTransform.fourier (F b : ℝ → ℂ)) (ξ / s j b)
    let e (ξ : ℝ) := (∑ j ∈ U, ∑ b ∈ V, ‖w j b ξ‖ * E) ^ 2
    MeasureTheory.Integrable e ∧
      (∫ ξ : ℝ, e ξ) ≤
        E ^ 2 * ((U.card : ℝ) * (V.card : ℝ)) *
          ∑ j ∈ U, ∑ b ∈ V, |s j b|⁻¹ * ∫ x : ℝ, ‖F b x‖ ^ 2 := by
  intro s w e
  have hs (p : ℤ × ι) (hp : p ∈ U ×ˢ V) : s p.1 p.2 ≠ 0 :=
    div_ne_zero (Int.cast_ne_zero.mpr (hU p.1 (Finset.mem_product.mp hp).1))
      (Int.cast_ne_zero.mpr (hℓ p.2 (Finset.mem_product.mp hp).2))
  simpa only [e, w, norm_smul, Real.norm_eq_abs, abs_inv, abs_abs, Finset.sum_product,
    Finset.card_product, Nat.cast_mul] using
    affine_fourier_tail_integral (U ×ˢ V) (fun p ↦ s p.1 p.2) (fun p ↦ F p.2) E hs

/-- Restricting an integrable affine Fourier energy to one dual window
preserves integrability and can only decrease its integral. -/
theorem affine_window_energy_le (g : ℝ → ℝ) (hg : MeasureTheory.Integrable g) (h₀ : ∀ x, 0 ≤ g x)
    (k c R : ℝ) :
    let W := {ξ : ℝ | |k - c * ξ| < R}
    MeasureTheory.Integrable (W.indicator g) ∧ (∫ ξ : ℝ, W.indicator g ξ) ≤ ∫ ξ : ℝ, g ξ := by
  intro W
  have hW : MeasurableSet W :=
    measurableSet_lt ((continuous_const.sub (continuous_const.mul continuous_id)).abs.measurable)
      measurable_const
  have hI := hg.indicator hW
  exact ⟨hI, MeasureTheory.integral_mono hI hg (Set.indicator_le_self' (fun x _ ↦ h₀ x))⟩

/-- A single dual Fourier coefficient restricted to its Poisson window has
finite energy. Bound the translated Schwartz factor uniformly and integrate
the remaining scaled Fourier weight by Plancherel. -/
theorem affine_window_coefficient_energy {s : ℝ} (hs : s ≠ 0) (F ψ : SchwartzMap ℝ ℂ)
    (k c R u v : ℝ) :
    let W := {ξ : ℝ | |k - c * ξ| < R}
    let g (ξ : ℝ) :=
      (|s|⁻¹ * ‖FourierTransform.fourier (F : ℝ → ℂ) (ξ / s)‖) ^ 2 *
        ‖FourierTransform.fourier (ψ : ℝ → ℂ) (u - v * ξ)‖ ^ 2
    MeasureTheory.Integrable (W.indicator g) ∧
      (∫ ξ : ℝ, W.indicator g ξ) ≤ ‖ψ.toLp 1‖ ^ 2 * (|s|⁻¹ * ∫ x : ℝ, ‖F x‖ ^ 2) := by
  intro W g
  let B (ξ : ℝ) := ‖ψ.toLp 1‖ ^ 2 * (|s|⁻¹ * ‖FourierTransform.fourier (F : ℝ → ℂ) (ξ / s)‖) ^ 2
  have hB : MeasureTheory.Integrable B := (affine_fourier_weight_sq_integrable F hs).const_mul _
  have h₀ (ξ : ℝ) : 0 ≤ g ξ := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hle (ξ : ℝ) : g ξ ≤ B ξ := by
    dsimp only [g, B]
    rw [mul_comm (‖ψ.toLp 1 MeasureTheory.volume‖ ^ 2)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [← SchwartzMap.fourier_coe]
    exact pow_le_pow_left₀ (norm_nonneg _) (SchwartzMap.norm_fourier_apply_le_toLp_one ψ _) _
  have hc : Continuous g := by
    dsimp only [g]
    simp only [← SchwartzMap.fourier_coe]
    exact
      ((continuous_const.mul
                ((FourierTransform.fourier F).continuous.comp (continuous_id.div_const s)).norm).pow
            2).mul
        (((FourierTransform.fourier ψ).continuous.comp
              (continuous_const.sub (continuous_const.mul continuous_id))).norm.pow
          2)
  have hg : MeasureTheory.Integrable g :=
    hB.mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (h₀ ξ)]
        exact hle ξ)
  obtain ⟨hI, hW⟩ := affine_window_energy_le g hg h₀ k c R
  refine ⟨hI, hW.trans ((MeasureTheory.integral_mono hg hB hle).trans_eq ?_)⟩
  dsimp only [B]
  rw [MeasureTheory.integral_const_mul, integral_affine_fourier_weight_sq F hs]

/-- Write a moving finite Poisson sum as a sum on fixed integer pairs. Only
the pairs in the window at the given frequency contribute. -/
theorem affine_window_sum_eq_tsum (U : Finset ℤ) (c R : ℝ) (g : ℤ × ℤ → ℝ) :
    (∑ p ∈ affinePoissonWindow U c R, g p) =
      ∑' p : ℤ × ℤ, (affinePoissonWindow U c R : Set (ℤ × ℤ)).indicator g p := by
  classical
  rw [tsum_eq_sum (s := affinePoissonWindow U c R)]
  · exact Finset.sum_congr rfl fun p hp ↦ (Set.indicator_of_mem hp g).symm
  · exact fun p hp ↦ Set.indicator_of_notMem hp g

/-- A summable budget for the nonnegative localized energies makes the entire
moving Poisson sum integrable and bounds its integral over real frequencies. -/
theorem integral_affine_window_sum_le (U : Finset ℤ) (c R : ℝ) (g : (ℤ × ℤ) → ℝ → ℝ)
    (B : (ℤ × ℤ) → ℝ) (hB : Summable B) :
    let h (p : ℤ × ℤ) (ξ : ℝ) :=
      (affinePoissonWindow U (c * ξ) R : Set (ℤ × ℤ)).indicator (fun p ↦ g p ξ) p
    (∀ p ξ, 0 ≤ h p ξ) →
      (∀ p, MeasureTheory.Integrable (h p)) →
      (∀ p, (∫ ξ : ℝ, h p ξ) ≤ B p) →
      MeasureTheory.Integrable (fun ξ : ℝ ↦ ∑ p ∈ affinePoissonWindow U (c * ξ) R, g p ξ) ∧
        (∫ ξ : ℝ, ∑ p ∈ affinePoissonWindow U (c * ξ) R, g p ξ) ≤ ∑' p, B p := by
  intro h h₀ hI hle
  have hN (p : ℤ × ℤ) : (∫ ξ : ℝ, ‖h p ξ‖) = ∫ ξ : ℝ, h p ξ :=
    MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun ξ ↦ Real.norm_of_nonneg (h₀ p ξ))
  have hS : Summable (fun p ↦ ∫ ξ : ℝ, h p ξ) :=
    hB.of_nonneg_of_le (fun p ↦ MeasureTheory.integral_nonneg (h₀ p)) hle
  have hSN : Summable (fun p ↦ ∫ ξ : ℝ, ‖h p ξ‖) := by simpa only [hN] using hS
  refine ⟨?_, ?_⟩
  · let H (ξ : ℝ) := ∑' p, ENNReal.ofReal (h p ξ)
    have hm (p : ℤ × ℤ) : AEMeasurable (fun ξ ↦ ENNReal.ofReal (h p ξ)) :=
      (hI p).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hf : (∫⁻ ξ : ℝ, H ξ) ≠ ⊤ := by
      dsimp only [H]
      rw [MeasureTheory.lintegral_tsum hm]
      have he (p : ℤ × ℤ) : (∫⁻ ξ : ℝ, ENNReal.ofReal (h p ξ)) = ENNReal.ofReal (∫ ξ : ℝ, h p ξ) :=
        (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hI p)
            (Filter.Eventually.of_forall (h₀ p))).symm
      simp only [he]
      exact hS.tsum_ofReal_ne_top
    have he (ξ : ℝ) : H ξ = ENNReal.ofReal (∑ p ∈ affinePoissonWindow U (c * ξ) R, g p ξ) := by
      dsimp only [H]
      classical
      rw [tsum_eq_sum (s := affinePoissonWindow U (c * ξ) R)]
      · rw [← ENNReal.ofReal_sum_of_nonneg]
        · congr 1
          exact Finset.sum_congr rfl fun p hp ↦ Set.indicator_of_mem hp _
        · exact fun p _ ↦ h₀ p ξ
      · intro p hp
        simp only [h, Set.indicator_of_notMem hp, ENNReal.ofReal_zero]
    refine
      (MeasureTheory.integrable_toReal_of_lintegral_ne_top (AEMeasurable.tsum hm) hf).congr
        (Filter.Eventually.of_forall fun ξ ↦ ?_)
    change (H ξ).toReal = _
    rw [he, ENNReal.toReal_ofReal]
    refine Finset.sum_nonneg fun p hp ↦ ?_
    have hh : h p ξ = g p ξ := Set.indicator_of_mem hp _
    exact hh ▸ h₀ p ξ
  · simp only [affine_window_sum_eq_tsum]
    change (∫ ξ : ℝ, ∑' p, h p ξ) ≤ _
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hI hSN]
    exact hS.tsum_le_tsum hle hB

/-- For a fixed integer pair the frequency window is measurable. Its intersection
with any fixed selection of pairs can therefore be used in an energy integral. -/
theorem measurableSet_affine_window (U : Finset ℤ) (c R : ℝ) (p : ℤ × ℤ) :
    MeasurableSet {ξ : ℝ | p ∈ affinePoissonWindow U (c * ξ) R} := by
  by_cases hp : p.1 ∈ U
  · simp only [mem_affinePoissonWindow, hp, true_and, mem_shiftedFrequencyBlock]
    exact
      measurableSet_lt
        ((continuous_const.sub ((continuous_const.mul continuous_id).div_const _)).abs.measurable)
        measurable_const
  · simp only [mem_affinePoissonWindow, hp, false_and, Set.ofPred_false, MeasurableSet.empty]

/-- The joint window has at most (2R+1) dual frequencies per slope. -/
theorem affinePoissonWindow_card_le (U : Finset ℤ) (ξ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ((affinePoissonWindow U ξ R).card : ℝ) ≤ (U.card : ℝ) * (2 * R + 1) := by
  unfold affinePoissonWindow
  refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
  rw [Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
  exact
    Finset.sum_le_sum fun j _ ↦
      (Nat.cast_le.mpr Finset.card_image_le).trans (shiftedFrequencyBlock_card_le (ξ / (j : ℝ)) hR)

/-- The coherent part of the window is bounded by its energy times the joint
window size. In the Poisson decomposition, select the frequencies divisible by the modulus. -/
theorem affine_window_filtered_square_le (U : Finset ℤ) (ξ : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (P : ℤ × ℤ → Prop) [DecidablePred P] (g : ℤ × ℤ → ℂ) :
    ‖∑ p ∈ affinePoissonWindow U ξ R with P p, g p‖ ^ 2 ≤
      ((U.card : ℝ) * (2 * R + 1)) * ∑ p ∈ affinePoissonWindow U ξ R with P p, ‖g p‖ ^ 2 := by
  refine
    ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
          (sq_sum_le_card_mul_sum_sq (f := fun p ↦ ‖g p‖))).trans
      ?_
  exact
    mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (Finset.card_filter_le _ P)).trans (affinePoissonWindow_card_le U ξ hR))
      (Finset.sum_nonneg fun p _ ↦ sq_nonneg ‖g p‖)

/-- The squared dual coefficient is bounded by the sum of the individual affine
Fourier energies. The gcd Fourier coefficient is retained at its actual integer frequency. -/
theorem affine_poisson_coefficient_sq_le {ι : Type*} {q : ℕ} [NeZero q] (V : Finset ι) (d : ι → ℤ)
    (w : ι → ℂ) (ψ : SchwartzMap ℝ ℂ) (k : ℤ) (η : ℝ) :
    ‖(((q : ℝ)⁻¹ : ℝ) • FourierTransform.fourier (ψ : ℝ → ℂ) ((k : ℝ) / q - η)) *
            gcdFourierCoefficient q k *
            (∑ b ∈ V, w b * ZMod.stdAddChar (-((k : ZMod q) * (d b : ZMod q))))‖ ^
        2 ≤
      ((q : ℝ)⁻¹ * ‖gcdFourierCoefficient q k‖) ^ 2 *
        ‖FourierTransform.fourier (ψ : ℝ → ℂ) ((k : ℝ) / q - η)‖ ^ 2 *
        ((V.card : ℝ) * ∑ b ∈ V, ‖w b‖ ^ 2) := by
  have hsum :
    ‖∑ b ∈ V, w b * ZMod.stdAddChar (-((k : ZMod q) * (d b : ZMod q)))‖ ^ 2 ≤
      (V.card : ℝ) * ∑ b ∈ V, ‖w b‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa only [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one] using
      (sq_sum_le_card_mul_sum_sq (s := V) (f := fun b ↦ ‖w b‖))
  rw [norm_mul, norm_mul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg q)), mul_pow]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := by ring

/-- Bound the sum of squared dual coefficients over any filtered Poisson window.
Each slope's energy can be charged at most once per frequency in its shifted block. -/
theorem affine_poisson_window_energy_le {ι : Type*} {q : ℕ} [NeZero q] (U : Finset ℤ) (V : Finset ι)
    (d : ι → ℤ) (w : ℤ → ι → ℂ) (ψ : SchwartzMap ℝ ℂ) (ξ : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (P : ℤ × ℤ → Prop) [DecidablePred P] :
    let C (p : ℤ × ℤ) :=
      (((q : ℝ)⁻¹ : ℝ) • FourierTransform.fourier (ψ : ℝ → ℂ) ((p.2 : ℝ) / q - ξ / (p.1 : ℝ))) *
        gcdFourierCoefficient q p.2 *
        (∑ b ∈ V, w p.1 b * ZMod.stdAddChar (-((p.2 : ZMod q) * (d b : ZMod q))))
    (∑ p ∈ affinePoissonWindow U ((q : ℝ) * ξ) R with P p, ‖C p‖ ^ 2) ≤
      (2 * R + 1) * (((q.divisors.card : ℝ) * ‖ψ.toLp 1‖) ^ 2 * (V.card : ℝ)) *
        ∑ j ∈ U, ∑ b ∈ V, ‖w j b‖ ^ 2 := by
  intro C
  let K : ℝ := ((q.divisors.card : ℝ) * ‖ψ.toLp 1‖) ^ 2 * (V.card : ℝ)
  let H (j : ℤ) := K * ∑ b ∈ V, ‖w j b‖ ^ 2
  have hterm (p : ℤ × ℤ) : ‖C p‖ ^ 2 ≤ H p.1 := by
    have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have hg :=
      mul_le_mul_of_nonneg_left (norm_gcdFourierCoefficient_le_divisors (q := q) p.2)
        (inv_nonneg.mpr (Nat.cast_nonneg q))
    rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul] at hg
    have hf :
      ‖FourierTransform.fourier (ψ : ℝ → ℂ) ((p.2 : ℝ) / q - ξ / (p.1 : ℝ))‖ ≤ ‖ψ.toLp 1‖ := by
      simpa only [SchwartzMap.fourier_coe] using
        SchwartzMap.norm_fourier_apply_le_toLp_one ψ ((p.2 : ℝ) / q - ξ / (p.1 : ℝ))
    have h := affine_poisson_coefficient_sq_le V d (w p.1) ψ p.2 (ξ / (p.1 : ℝ)) (q := q)
    refine h.trans ?_
    rw [← mul_pow]
    refine
      (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀
              (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg q)) (norm_nonneg _))
                (norm_nonneg _))
              (mul_le_mul hg hf (norm_nonneg _) (Nat.cast_nonneg q.divisors.card)) 2)
            (mul_nonneg (Nat.cast_nonneg _)
              (Finset.sum_nonneg fun b _ ↦ sq_nonneg ‖w p.1 b‖))).trans_eq
        ?_
    simp only [H, K, mul_assoc]
  have h₀ (j : ℤ) : 0 ≤ H j :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun b _ ↦ sq_nonneg ‖w j b‖)
  refine (Finset.sum_le_sum (fun p _ ↦ hterm p)).trans ?_
  refine
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _ ↦ h₀ p.1)).trans ?_
  unfold affinePoissonWindow
  rw [Finset.sum_biUnion]
  · calc
      _ ≤ ∑ j ∈ U, (2 * R + 1) * H j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h)]
        change (∑ _ ∈ shiftedFrequencyBlock (((q : ℝ) * ξ) / (j : ℝ)) R, H j) ≤ _
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (shiftedFrequencyBlock_card_le _ hR) (h₀ j)
      _ = _ := by simp only [H, K, ← Finset.mul_sum, mul_assoc]
  · intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hq
    exact hab (congrArg Prod.fst (hk.trans hj.symm))

/-- The energy envelope for the affine Poisson main terms is integrable.
Its integral is a finite sum of spatial energies with inverse dilation weights. -/
theorem affine_fourier_energy_integral {ι : Type*} (U : Finset ℤ) (V : Finset ι) (ℓ : ι → ℤ)
    (F : ι → SchwartzMap ℝ ℂ) (hU : ∀ j ∈ U, j ≠ 0) (hℓ : ∀ b ∈ V, ℓ b ≠ 0) :
    let s (j : ℤ) (b : ι) := (j : ℝ) / (ℓ b : ℝ)
    let w (j : ℤ) (b : ι) (ξ : ℝ) :=
      (|s j b|⁻¹ : ℝ) • FourierTransform.fourier (F b : ℝ → ℂ) (ξ / s j b)
    let H (ξ : ℝ) := ∑ j ∈ U, ∑ b ∈ V, ‖w j b ξ‖ ^ 2
    MeasureTheory.Integrable H ∧
      (∫ ξ : ℝ, H ξ) = ∑ j ∈ U, ∑ b ∈ V, |s j b|⁻¹ * ∫ x : ℝ, ‖F b x‖ ^ 2 := by
  intro s w H
  have hs (j : ℤ) (hj : j ∈ U) (b : ι) (hb : b ∈ V) : s j b ≠ 0 :=
    div_ne_zero (Int.cast_ne_zero.mpr (hU j hj)) (Int.cast_ne_zero.mpr (hℓ b hb))
  have hI (j : ℤ) (hj : j ∈ U) (b : ι) (hb : b ∈ V) :
    MeasureTheory.Integrable (fun ξ ↦ ‖w j b ξ‖ ^ 2) := by
    simpa only [w, norm_smul, Real.norm_eq_abs, abs_inv, abs_abs] using
      affine_fourier_weight_sq_integrable (F b) (hs j hj b hb)
  have hJ (j : ℤ) (hj : j ∈ U) : MeasureTheory.Integrable (fun ξ ↦ ∑ b ∈ V, ‖w j b ξ‖ ^ 2) :=
    MeasureTheory.integrable_finsetSum V (hI j hj)
  refine ⟨MeasureTheory.integrable_finsetSum U hJ, ?_⟩
  dsimp only [H]
  rw [MeasureTheory.integral_finsetSum U hJ]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [MeasureTheory.integral_finsetSum V (hI j hj)]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  simpa only [w, norm_smul, Real.norm_eq_abs, abs_inv, abs_abs] using
    integral_affine_fourier_weight_sq (F b) (hs j hj b hb)

/-- Each product in the affine window is bounded by the absolute center plus
the largest slope times the window radius. -/
theorem affine_window_product_natAbs_le (U : Finset ℤ) (ξ : ℝ) {R M : ℝ}
    (hM : ∀ j ∈ U, |(j : ℝ)| ≤ M) (hU : ∀ j ∈ U, j ≠ 0) {p : ℤ × ℤ}
    (hp : p ∈ affinePoissonWindow U ξ R) : ((p.1 * p.2).natAbs : ℝ) ≤ |ξ| + M * R := by
  obtain ⟨hj, hk⟩ := mem_affinePoissonWindow.mp hp
  have hw := affine_shifted_window_le (hU p.1 hj) (hM p.1 hj) hk
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  calc
    _ = |(((p.1 * p.2 : ℤ) : ℝ) - ξ) + ξ| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add_left hw _).trans_eq (add_comm _ _))

/-- Bound the divisor count for a retained nonzero dual product,
irrespective of divisibility by the modulus. -/
theorem affine_window_divisors_of_ne_zero {q r : ℕ} (hr : 0 < r) (U : Finset ℤ) (ξ : ℝ) {R M : ℝ}
    (hM : ∀ j ∈ U, |(j : ℝ)| ≤ M) (hU : ∀ j ∈ U, j ≠ 0) {p : ℤ × ℤ}
    (hp : p ∈ affinePoissonWindow U ((q : ℝ) * ξ) R) (hk : p.2 ≠ 0) :
    ((p.1 * p.2).natAbs.divisors.card : ℝ) ≤
      ((NumberTheory.Heilbronn.divisorPowerBoundConstant r : ℝ) * (|(q : ℝ) * ξ| + M * R + 1)) ^
        (1 / (r : ℝ)) := by
  let X := ⌈|(q : ℝ) * ξ| + M * R⌉₊
  have ha := affine_window_product_natAbs_le U ((q : ℝ) * ξ) hM hU hp
  have hx : (p.1 * p.2).natAbs ≤ X := Nat.cast_le.mp (ha.trans (Nat.le_ceil _))
  have h₀ : 0 < (p.1 * p.2).natAbs :=
    Int.natAbs_pos.mpr (mul_ne_zero (hU p.1 (mem_affinePoissonWindow.mp hp).1) hk)
  refine (divisors_card_le_at_cutoff h₀ hx hr).trans ?_
  exact
    Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one ((Nat.cast_nonneg _).trans ha)).le
        (Nat.cast_nonneg _))
      (one_div_nonneg.mpr (Nat.cast_nonneg r))

/-- The nondivisible dual products admit a divisor bound with any positive
integer root exponent. The cutoff varies explicitly with the Fourier frequency. -/
theorem affine_window_divisors_le {q r : ℕ} (hr : 0 < r) (U : Finset ℤ) (ξ : ℝ) {R M : ℝ}
    (hM : ∀ j ∈ U, |(j : ℝ)| ≤ M) (hU : ∀ j ∈ U, j ≠ 0) {p : ℤ × ℤ}
    (hp : p ∈ affinePoissonWindow U ((q : ℝ) * ξ) R) (hk : ¬(q : ℤ) ∣ p.2) :
    ((p.1 * p.2).natAbs.divisors.card : ℝ) ≤
      ((NumberTheory.Heilbronn.divisorPowerBoundConstant r : ℝ) * (|(q : ℝ) * ξ| + M * R + 1)) ^
        (1 / (r : ℝ)) :=
  affine_window_divisors_of_ne_zero hr U ξ hM hU hp (fun hz ↦ hk (hz ▸ dvd_zero _))

/-- The second polynomial moment of a scaled Fourier energy is integrable:
multiplication by the real frequency preserves the Schwartz class. -/
theorem affine_fourier_weight_sq_moment (F : SchwartzMap ℝ ℂ) {s : ℝ} (hs : s ≠ 0) :
    MeasureTheory.Integrable
      (fun ξ : ℝ ↦ ξ ^ 2 * (|s|⁻¹ * ‖FourierTransform.fourier (F : ℝ → ℂ) (ξ / s)‖) ^ 2) := by
  let A := affineSchwartz (FourierTransform.fourier F) (inv_ne_zero hs) 0
  let H := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ x) A
  have he (ξ : ℝ) : ‖H ξ‖ ^ 2 = ξ ^ 2 * ‖FourierTransform.fourier (F : ℝ → ℂ) (ξ / s)‖ ^ 2 := by
    have hg : (fun x : ℝ ↦ x).HasTemperateGrowth := by fun_prop
    rw [show H ξ = ξ • A ξ from SchwartzMap.smulLeftCLM_apply_apply hg A ξ, affineSchwartz_apply,
      add_zero, ← div_eq_inv_mul, SchwartzMap.fourier_coe, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs]
  have hi :=
    ((H.memLp 2 two_ne_zero).integrable_norm_pow (Nat.succ_ne_zero 1)).const_mul (|s|⁻¹ ^ 2)
  refine hi.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  change |s|⁻¹ ^ 2 * ‖H ξ‖ ^ 2 = _
  dsimp only
  rw [he, mul_pow]
  ring

/-- A linear growth factor is integrable against the squared affine Fourier
weight. The constant and quadratic moments dominate the absolute frequency. -/
theorem affine_fourier_weight_sq_abs (F : SchwartzMap ℝ ℂ) {s : ℝ} (hs : s ≠ 0) :
    MeasureTheory.Integrable
      (fun ξ : ℝ ↦ |ξ| * (|s|⁻¹ * ‖FourierTransform.fourier (F : ℝ → ℂ) (ξ / s)‖) ^ 2) := by
  let w (ξ : ℝ) := (|s|⁻¹ * ‖FourierTransform.fourier (F : ℝ → ℂ) (ξ / s)‖) ^ 2
  have hi := (affine_fourier_weight_sq_integrable F hs).add (affine_fourier_weight_sq_moment F hs)
  have hw : Continuous w := by
    simp only [w, ← SchwartzMap.fourier_coe]
    exact
      (continuous_const.mul
            (((FourierTransform.fourier F).continuous.comp (continuous_id.div_const s)).norm)).pow
        2
  refine
    hi.mono' (continuous_abs.mul hw).aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
  change ‖|ξ| * w ξ‖ ≤ w ξ + ξ ^ 2 * w ξ
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)), ← one_add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (|ξ| - 1), sq_abs ξ]) (sq_nonneg _)

/-- The absolute-frequency moment of a squared affine Fourier weight is
invariant under nonzero dilations, including reversal of the frequency axis. -/
theorem integral_affine_fourier_weight_abs (F : SchwartzMap ℝ ℂ) {s : ℝ} (hs : s ≠ 0) :
    (∫ ξ : ℝ, |ξ| * (|s|⁻¹ * ‖FourierTransform.fourier (F : ℝ → ℂ) (ξ / s)‖) ^ 2) =
      ∫ ξ : ℝ, |ξ| * ‖FourierTransform.fourier (F : ℝ → ℂ) ξ‖ ^ 2 := by
  let g (x : ℝ) := |x| * ‖FourierTransform.fourier (F : ℝ → ℂ) x‖ ^ 2
  have hn := abs_ne_zero.mpr hs
  have he (ξ : ℝ) : |ξ| = |s| * |ξ / s| := by rw [abs_div, mul_comm, div_mul_cancel₀ _ hn]
  calc
    _ = ∫ ξ : ℝ, |s|⁻¹ * g (ξ * s⁻¹) := by
      apply MeasureTheory.integral_congr_ae
      refine Filter.Eventually.of_forall fun ξ ↦ ?_
      dsimp only [g]
      rw [← div_eq_mul_inv]
      conv_lhs => rw [he ξ, mul_pow, pow_two]
      calc
        _ =
            (|s| * |s|⁻¹) *
              (|s|⁻¹ * (|ξ / s| * ‖FourierTransform.fourier (F : ℝ → ℂ) (ξ / s)‖ ^ 2)) :=
          by ring
        _ = _ := by rw [mul_inv_cancel₀ hn, one_mul]
    _ = ∫ ξ : ℝ, g ξ := by
      rw [MeasureTheory.integral_const_mul, MeasureTheory.Measure.integral_comp_inv_mul_right g s,
        smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- The first absolute Fourier moment is bounded by the energies of a Schwartz
function and its derivative. Apply the two-square inequality after differentiating
under the Fourier transform, then use Plancherel for both energies. -/
theorem schwartz_fourier_abs_moment_le (F : SchwartzMap ℝ ℂ) :
    (∫ ξ : ℝ, |ξ| * ‖FourierTransform.fourier (F : ℝ → ℂ) ξ‖ ^ 2) ≤
      (4 * Real.pi)⁻¹ * ((∫ x : ℝ, ‖F x‖ ^ 2) + ∫ x : ℝ, ‖deriv (F : ℝ → ℂ) x‖ ^ 2) := by
  let G := SchwartzMap.derivCLM ℂ ℂ F
  let H := FourierTransform.fourier F
  let K := FourierTransform.fourier G
  have hG : (G : ℝ → ℂ) = deriv (F : ℝ → ℂ) := funext (SchwartzMap.derivCLM_apply ℂ F)
  have hK (ξ : ℝ) : ‖K ξ‖ = 2 * Real.pi * |ξ| * ‖H ξ‖ := by
    change ‖(FourierTransform.fourier G) ξ‖ = _
    rw [SchwartzMap.fourier_coe, hG,
      Real.fourier_deriv F.integrable F.differentiable (hG ▸ G.integrable)]
    simp only [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, H, SchwartzMap.fourier_coe]
  have hP : 0 < 4 * Real.pi := mul_pos (Nat.cast_pos.mpr (by decide : 0 < 4)) Real.pi_pos
  have hle (ξ : ℝ) : |ξ| * ‖H ξ‖ ^ 2 ≤ (4 * Real.pi)⁻¹ * (‖H ξ‖ ^ 2 + ‖K ξ‖ ^ 2) := by
    apply (le_inv_mul_iff₀ hP).2
    nlinarith only [sq_nonneg (‖H ξ‖ - ‖K ξ‖), congrArg (fun z ↦ 2 * ‖H ξ‖ * z) (hK ξ)]
  have hI : MeasureTheory.Integrable (fun ξ ↦ ‖H ξ‖ ^ 2) :=
    (H.memLp 2 two_ne_zero).integrable_norm_pow (Nat.succ_ne_zero 1)
  have hJ : MeasureTheory.Integrable (fun ξ ↦ ‖K ξ‖ ^ 2) :=
    (K.memLp 2 two_ne_zero).integrable_norm_pow (Nat.succ_ne_zero 1)
  have hA : MeasureTheory.Integrable (fun ξ ↦ |ξ| * ‖H ξ‖ ^ 2) := by
    simpa only [abs_one, inv_one, one_mul, div_one, H, SchwartzMap.fourier_coe] using
      affine_fourier_weight_sq_abs F (s := 1) one_ne_zero
  change (∫ ξ : ℝ, |ξ| * ‖FourierTransform.fourier (F : ℝ → ℂ) ξ‖ ^ 2) ≤ _
  rw [← SchwartzMap.fourier_coe]
  refine (MeasureTheory.integral_mono hA ((hI.add hJ).const_mul _) hle).trans_eq ?_
  rw [MeasureTheory.integral_const_mul]
  simp only [Pi.add_apply]
  rw [MeasureTheory.integral_add hI hJ, SchwartzMap.integral_norm_sq_fourier F,
    SchwartzMap.integral_norm_sq_fourier G, hG]

/-- The affine Fourier energy absorbs a nonnegative sublinear growth factor.
This applies to the real power in the explicit divisor-count bound. -/
theorem affine_fourier_weight_sq_rpow (F : SchwartzMap ℝ ℂ) {s : ℝ} (hs : s ≠ 0) {a b t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let w (ξ : ℝ) := (|s|⁻¹ * ‖FourierTransform.fourier (F : ℝ → ℂ) (ξ / s)‖) ^ 2
    let g (ξ : ℝ) := (a + b * |ξ|) ^ t * w ξ
    MeasureTheory.Integrable g ∧
      (∫ ξ : ℝ, g ξ) ≤ (a + b) ^ t * (|s|⁻¹ * (∫ x : ℝ, ‖F x‖ ^ 2) + ∫ ξ : ℝ, |ξ| * w ξ) := by
  intro w g
  have hw : Continuous w := by
    simp only [w, ← SchwartzMap.fourier_coe]
    exact
      (continuous_const.mul
            (((FourierTransform.fourier F).continuous.comp (continuous_id.div_const s)).norm)).pow
        2
  have hc : Continuous (fun ξ : ℝ ↦ (a + b * |ξ|) ^ t) :=
    (continuous_const.add (continuous_const.mul continuous_abs)).rpow_const (fun _ ↦ Or.inr ht)
  have h₀ (ξ : ℝ) : 0 ≤ g ξ :=
    mul_nonneg (Real.rpow_nonneg (add_nonneg ha (mul_nonneg hb (abs_nonneg ξ))) _) (sq_nonneg _)
  have hle (ξ : ℝ) : g ξ ≤ (a + b) ^ t * (w ξ + |ξ| * w ξ) := by
    have hξ : 1 ≤ 1 + |ξ| := le_add_of_nonneg_right (abs_nonneg _)
    have hab : a + b * |ξ| ≤ (a + b) * (1 + |ξ|) := by
      rw [add_mul]
      exact
        add_le_add (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hξ ha)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hb)
    have hpow := Real.rpow_le_rpow (add_nonneg ha (mul_nonneg hb (abs_nonneg ξ))) hab ht
    rw [Real.mul_rpow (add_nonneg ha hb) (zero_le_one.trans hξ)] at hpow
    have hh :=
      hpow.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hξ ht')
          (Real.rpow_nonneg (add_nonneg ha hb) _))
    dsimp only [g]
    rw [← one_add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  have hI : MeasureTheory.Integrable w := affine_fourier_weight_sq_integrable F hs
  have hA : MeasureTheory.Integrable (fun ξ ↦ |ξ| * w ξ) := affine_fourier_weight_sq_abs F hs
  have hB := (hI.add hA).const_mul ((a + b) ^ t)
  have hG : MeasureTheory.Integrable g :=
    hB.mono' (hc.mul hw).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (h₀ ξ)]; exact hle ξ)
  refine ⟨hG, (MeasureTheory.integral_mono hG hB hle).trans_eq ?_⟩
  rw [MeasureTheory.integral_const_mul]
  simp only [Pi.add_apply]
  rw [MeasureTheory.integral_add hI hA, integral_affine_fourier_weight_sq F hs]

/-- The affine residue second moment has a majorant given by the Fourier energy
and the squared Poisson tail. The divisor factor is an explicit power of the frequency. -/
theorem weighted_affine_fourier_majorant {ι : Type*} {q r : ℕ} [NeZero q] (hr : 0 < r)
    (U S : Finset ℤ) (V : Finset ι) (A : Finset (ZMod q)) (d ℓ : ι → ℤ) (F : ι → SchwartzMap ℝ ℂ)
    (ψ : SchwartzMap ℝ ℂ) (f : ℤ → SchwartzMap ℝ ℂ) (ξ : ℝ) (m : ℕ) {R M : ℝ} (hR : 1 ≤ R)
    (hwidth : 2 * (M * R) < (q : ℝ)) (hM : ∀ j ∈ U, |(j : ℝ)| ≤ M) (hU : ∀ j ∈ U, j ≠ 0)
    (hℓ : ∀ b ∈ V, ℓ b ≠ 0) (hs : ∀ n : ℤ, n ∉ S → ψ n = 0)
    (hmod :
      ∀ j ∈ U,
        ∀ x : ℝ, f j x = Complex.exp ((2 * Real.pi * x * (ξ / (j : ℝ)) : ℝ) * Complex.I) * ψ x) :
    let G (a : ZMod q) (x : ℝ) :=
      ∑ j ∈ U,
        ∑ b ∈ V,
          ∑ n ∈ S,
            ((Int.gcd (q : ℤ) (n + ((a.val : ℤ) * j + d b)) : ℂ) * ψ n) *
              F b (((j : ℝ) * x + (n : ℝ)) / (ℓ b : ℝ))
    let w (j : ℤ) (b : ι) :=
      (|((j : ℝ) / (ℓ b : ℝ))|⁻¹ : ℝ) •
        (FourierTransform.fourier (F b) : ℝ → ℂ) (ξ / ((j : ℝ) / (ℓ b : ℝ)))
    let D := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) ψ x‖
    let E :=
      (2 * ((q.divisors.card : ℝ) * D * ((q : ℝ)⁻¹ ^ (m + 2))⁻¹) * (R ^ m)⁻¹) *
        ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹
    let e := ∑ j ∈ U, ∑ b ∈ V, ‖w j b‖ * E
    let L :=
      ((NumberTheory.Heilbronn.divisorPowerBoundConstant r : ℝ) *
          (|(q : ℝ) * ξ| + max 0 M * R + 1)) ^
        (1 / (r : ℝ))
    let K := (2 * R + 1) * (((q.divisors.card : ℝ) * ‖ψ.toLp 1‖) ^ 2 * (V.card : ℝ))
    let H := ∑ j ∈ U, ∑ b ∈ V, ‖w j b‖ ^ 2
    (∑ a ∈ A, ‖FourierTransform.fourier (G a) ξ‖ ^ 2) ≤
      3 * ((A.card : ℝ) * ((U.card : ℝ) * (K * H) + e ^ 2) + (q : ℝ) * (2 * L) * (K * H)) := by
  intro G w D E e L K H
  let T := ⌊L⌋₊
  have hR₀ := zero_le_one.trans hR
  have hL : 0 ≤ L :=
    Real.rpow_nonneg
      (mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg (le_max_left _ _) hR₀)) zero_le_one))
      _
  have hτ (p : ℤ × ℤ) (hp : p ∈ affinePoissonWindow U ((q : ℝ) * ξ) R) (hd : ¬(q : ℤ) ∣ p.2) :
    (p.1 * p.2).natAbs.divisors.card ≤ T :=
    (Nat.le_floor_iff hL).mpr
      (affine_window_divisors_le hr U ξ (fun j hj ↦ (hM j hj).trans (le_max_right _ _)) hU hp hd)
  have he :=
    weighted_affine_fourier_square_le (T := T) U S V A d ℓ F ψ f ξ m hR hwidth hM hU hℓ hs hmod hτ
  have hdiv := affine_poisson_window_energy_le (q := q) U V d w ψ ξ hR₀ (fun p ↦ (q : ℤ) ∣ p.2)
  have hnon := affine_poisson_window_energy_le (q := q) U V d w ψ ξ hR₀ (fun p ↦ ¬(q : ℤ) ∣ p.2)
  refine he.trans ?_
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg (α := ℝ) 3)
  · exact
      mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)) _) (Nat.cast_nonneg _)
  · refine mul_le_mul ?_ hnon (Finset.sum_nonneg fun p _ ↦ sq_nonneg _) ?_
    · exact
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Nat.floor_le hL) (Nat.cast_nonneg (α := ℝ) 2))
          (Nat.cast_nonneg _)
    · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg (α := ℝ) 2) hL)

/-- Integrate the pointwise Poisson majorant for a finite weighted affine sum.
The sublinear divisor factor is integrable against the dilated Schwartz energies. -/
theorem weighted_affine_moment_le_poisson {ι : Type*} {q r : ℕ} [NeZero q] (hr : 0 < r)
    (U S : Finset ℤ) (V : Finset ι) (A : Finset (ZMod q)) (d ℓ : ι → ℤ) (F : ι → SchwartzMap ℝ ℂ)
    (ψ : SchwartzMap ℝ ℂ) (m : ℕ) {R M : ℝ} (hR : 1 ≤ R) (hwidth : 2 * (M * R) < (q : ℝ))
    (hM : ∀ j ∈ U, |(j : ℝ)| ≤ M) (hU : ∀ j ∈ U, j ≠ 0) (hℓ : ∀ b ∈ V, ℓ b ≠ 0)
    (hs : ∀ n : ℤ, n ∉ S → ψ n = 0) :
    let G (a : ZMod q) (x : ℝ) :=
      ∑ j ∈ U,
        ∑ b ∈ V,
          ∑ n ∈ S,
            ((Int.gcd (q : ℤ) (n + ((a.val : ℤ) * j + d b)) : ℂ) * ψ n) *
              F b (((j : ℝ) * x + (n : ℝ)) / (ℓ b : ℝ))
    let D := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) ψ x‖
    let E :=
      (2 * ((q.divisors.card : ℝ) * D * ((q : ℝ)⁻¹ ^ (m + 2))⁻¹) * (R ^ m)⁻¹) *
        ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹
    let K := (2 * R + 1) * (((q.divisors.card : ℝ) * ‖ψ.toLp 1‖) ^ 2 * (V.card : ℝ))
    let J := ∑ j ∈ U, ∑ b ∈ V, |((j : ℝ) / (ℓ b : ℝ))|⁻¹ * ∫ x : ℝ, ‖F b x‖ ^ 2
    let J₁ :=
      (U.card : ℝ) *
        ∑ b ∈ V, (4 * Real.pi)⁻¹ * ((∫ x : ℝ, ‖F b x‖ ^ 2) + ∫ x : ℝ, ‖deriv (F b : ℝ → ℂ) x‖ ^ 2)
    let C :=
      ((NumberTheory.Heilbronn.divisorPowerBoundConstant r : ℝ) * (max 0 M * R + 1) +
          (NumberTheory.Heilbronn.divisorPowerBoundConstant r : ℝ) * q) ^
        (1 / (r : ℝ))
    (∑ a ∈ A, ∫ x : ℝ, ‖G a x‖ ^ 2) ≤
      3 *
        ((A.card : ℝ) * ((U.card : ℝ) * (K * J) + E ^ 2 * ((U.card : ℝ) * (V.card : ℝ)) * J) +
          ((q : ℝ) * 2 * K) * (C * (J + J₁))) := by
  intro G D E K J J₁ C
  let w (j : ℤ) (b : ι) (ξ : ℝ) :=
    (|((j : ℝ) / (ℓ b : ℝ))|⁻¹ : ℝ) •
      (FourierTransform.fourier (F b) : ℝ → ℂ) (ξ / ((j : ℝ) / (ℓ b : ℝ)))
  let L (ξ : ℝ) :=
    ((NumberTheory.Heilbronn.divisorPowerBoundConstant r : ℝ) * (|(q : ℝ) * ξ| + max 0 M * R + 1)) ^
      (1 / (r : ℝ))
  let H (ξ : ℝ) := ∑ j ∈ U, ∑ b ∈ V, ‖w j b ξ‖ ^ 2
  let e (ξ : ℝ) := ∑ j ∈ U, ∑ b ∈ V, ‖w j b ξ‖ * E
  obtain ⟨hI, hJ⟩ := affine_fourier_energy_integral U V ℓ F hU hℓ
  obtain ⟨hE, htail⟩ := affine_poisson_tail_integral U V ℓ F E hU hℓ
  change MeasureTheory.Integrable H at hI
  change MeasureTheory.Integrable (fun ξ ↦ e ξ ^ 2) at hE
  change (∫ ξ : ℝ, H ξ) = J at hJ
  change (∫ ξ : ℝ, e ξ ^ 2) ≤ E ^ 2 * ((U.card : ℝ) * (V.card : ℝ)) * J at htail
  let c : ℝ := NumberTheory.Heilbronn.divisorPowerBoundConstant r
  have hpair (j : ℤ) (hj : j ∈ U) (b : ι) (hb : b ∈ V) :
    MeasureTheory.Integrable (fun ξ ↦ L ξ * ‖w j b ξ‖ ^ 2) ∧
      (∫ ξ : ℝ, L ξ * ‖w j b ξ‖ ^ 2) ≤
        C *
          (|((j : ℝ) / (ℓ b : ℝ))|⁻¹ * (∫ x : ℝ, ‖F b x‖ ^ 2) + ∫ ξ : ℝ, |ξ| * ‖w j b ξ‖ ^ 2) := by
    have hbase (ξ : ℝ) : L ξ = (c * (max 0 M * R + 1) + c * (q : ℝ) * |ξ|) ^ (1 / (r : ℝ)) := by
      dsimp only [L, c]
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
      congr 1
      ring
    have hs' : (j : ℝ) / (ℓ b : ℝ) ≠ 0 :=
      div_ne_zero (Int.cast_ne_zero.mpr (hU j hj)) (Int.cast_ne_zero.mpr (hℓ b hb))
    have hc : 0 ≤ c := Nat.cast_nonneg _
    have ht : (1 : ℝ) ≤ r := by exact_mod_cast hr
    simp only [hbase, C, w, norm_smul, Real.norm_eq_abs, abs_inv, abs_abs, SchwartzMap.fourier_coe]
    simpa only [SchwartzMap.fourier_coe] using
      affine_fourier_weight_sq_rpow (F b) hs'
        (mul_nonneg hc
          (add_nonneg (mul_nonneg (le_max_left _ _) (zero_le_one.trans hR)) zero_le_one))
        (mul_nonneg hc (Nat.cast_nonneg q)) (one_div_nonneg.mpr (zero_le_one.trans ht))
        (div_le_one_of_le₀ ht (zero_le_one.trans ht))
  have hrow (j : ℤ) (hj : j ∈ U) :
    MeasureTheory.Integrable (fun ξ ↦ ∑ b ∈ V, L ξ * ‖w j b ξ‖ ^ 2) :=
    MeasureTheory.integrable_finsetSum V fun b hb ↦ (hpair j hj b hb).1
  have hL : MeasureTheory.Integrable (fun ξ ↦ L ξ * H ξ) := by
    simpa only [H, Finset.mul_sum] using MeasureTheory.integrable_finsetSum U hrow
  have hbound : (∫ ξ : ℝ, L ξ * H ξ) ≤ C * (J + J₁) := by
    simp only [H, Finset.mul_sum]
    rw [MeasureTheory.integral_finsetSum U hrow]
    calc
      _ ≤
          ∑ j ∈ U,
            ∑ b ∈ V,
              C *
                (|((j : ℝ) / (ℓ b : ℝ))|⁻¹ * (∫ x : ℝ, ‖F b x‖ ^ 2) +
                  ∫ ξ : ℝ, |ξ| * ‖w j b ξ‖ ^ 2) :=
        by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [MeasureTheory.integral_finsetSum V (fun b hb ↦ (hpair j hj b hb).1)]
        exact Finset.sum_le_sum fun b hb ↦ (hpair j hj b hb).2
      _ =
          C *
            (J +
              (U.card : ℝ) *
                ∑ b ∈ V, ∫ ξ : ℝ, |ξ| * ‖FourierTransform.fourier (F b : ℝ → ℂ) ξ‖ ^ 2) :=
        by
        have he (j : ℤ) (hj : j ∈ U) (b : ι) (hb : b ∈ V) :
          (∫ ξ : ℝ, |ξ| * ‖w j b ξ‖ ^ 2) =
            ∫ ξ : ℝ, |ξ| * ‖FourierTransform.fourier (F b : ℝ → ℂ) ξ‖ ^ 2 := by
          have hs' : (j : ℝ) / (ℓ b : ℝ) ≠ 0 :=
            div_ne_zero (Int.cast_ne_zero.mpr (hU j hj)) (Int.cast_ne_zero.mpr (hℓ b hb))
          simpa only [w, norm_smul, Real.norm_eq_abs, abs_inv, abs_abs,
            SchwartzMap.fourier_coe] using integral_affine_fourier_weight_abs (F b) hs'
        simp only [J, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact
          congrArg (C * ·)
            (Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun b hb ↦ he j hj b hb)
      _ ≤ _ := by
        have hC : 0 ≤ C :=
          Real.rpow_nonneg
            (add_nonneg
              (mul_nonneg (Nat.cast_nonneg _)
                (add_nonneg (mul_nonneg (le_max_left _ _) (zero_le_one.trans hR)) zero_le_one))
              (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg q)))
            _
        exact
          mul_le_mul_of_nonneg_left
            (add_le_add_right
              (mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun b _ ↦ schwartz_fourier_abs_moment_le (F b))
                (Nat.cast_nonneg U.card))
              J)
            hC
  let B (ξ : ℝ) :=
    3 * ((A.card : ℝ) * ((U.card : ℝ) * (K * H ξ) + e ξ ^ 2) + (q : ℝ) * (2 * L ξ) * (K * H ξ))
  let B' (ξ : ℝ) :=
    3 * ((A.card : ℝ) * ((U.card : ℝ) * (K * H ξ) + e ξ ^ 2) + ((q : ℝ) * 2 * K) * (L ξ * H ξ))
  have hB_eq : B' = B := by
    funext ξ
    dsimp only [B]
    dsimp only [B']
    ring
  have hK : MeasureTheory.Integrable (fun ξ ↦ (U.card : ℝ) * (K * H ξ)) :=
    (hI.const_mul K).const_mul (U.card : ℝ)
  have hA :
    MeasureTheory.Integrable (fun ξ ↦ (A.card : ℝ) * ((U.card : ℝ) * (K * H ξ) + e ξ ^ 2)) :=
    (hK.add hE).const_mul (A.card : ℝ)
  have hQ := hL.const_mul ((q : ℝ) * 2 * K)
  have hB : MeasureTheory.Integrable B := hB_eq ▸ (hA.add hQ).const_mul 3
  have hmajor (ξ : ℝ) : (∑ a ∈ A, ‖FourierTransform.fourier (G a) ξ‖ ^ 2) ≤ B ξ := by
    let phase (j : ℤ) (x : ℝ) := Complex.exp ((2 * Real.pi * x * (ξ / (j : ℝ)) : ℝ) * Complex.I)
    have hg (j : ℤ) : (phase j).HasTemperateGrowth :=
      Complex.hasTemperateGrowth_exp_mul_I.comp
        (show (fun x : ℝ ↦ 2 * Real.pi * x * (ξ / (j : ℝ))).HasTemperateGrowth by fun_prop)
    let f (j : ℤ) := SchwartzMap.smulLeftCLM ℂ (phase j) ψ
    exact
      weighted_affine_fourier_majorant hr U S V A d ℓ F ψ f ξ m hR hwidth hM hU hℓ hs
        (fun j _ x ↦ SchwartzMap.smulLeftCLM_apply_apply (hg j) ψ x)
  refine
    (weighted_affine_moment_le_of_fourier U S V A d ℓ F (fun n ↦ ψ n) B hB hU hℓ
          (Filter.Eventually.of_forall hmajor)).trans
      ?_
  rw [← hB_eq]
  dsimp only [B']
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hA hQ,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_add hK hE,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, hJ]
  have hK₀ : 0 ≤ K :=
    mul_nonneg (by linarith only [hR]) (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  exact
    mul_le_mul_of_nonneg_left
      (add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add_right htail ((U.card : ℝ) * (K * J)))
          (Nat.cast_nonneg A.card))
        (mul_le_mul_of_nonneg_left hbound
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg (α := ℝ) 2)) hK₀)))
      (Nat.cast_nonneg (α := ℝ) 3)

/-- Apply the affine moment bound to a compactly supported Schwartz cutoff.
The integer support and the admissible Poisson window are determined by the two widths. -/
theorem weighted_affine_scaled_moment_le {ι : Type*} {q r : ℕ} [NeZero q] (hr : 0 < r)
    (U : Finset ℤ) (V : Finset ι) (A : Finset (ZMod q)) (d ℓ : ι → ℤ) (F : ι → SchwartzMap ℝ ℂ)
    (f : SchwartzMap ℝ ℂ) (m : ℕ) {L M : ℝ} (hL : 0 < L) (hM₀ : 0 < M) (hq : 4 * M ≤ (q : ℝ))
    (hf : ∀ x : ℝ, 1 < |x| → f x = 0) (hM : ∀ j ∈ U, |(j : ℝ)| ≤ M) (hU : ∀ j ∈ U, j ≠ 0)
    (hℓ : ∀ b ∈ V, ℓ b ≠ 0) :
    let ψ := scaledSchwartzCutoff f hL.ne'
    let R := (q : ℝ) / (4 * M)
    let S := Finset.Icc ⌈-L⌉ ⌊L⌋
    let G (a : ZMod q) (x : ℝ) :=
      ∑ j ∈ U,
        ∑ b ∈ V,
          ∑ n ∈ S,
            ((Int.gcd (q : ℤ) (n + ((a.val : ℤ) * j + d b)) : ℂ) * ψ n) *
              F b (((j : ℝ) * x + (n : ℝ)) / (ℓ b : ℝ))
    let D := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) f x‖
    let E :=
      (2 * (q.divisors.card : ℝ) * D * L * ((q : ℝ) / L) ^ 2 * (4 * M / L) ^ m) *
        ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹
    let K := (2 * R + 1) * (((q.divisors.card : ℝ) * (L * ‖f.toLp 1‖)) ^ 2 * (V.card : ℝ))
    let J := ∑ j ∈ U, ∑ b ∈ V, |((j : ℝ) / (ℓ b : ℝ))|⁻¹ * ∫ x : ℝ, ‖F b x‖ ^ 2
    let J₁ :=
      (U.card : ℝ) *
        ∑ b ∈ V, (4 * Real.pi)⁻¹ * ((∫ x : ℝ, ‖F b x‖ ^ 2) + ∫ x : ℝ, ‖deriv (F b : ℝ → ℂ) x‖ ^ 2)
    let C :=
      ((NumberTheory.Heilbronn.divisorPowerBoundConstant r : ℝ) * (max 0 M * R + 1) +
          (NumberTheory.Heilbronn.divisorPowerBoundConstant r : ℝ) * q) ^
        (1 / (r : ℝ))
    (∑ a ∈ A, ∫ x : ℝ, ‖G a x‖ ^ 2) ≤
      3 *
        ((A.card : ℝ) * ((U.card : ℝ) * (K * J) + E ^ 2 * ((U.card : ℝ) * (V.card : ℝ)) * J) +
          ((q : ℝ) * 2 * K) * (C * (J + J₁))) := by
  intro ψ R S G D E K J J₁ C
  obtain ⟨hR, hw⟩ := poisson_window_radius_valid hM₀ hq
  have h :=
    weighted_affine_moment_le_poisson hr U S V A d ℓ F ψ m hR hw hM hU hℓ
      (scaled_cutoff_integer_support f hL hf)
  have he :
    (∫ x : ℝ, ‖iteratedDeriv (m + 2) (ψ : ℝ → ℂ) x‖) =
      L * (L ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) f x‖ :=
    integral_scaled_cutoff_deriv f (m + 2) hL
  have hnorm : ‖ψ.toLp 1‖ = L * ‖f.toLp 1‖ := norm_scaled_cutoff_toLp_one f hL
  have hE :
    (2 *
          ((q.divisors.card : ℝ) *
            (((2 * Real.pi) ^ (m + 2))⁻¹ * (∫ x : ℝ, ‖iteratedDeriv (m + 2) (ψ : ℝ → ℂ) x‖)) *
            ((q : ℝ)⁻¹ ^ (m + 2))⁻¹) *
          (((q : ℝ) / (4 * M)) ^ m)⁻¹) *
        (∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹) =
      E := by
    rw [he]
    dsimp only [E, D]
    conv_rhs =>
      arg 1; rw [mul_assoc]
    rw [← narrow_poisson_scale (q : ℝ) L M (Nat.cast_ne_zero.mpr (NeZero.ne q)) m]
    ring
  simpa only [hE, hnorm] using h

/-- Index the affine sum by independent residue labels and denominators.
The product index uses the shift given by the residue times the denominator,
as in the Fourier expansion of the affine gcd moment. -/
theorem affine_residue_denominator_sum_eq {q : ℕ} (U S B W : Finset ℤ) (F : ℤ → SchwartzMap ℝ ℂ)
    (ψ : SchwartzMap ℝ ℂ) (a : ℤ) (x : ℝ) :
    (∑ j ∈ U,
        ∑ p ∈ B ×ˢ W,
          ∑ n ∈ S,
            ((Int.gcd (q : ℤ) (n + (a * j + p.1 * p.2)) : ℂ) * ψ n) *
              F p.1 (((j : ℝ) * x + (n : ℝ)) / (p.2 : ℝ))) =
      ∑ j ∈ U,
        ∑ b ∈ B,
          ∑ d ∈ W,
            ∑ n ∈ S,
              ((Int.gcd (q : ℤ) (n + (a * j + b * d)) : ℂ) * ψ n) *
                F b (((j : ℝ) * x + (n : ℝ)) / (d : ℝ)) := by
  simp only [Finset.sum_product]

/-- An amplitude bound on a symmetric low-frequency interval gives a second
moment bound proportional to its length and to the number of residues. -/
theorem affine_low_frequency_moment_le {ι : Type*} (A : Finset ι) (G : ι → ℝ → ℂ) {X B : ℝ}
    (hX : 0 ≤ X) (hI : MeasureTheory.IntegrableOn (fun ξ ↦ ∑ a ∈ A, ‖G a ξ‖ ^ 2) (Set.Icc (-X) X))
    (hB : ∀ a ∈ A, ∀ ξ ∈ Set.Icc (-X) X, ‖G a ξ‖ ≤ B) :
    (∫ ξ in Set.Icc (-X) X, ∑ a ∈ A, ‖G a ξ‖ ^ 2) ≤ 2 * X * ((A.card : ℝ) * B ^ 2) := by
  have hfin : MeasureTheory.volume (Set.Icc (-X) X) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hle (ξ : ℝ) (hξ : ξ ∈ Set.Icc (-X) X) : (∑ a ∈ A, ‖G a ξ‖ ^ 2) ≤ (A.card : ℝ) * B ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun a ha ↦ pow_le_pow_left₀ (norm_nonneg _) (hB a ha ξ hξ) 2
  refine
    (MeasureTheory.setIntegral_mono_on hI (MeasureTheory.integrableOn_const hfin) measurableSet_Icc
          hle).trans_eq
      ?_
  rw [MeasureTheory.setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le (by linarith only [hX])]
  ring

/-- The moving window sum is measurable on a bounded frequency interval.
A finite covering window contains every contributing integer pair there. -/
private theorem affine_window_measurable_on (U : Finset ℤ) (c R X : ℝ) (P : ℤ × ℤ → Prop)
    [DecidablePred P] (g : ℝ → ℤ × ℤ → ℂ) (hg : ∀ p, Measurable (fun ξ ↦ g ξ p)) :
    MeasureTheory.AEStronglyMeasurable
      (fun ξ ↦ ∑ p ∈ affinePoissonWindow U (c * ξ) R with P p, g ξ p)
      (MeasureTheory.volume.restrict (Set.Icc (-X) X)) := by
  classical
  let W := U.biUnion fun j ↦ (shiftedFrequencyBlock 0 (|c| * X / |(j : ℝ)| + R)).image (Prod.mk j)
  let S (p : ℤ × ℤ) := {ξ : ℝ | p ∈ affinePoissonWindow U (c * ξ) R}
  have hsub (ξ : ℝ) (hξ : ξ ∈ Set.Icc (-X) X) : affinePoissonWindow U (c * ξ) R ⊆ W := by
    intro p hp
    obtain ⟨hj, hk⟩ := mem_affinePoissonWindow.mp hp
    refine Finset.mem_biUnion.mpr ⟨p.1, hj, Finset.mem_image.mpr ⟨p.2, ?_, rfl⟩⟩
    apply mem_shiftedFrequencyBlock.mpr
    rw [sub_zero]
    have ha : |(c * ξ) / (p.1 : ℝ)| ≤ |c| * X / |(p.1 : ℝ)| := by
      rw [abs_div, abs_mul]
      exact
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_le.mpr hξ) (abs_nonneg _))
          (abs_nonneg _)
    have he : (p.2 : ℝ) = ((p.2 : ℝ) - (c * ξ) / (p.1 : ℝ)) + (c * ξ) / (p.1 : ℝ) :=
      (sub_add_cancel _ _).symm
    exact
      (congrArg abs he).le.trans_lt
        ((abs_add_le _ _).trans_lt
          ((add_lt_add_of_lt_of_le (mem_shiftedFrequencyBlock.mp hk) ha).trans_eq (add_comm _ _)))
  have hm : Measurable (fun ξ ↦ ∑ p ∈ W with P p, (S p).indicator (fun η ↦ g η p) ξ) :=
    Finset.measurable_sum _ fun p _ ↦ (hg p).indicator (measurableSet_affine_window U c R p)
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with ξ hξ
  have he : ((W.filter P).filter fun p ↦ ξ ∈ S p) = (affinePoissonWindow U (c * ξ) R).filter P := by
    ext p
    simp only [S, Finset.mem_filter, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hsub ξ hξ h.1, h.2⟩, h.1⟩⟩
  simp only [Set.indicator, ← Finset.sum_filter, he]

/-- In the low-frequency integral, a slope-dependent uniform amplitude can
be summed before squaring. Filtering the dual terms preserves the same bound. -/
theorem affine_low_window_moment_le {ι : Type*} (A : Finset ι) (U : Finset ℤ) (c : ℝ)
    (P : ℤ × ℤ → Prop) [DecidablePred P] (g : ι → ℝ → ℤ × ℤ → ℂ) (B : ℤ → ℝ) {X R : ℝ} (hX : 0 ≤ X)
    (hR : 0 ≤ R) (h₀ : ∀ j, 0 ≤ B j) (hg : ∀ a p, Measurable (fun ξ ↦ g a ξ p))
    (hB : ∀ a ∈ A, ∀ ξ ∈ Set.Icc (-X) X, ∀ p ∈ affinePoissonWindow U (c * ξ) R, ‖g a ξ p‖ ≤ B p.1) :
    let G (a : ι) (ξ : ℝ) := ∑ p ∈ affinePoissonWindow U (c * ξ) R with P p, g a ξ p
    (∫ ξ in Set.Icc (-X) X, ∑ a ∈ A, ‖G a ξ‖ ^ 2) ≤
      2 * X * ((A.card : ℝ) * ((2 * R + 1) * ∑ j ∈ U, B j) ^ 2) := by
  intro G
  let K := (2 * R + 1) * ∑ j ∈ U, B j
  have hK (a : ι) (ha : a ∈ A) (ξ : ℝ) (hξ : ξ ∈ Set.Icc (-X) X) : ‖G a ξ‖ ≤ K := by
    refine
      (norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun p hp ↦ hB a ha ξ hξ p (Finset.mem_filter.mp hp).1).trans ?_)
    refine
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _ ↦ h₀ p.1)).trans
        ?_
    dsimp only [K]
    rw [sum_affinePoissonWindow, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    change (∑ _ ∈ shiftedFrequencyBlock ((c * ξ) / (j : ℝ)) R, B j) ≤ _
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (shiftedFrequencyBlock_card_le _ hR) (h₀ j)
  have hfin : MeasureTheory.volume (Set.Icc (-X) X) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hf (a : ι) (ha : a ∈ A) :
    MeasureTheory.IntegrableOn (fun ξ ↦ ‖G a ξ‖ ^ 2) (Set.Icc (-X) X) := by
    have hi := MeasureTheory.integrableOn_const (C := K ^ 2) hfin
    have hm := affine_window_measurable_on U c R X P (g a) (hg a)
    refine hi.mono' (hm.norm.pow 2) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with ξ hξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hK a ha ξ hξ) 2
  exact affine_low_frequency_moment_le A G hX (MeasureTheory.integrable_finsetSum A hf) hK

/-- Bound the low-frequency integral of the affine Poisson main sum using the
input Schwartz `L¹` norms. The predicate selects either divisibility class. -/
theorem affine_poisson_low_moment_le {ι : Type*} {q : ℕ} [NeZero q] (A : Finset (ZMod q))
    (U : Finset ℤ) (V : Finset ι) (d ℓ : ι → ℤ) (F : ι → SchwartzMap ℝ ℂ) (ψ : SchwartzMap ℝ ℂ)
    (P : ℤ × ℤ → Prop) [DecidablePred P] {X R : ℝ} (hX : 0 ≤ X) (hR : 0 ≤ R) :
    let s (j : ℤ) (b : ι) := (j : ℝ) / (ℓ b : ℝ)
    let w (j : ℤ) (b : ι) (ξ : ℝ) :=
      (|s j b|⁻¹ : ℝ) • FourierTransform.fourier (F b : ℝ → ℂ) (ξ / s j b)
    let g (a : ZMod q) (ξ : ℝ) (p : ℤ × ℤ) :=
      (((q : ℝ)⁻¹ : ℝ) • FourierTransform.fourier (ψ : ℝ → ℂ) ((p.2 : ℝ) / q - ξ / (p.1 : ℝ))) *
        gcdFourierCoefficient q p.2 *
        (∑ b ∈ V, w p.1 b ξ * ZMod.stdAddChar (-((p.2 : ZMod q) * (d b : ZMod q)))) *
        ZMod.stdAddChar (a * (-((p.1 * p.2 : ℤ) : ZMod q)))
    let G (a : ZMod q) (ξ : ℝ) := ∑ p ∈ affinePoissonWindow U ((q : ℝ) * ξ) R with P p, g a ξ p
    let B (j : ℤ) := (q.divisors.card : ℝ) * ‖ψ.toLp 1‖ * ∑ b ∈ V, |s j b|⁻¹ * ‖(F b).toLp 1‖
    (∫ ξ in Set.Icc (-X) X, ∑ a ∈ A, ‖G a ξ‖ ^ 2) ≤
      2 * X * ((A.card : ℝ) * ((2 * R + 1) * ∑ j ∈ U, B j) ^ 2) := by
  intro s w g G B
  refine affine_low_window_moment_le A U (q : ℝ) P g B hX hR ?_ ?_ ?_
  · intro j
    exact
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
        (Finset.sum_nonneg fun b _ ↦ mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (norm_nonneg _))
  · intro a p
    apply Continuous.measurable
    simp only [g, w, ← SchwartzMap.fourier_coe]
    fun_prop
  · intro a _ ξ _ p _
    have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have hq₀ := inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) q)
    have hg := mul_le_mul_of_nonneg_left (norm_gcdFourierCoefficient_le_divisors (q := q) p.2) hq₀
    rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul] at hg
    have hw (b : ι) :
      ‖w p.1 b ξ * ZMod.stdAddChar (-((p.2 : ZMod q) * (d b : ZMod q)))‖ ≤
        |s p.1 b|⁻¹ * ‖(F b).toLp 1‖ := by
      simp only [w, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one, norm_smul,
        Real.norm_eq_abs, abs_inv, abs_abs]
      rw [← SchwartzMap.fourier_coe]
      exact
        mul_le_mul_of_nonneg_left (SchwartzMap.norm_fourier_apply_le_toLp_one _ _)
          (inv_nonneg.mpr (abs_nonneg _))
    have hsum :=
      (norm_sum_le V
            (fun b ↦ w p.1 b ξ * ZMod.stdAddChar (-((p.2 : ZMod q) * (d b : ZMod q))))).trans
        (Finset.sum_le_sum fun b _ ↦ hw b)
    dsimp only [g, B]
    simp only [norm_mul, norm_smul, Real.norm_of_nonneg hq₀, ZMod.stdAddChar_apply, Circle.norm_coe,
      mul_one]
    rw [mul_right_comm ((q : ℝ)⁻¹), ← SchwartzMap.fourier_coe]
    refine
      mul_le_mul
        (mul_le_mul hg (SchwartzMap.norm_fourier_apply_le_toLp_one _ _) (norm_nonneg _)
          (Nat.cast_nonneg _))
        hsum (norm_nonneg _) ?_
    exact mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)

/-- Change variables in one dual window of the squared affine amplitude.
The Jacobian cancels one of the two inverse slope factors. -/
theorem integral_affine_dual_window_scale (H : ℝ → ℂ) {s : ℝ} (hs : s ≠ 0) (v R : ℝ) :
    let W := {ξ : ℝ | |ξ / s - v| < R}
    let I := {u : ℝ | |u - v| < R}
    (∫ ξ in W, (|s|⁻¹ * ‖H (ξ / s)‖) ^ 2) = |s|⁻¹ * ∫ u in I, ‖H u‖ ^ 2 := by
  intro W I
  have hW : MeasurableSet W :=
    measurableSet_lt (((continuous_id.div_const s).sub continuous_const).abs.measurable)
      measurable_const
  have hI : MeasurableSet I :=
    measurableSet_lt ((continuous_id.sub continuous_const).abs.measurable) measurable_const
  rw [← MeasureTheory.integral_indicator hW, ← MeasureTheory.integral_indicator hI]
  let g (u : ℝ) := I.indicator (fun u ↦ ‖H u‖ ^ 2) u
  have he (ξ : ℝ) :
    W.indicator (fun ξ ↦ (|s|⁻¹ * ‖H (ξ / s)‖) ^ 2) ξ = |s|⁻¹ ^ 2 * g (ξ * s⁻¹) := by
    have hm : ξ ∈ W ↔ ξ / s ∈ I := Iff.rfl
    rw [← div_eq_mul_inv]
    by_cases hx : ξ ∈ W
    · simp only [g, Set.indicator_of_mem hx, Set.indicator_of_mem (hm.mp hx), mul_pow]
    · simp only [g, Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun hi ↦ hx (hm.mpr hi)),
        mul_zero]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall he),
    MeasureTheory.integral_const_mul, MeasureTheory.Measure.integral_comp_inv_mul_right g s,
    smul_eq_mul, pow_two, mul_assoc |s|⁻¹ |s|⁻¹, ← mul_assoc |s|⁻¹ |s|,
    inv_mul_cancel₀ (abs_ne_zero.mpr hs), one_mul]

/-- In one dual window the coherent denominator sum retains its phases after
rescaling by the slope. Its integrand in the new variable is slope independent. -/
theorem integral_affine_dual_amplitude {ι : Type*} (V : Finset ι) (F : ι → SchwartzMap ℝ ℂ)
    (ℓ : ι → ℝ) (z : ι → ℂ) {s : ℝ} (hs : s ≠ 0) (v R : ℝ) :
    let W := {ξ : ℝ | |ξ / s - v| < R}
    let I := {u : ℝ | |u - v| < R}
    let H (u : ℝ) := ∑ b ∈ V, (|ℓ b| : ℝ) • (FourierTransform.fourier (F b : ℝ → ℂ) (ℓ b * u) * z b)
    (∫ ξ in W,
        ‖∑ b ∈ V,
              (|s|⁻¹ * |ℓ b| : ℝ) •
                (FourierTransform.fourier (F b : ℝ → ℂ) (ℓ b * (ξ / s)) * z b)‖ ^
          2) =
      |s|⁻¹ * ∫ u in I, ‖H u‖ ^ 2 := by
  intro W I H
  simpa only [H, mul_smul, ← Finset.smul_sum, norm_smul, Real.norm_eq_abs, abs_inv, abs_abs] using
    integral_affine_dual_window_scale H hs v R

/-- Poisson summation for the linearly modulated cutoff used after expanding
the coherent dual amplitude. The shift is scaled by the cutoff width. -/
theorem scaled_phase_poisson_eq (f : SchwartzMap ℝ ℂ) {L : ℝ} (hL : 0 < L) (η : ℝ) :
    (∑' n : ℤ,
        scaledSchwartzCutoff f hL.ne' n *
          Complex.exp ((2 * Real.pi * (n : ℝ) * η : ℝ) * Complex.I)) =
      (L : ℂ) * ∑' k : ℤ, FourierTransform.fourier (f : ℝ → ℂ) (L * ((k : ℝ) - η)) := by
  let W := scaledSchwartzCutoff f hL.ne'
  let phase (x : ℝ) := Complex.exp ((2 * Real.pi * x * η : ℝ) * Complex.I)
  have hg : phase.HasTemperateGrowth :=
    Complex.hasTemperateGrowth_exp_mul_I.comp
      (show (fun x : ℝ ↦ 2 * Real.pi * x * η).HasTemperateGrowth by fun_prop)
  let G := SchwartzMap.smulLeftCLM ℂ phase W
  have he : (G : ℝ → ℂ) = fun x ↦ phase x * W x := funext (SchwartzMap.smulLeftCLM_apply_apply hg W)
  have hw : (W : ℝ → ℂ) = fun x : ℝ ↦ f (L⁻¹ * x + 0) := by
    funext x
    rw [scaledSchwartzCutoff_apply, add_zero, div_eq_inv_mul]
  have hf (k : ℤ) :
    (FourierTransform.fourier G) k =
      (L : ℂ) * FourierTransform.fourier (f : ℝ → ℂ) (L * ((k : ℝ) - η)) := by
    rw [SchwartzMap.fourier_coe, he, fourier_mul_linear_phase, hw,
      fourier_comp_affine _ (inv_ne_zero hL.ne')]
    simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul,
      Complex.real_smul, abs_inv, abs_of_pos hL, inv_inv, div_inv_eq_mul, mul_comm L]
  have hp := SchwartzMap.tsum_eq_tsum_fourier G 0
  simp only [zero_add, he, hf, AddCircle.coe_zero, AddCircle.fourier_eval_zero, mul_one] at hp
  rw [← tsum_mul_left]
  refine (tsum_congr fun n ↦ ?_).trans hp
  exact mul_comm _ _

/-- Truncate the modulated cutoff's Poisson series around its real phase.
The discarded frequencies are controlled by the derivative integral of the
unscaled cutoff and the exact cutoff width. -/
theorem scaled_phase_poisson_truncation_le (f : SchwartzMap ℝ ℂ) {L R : ℝ} (hL : 0 < L) (hR : 1 ≤ R)
    (η : ℝ) (m : ℕ) :
    let g (k : ℤ) := FourierTransform.fourier (f : ℝ → ℂ) (L * ((k : ℝ) - η))
    let D := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) f x‖
    ‖(∑' n : ℤ,
            scaledSchwartzCutoff f hL.ne' n *
              Complex.exp ((2 * Real.pi * (n : ℝ) * η : ℝ) * Complex.I)) -
          (L : ℂ) * ∑ k ∈ shiftedFrequencyBlock η R, g k‖ ≤
      L *
        ((2 * (D * (L ^ (m + 2))⁻¹) * (R ^ m)⁻¹) *
          ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹) := by
  intro g D
  let H := affineSchwartz (FourierTransform.fourier f) hL.ne' (-(L * η))
  have he (k : ℤ) : H k = g k := by
    change affineSchwartz (FourierTransform.fourier f) hL.ne' (-(L * η)) k = _
    rw [affineSchwartz_apply, SchwartzMap.fourier_coe,
      show L * (k : ℝ) + -(L * η) = L * ((k : ℝ) - η) by ring]
  have hS : Summable g := by
    have hh :=
      summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num only : 1 < (2 : ℝ)))
        ((H.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
    exact hh.congr he
  rw [scaled_phase_poisson_eq f hL η, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hL.le, tsum_sub_frequency_block g hS]
  apply mul_le_mul_of_nonneg_left _ hL.le
  have h :=
    shifted_fourier_tail_le f (fun _ ↦ (1 : ℂ)) η m hL hR zero_le_one (fun _ ↦ by rw [norm_one])
  simpa only [mem_shiftedFrequencyBlock, ← not_le, ite_not, one_mul, g, D,
    SchwartzMap.fourier_coe] using h

/-- A nonnegative kernel of height at least `T` on the displacement window
dominates the short-interval mass of a nonnegative function after convolution. -/
theorem short_mass_le_affineSmooth (ψ f : ℝ → ℝ) (x : ℝ) {T R B : ℝ} (hψ : ∀ u, 0 ≤ ψ u)
    (hf : MeasureTheory.Integrable f) (hf₀ : ∀ u, 0 ≤ f u) (hm : Measurable ψ) (hB : ∀ u, ψ u ≤ B)
    (hT : ∀ u, |u| < R → T ≤ ψ u) :
    T * (∫ u in {u : ℝ | |x - u| < R}, f u) ≤ affineSmooth ψ f x := by
  let W := {u : ℝ | |x - u| < R}
  have hW : MeasurableSet W :=
    measurableSet_lt ((continuous_const.sub continuous_id).abs.measurable) measurable_const
  have hI : MeasureTheory.Integrable (fun u ↦ ψ (x - u) * f u) := by
    refine
      (hf.const_mul B).mono'
        ((hm.comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable.mul
          hf.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hψ _) (hf₀ u))]
    exact mul_le_mul_of_nonneg_right (hB _) (hf₀ u)
  rw [← MeasureTheory.integral_const_mul, affineSmooth, MeasureTheory.convolution_eq_swap]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  refine
    (MeasureTheory.setIntegral_mono_on (hf.const_mul T).integrableOn hI.integrableOn hW
          (fun u hu ↦ mul_le_mul_of_nonneg_right (hT (x - u) hu) (hf₀ u))).trans
      ?_
  exact
    MeasureTheory.setIntegral_le_integral hI
      (Filter.Eventually.of_forall fun u ↦ mul_nonneg (hψ (x - u)) (hf₀ u))

/-- Sum the short masses over one congruence class and absorb a factor of the
modulus into the gcd weight. Extending to all shifts adds nonnegative terms. -/
theorem congruence_short_mass_le_gcd_sum (q : ℕ) (S : Finset ℤ) (c : ℤ) (v : ℤ → ℝ) (ψ f : ℝ → ℝ)
    {T R B : ℝ} (hψ : ∀ u, 0 ≤ ψ u) (hf : MeasureTheory.Integrable f) (hf₀ : ∀ u, 0 ≤ f u)
    (hm : Measurable ψ) (hB : ∀ u, ψ u ≤ B) (hT : ∀ u, |u| < R → T ≤ ψ u) :
    (q : ℝ) * (∑ n ∈ S with (q : ℤ) ∣ n + c, T * (∫ u in {u : ℝ | |v n - u| < R}, f u)) ≤
      ∑ n ∈ S, (Int.gcd (q : ℤ) (n + c) : ℝ) * affineSmooth ψ f (v n) := by
  rw [Finset.mul_sum]
  refine
    (Finset.sum_le_sum fun n hn ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_)
  · have hg := Int.gcd_eq_left (Int.natCast_nonneg q) (Finset.mem_filter.mp hn).2
    have hcast : Int.gcd (q : ℤ) (n + c) = q := by exact_mod_cast hg
    rw [hcast]
    exact
      mul_le_mul_of_nonneg_left (short_mass_le_affineSmooth ψ f (v n) hψ hf hf₀ hm hB hT)
        (Nat.cast_nonneg q)
  · intro n _ _
    apply mul_nonneg (Nat.cast_nonneg _)
    rw [affineSmooth, MeasureTheory.convolution_eq_swap]
    exact MeasureTheory.integral_nonneg fun u ↦ mul_nonneg (hψ (v n - u)) (hf₀ u)

/-- The second Poisson window becomes a short interval about an affine shift.
The integer frequency `k` contributes the shift `q*k-c`, which lies in the
congruence class required by the gcd weight. -/
theorem second_poisson_window_mem {q : ℕ} [NeZero q] (c k : ℤ) (x u : ℝ) {d : ℝ} (hd : d ≠ 0)
    (R : ℝ) :
    k ∈ shiftedFrequencyBlock ((d * u - x + (c : ℝ)) / (q : ℝ)) R ↔
      |(x + (((q : ℤ) * k - c : ℤ) : ℝ)) / d - u| < (q : ℝ) * R / |d| := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h :
    (k : ℝ) - (d * u - x + (c : ℝ)) / (q : ℝ) =
      (d / (q : ℝ)) * ((x + (((q : ℤ) * k - c : ℤ) : ℝ)) / d - u) := by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    apply (mul_right_inj' hq.ne').mp
    rw [mul_sub, mul_comm (q : ℝ) ((d * u - x + (c : ℝ)) / (q : ℝ)), div_mul_cancel₀ _ hq.ne', ←
      mul_assoc, mul_comm (q : ℝ) (d / (q : ℝ)), div_mul_cancel₀ _ hq.ne', mul_sub,
      mul_comm d ((x + ((q : ℝ) * (k : ℝ) - (c : ℝ))) / d), div_mul_cancel₀ _ hd]
    ring
  rw [mem_shiftedFrequencyBlock, h, abs_mul, abs_div, abs_of_pos hq, div_mul_eq_mul_div,
    div_lt_iff₀ hq, lt_div_iff₀ (abs_pos.mpr hd), mul_comm R (q : ℝ), mul_comm |d|]

/-- The retained terms of the second Poisson expansion are bounded by counting
the nearby shifts in the required congruence class. A fixed finite shift set
may be used whenever it contains the image of the dual window. -/
theorem second_poisson_kernel_norm_le (f : SchwartzMap ℝ ℂ) {q : ℕ} [NeZero q] (S : Finset ℤ)
    (c : ℤ) (x u : ℝ) {d : ℝ} (hd : d ≠ 0) (L R : ℝ) :
    let η := (d * u - x + (c : ℝ)) / (q : ℝ)
    (∀ k ∈ shiftedFrequencyBlock η R, (q : ℤ) * k - c ∈ S) →
      ‖∑ k ∈ shiftedFrequencyBlock η R, FourierTransform.fourier (f : ℝ → ℂ) (L * ((k : ℝ) - η))‖ ≤
        ‖f.toLp 1‖ *
          ((S.filter fun n ↦ (q : ℤ) ∣ n + c ∧ |(x + (n : ℝ)) / d - u| < (q : ℝ) * R / |d|).card :
            ℝ) := by
  intro η hS
  let P := shiftedFrequencyBlock η R
  let Q := S.filter fun n ↦ (q : ℤ) ∣ n + c ∧ |(x + (n : ℝ)) / d - u| < (q : ℝ) * R / |d|
  have hcard : P.card ≤ Q.card := by
    apply Finset.card_le_card_of_injOn (fun k ↦ (q : ℤ) * k - c)
    · intro k hk
      exact
        Finset.mem_filter.mpr
          ⟨hS k hk,
            ⟨by
              rw [sub_add_cancel]; exact dvd_mul_right _ _,
              (second_poisson_window_mem c k x u hd R).mp hk⟩⟩
    · intro k _ j _ he
      exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne q)) (sub_left_inj.mp he)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ P, ‖f.toLp 1‖ := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← SchwartzMap.fourier_coe]
      exact SchwartzMap.norm_fourier_apply_le_toLp_one _ _
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm (P.card : ℝ)]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (norm_nonneg _)

/-- Integrate the retained second-Poisson kernel against a nonnegative input.
The count of nearby congruent shifts turns into short masses and then into
the gcd-twisted sum of the smoothed input. -/
theorem second_poisson_integral_le_smooth {q : ℕ} [NeZero q] (S : Finset ℤ) (c : ℤ) (x : ℝ) {d : ℝ}
    (hd : d ≠ 0) (χ : SchwartzMap ℝ ℂ) (L R : ℝ) (ψ f : ℝ → ℝ) {T B : ℝ} (hT₀ : 0 ≤ T)
    (hψ : ∀ u, 0 ≤ ψ u) (hf : MeasureTheory.Integrable f) (hf₀ : ∀ u, 0 ≤ f u) (hm : Measurable ψ)
    (hB : ∀ u, ψ u ≤ B) (hT : ∀ u, |u| < (q : ℝ) * R / |d| → T ≤ ψ u) :
    let η (u : ℝ) := (d * u - x + (c : ℝ)) / (q : ℝ)
    let v (n : ℤ) := (x + (n : ℝ)) / d
    (∀ u, f u ≠ 0 → ∀ k ∈ shiftedFrequencyBlock (η u) R, (q : ℤ) * k - c ∈ S) →
      (q : ℝ) * T *
          (∫ u : ℝ,
            f u *
              ‖∑ k ∈ shiftedFrequencyBlock (η u) R,
                  FourierTransform.fourier (χ : ℝ → ℂ) (L * ((k : ℝ) - η u))‖) ≤
        ‖χ.toLp 1‖ * ∑ n ∈ S, (Int.gcd (q : ℤ) (n + c) : ℝ) * affineSmooth ψ f (v n) := by
  intro η v hS
  let Q := S.filter fun n ↦ (q : ℤ) ∣ n + c
  let W (n : ℤ) := {u : ℝ | |v n - u| < (q : ℝ) * R / |d|}
  let g (u : ℝ) :=
    f u *
      ‖∑ k ∈ shiftedFrequencyBlock (η u) R,
          FourierTransform.fourier (χ : ℝ → ℂ) (L * ((k : ℝ) - η u))‖
  have hW (n : ℤ) : MeasurableSet (W n) :=
    measurableSet_lt ((continuous_const.sub continuous_id).abs.measurable) measurable_const
  have hi (n : ℤ) (_ : n ∈ Q) : MeasureTheory.Integrable ((W n).indicator f) := hf.indicator (hW n)
  have hle (u : ℝ) : g u ≤ ‖χ.toLp 1‖ * ∑ n ∈ Q, (W n).indicator f u := by
    by_cases hz : f u = 0
    · simp only [g, hz, zero_mul, Set.indicator, ite_self, Finset.sum_const_zero, mul_zero, le_refl]
    have hk := second_poisson_kernel_norm_le χ S c x u hd L R (hS u hz)
    let P := Q.filter fun n ↦ u ∈ W n
    have hp :
      (S.filter fun n ↦ (q : ℤ) ∣ n + c ∧ |(x + (n : ℝ)) / d - u| < (q : ℝ) * R / |d|) = P := by
      ext n
      simp only [P, Q, W, v, Finset.mem_filter, Set.mem_ofPred_eq, and_assoc]
    rw [hp] at hk
    calc
      g u ≤ f u * (‖χ.toLp 1‖ * (P.card : ℝ)) := by
        dsimp only [g, η]
        exact mul_le_mul_of_nonneg_left hk (hf₀ u)
      _ = _ := by
        simp only [Set.indicator, ← Finset.sum_filter, P, Finset.sum_const, nsmul_eq_mul]
        ring
  have h₀ (u : ℝ) : 0 ≤ g u := mul_nonneg (hf₀ u) (norm_nonneg _)
  let J (u : ℝ) := ‖χ.toLp 1‖ * ∑ n ∈ Q, (W n).indicator f u
  have hJ : MeasureTheory.Integrable J := (MeasureTheory.integrable_finsetSum Q hi).const_mul _
  have hmain : (∫ u : ℝ, g u) ≤ ∫ u : ℝ, J u :=
    MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall h₀) hJ
      (Filter.Eventually.of_forall hle)
  dsimp only [J] at hmain
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum Q hi] at hmain
  have hWi (n : ℤ) : (∫ u : ℝ, (W n).indicator f u) = ∫ u in W n, f u :=
    MeasureTheory.integral_indicator (hW n)
  simp only [hWi] at hmain
  have hmass := congruence_short_mass_le_gcd_sum q S c v ψ f hψ hf hf₀ hm hB hT
  rw [← Finset.mul_sum] at hmass
  let M := ∑ n ∈ Q, ∫ u in W n, f u
  change (q : ℝ) * (T * M) ≤ _ at hmass
  change (∫ u : ℝ, g u) ≤ ‖χ.toLp 1 MeasureTheory.volume‖ * M at hmain
  dsimp only [g] at hmain
  let C := ‖χ.toLp 1 MeasureTheory.volume‖
  have hs : (q : ℝ) * T * (C * M) = C * ((q : ℝ) * (T * M)) := by
    rw [mul_left_comm ((q : ℝ) * T), mul_assoc (q : ℝ) T]
  have hqT : 0 ≤ (q : ℝ) * T := mul_nonneg (Nat.cast_nonneg q) hT₀
  have hh := mul_le_mul_of_nonneg_left hmain hqT
  rw [hs] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hmass (norm_nonneg (χ.toLp 1 MeasureTheory.volume)))

/-- Bound the integer shifts in the second Poisson window from bounds on the
two spatial arguments. The shift cutoff is independent of the congruence offset. -/
theorem second_poisson_shift_mem {q : ℕ} [NeZero q] (c k : ℤ) (x u : ℝ) {d : ℝ} (hd : d ≠ 0) (R : ℝ)
    {X Y : ℝ} (hx : |x| ≤ X) (hu : |u| ≤ Y)
    (hk : k ∈ shiftedFrequencyBlock ((d * u - x + (c : ℝ)) / (q : ℝ)) R) :
    let N := X + |d| * Y + (q : ℝ) * R
    (q : ℤ) * k - c ∈ Finset.Icc ⌈-N⌉ ⌊N⌋ := by
  intro N
  let n : ℤ := (q : ℤ) * k - c
  have hw := (second_poisson_window_mem c k x u hd R).mp hk
  have hp := (lt_div_iff₀ (abs_pos.mpr hd)).mp hw
  rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hd] at hp
  have he : (n : ℝ) = (x + (n : ℝ) - u * d) + (u * d - x) := by ring
  have h₁ : |(n : ℝ)| ≤ N := by
    calc
      _ = |(x + (n : ℝ) - u * d) + (u * d - x)| := congrArg abs he
      _ ≤ |x + (n : ℝ) - u * d| + (|u * d| + |x|) :=
        (abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _)
      _ ≤ N := by
        rw [abs_mul, mul_comm |u|]
        have h₂ := mul_le_mul_of_nonneg_left hu (abs_nonneg d)
        dsimp only [N]
        linarith only [hp, h₂, hx]
  exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (abs_le.mp h₁).1, Int.le_floor.mpr (abs_le.mp h₁).2⟩

/-- Apply the second Poisson integral estimate with shifts bounded by the
spatial support. No separate covering assumption on the dual window is needed. -/
theorem second_poisson_supported_integral_le {q : ℕ} [NeZero q] (c : ℤ) (x : ℝ) {d : ℝ} (hd : d ≠ 0)
    (χ : SchwartzMap ℝ ℂ) (L R : ℝ) (ψ f : ℝ → ℝ) {T B X Y : ℝ} (hx : |x| ≤ X)
    (hs : ∀ u, f u ≠ 0 → |u| ≤ Y) (hT₀ : 0 ≤ T) (hψ : ∀ u, 0 ≤ ψ u)
    (hf : MeasureTheory.Integrable f) (hf₀ : ∀ u, 0 ≤ f u) (hm : Measurable ψ) (hB : ∀ u, ψ u ≤ B)
    (hT : ∀ u, |u| < (q : ℝ) * R / |d| → T ≤ ψ u) :
    let η (u : ℝ) := (d * u - x + (c : ℝ)) / (q : ℝ)
    let v (n : ℤ) := (x + (n : ℝ)) / d
    let N := X + |d| * Y + (q : ℝ) * R
    (q : ℝ) * T *
        (∫ u : ℝ,
          f u *
            ‖∑ k ∈ shiftedFrequencyBlock (η u) R,
                FourierTransform.fourier (χ : ℝ → ℂ) (L * ((k : ℝ) - η u))‖) ≤
      ‖χ.toLp 1‖ *
        ∑ n ∈ Finset.Icc ⌈-N⌉ ⌊N⌋, (Int.gcd (q : ℤ) (n + c) : ℝ) * affineSmooth ψ f (v n) := by
  intro η v N
  exact
    second_poisson_integral_le_smooth (Finset.Icc ⌈-N⌉ ⌊N⌋) c x hd χ L R ψ f hT₀ hψ hf hf₀ hm hB hT
      (fun u hu k hk ↦ second_poisson_shift_mem c k x u hd R hx (hs u hu) hk)

/-- Apply the second Poisson estimate under both spatial integrals. Bounded
support of the outer input gives one shift interval for the entire integral. -/
theorem second_poisson_double_integral_le {q : ℕ} [NeZero q] (c : ℤ) {a d : ℝ} (hd : d ≠ 0)
    (χ : SchwartzMap ℝ ℂ) (L R : ℝ) (ψ f h : ℝ → ℝ) {T B X Y : ℝ} (hh : ∀ x, 0 ≤ h x)
    (hh₂ : MeasureTheory.MemLp h 2 MeasureTheory.volume) (hX : ∀ x, h x ≠ 0 → |a * x| ≤ X)
    (hY : ∀ u, f u ≠ 0 → |u| ≤ Y) (hT₀ : 0 ≤ T) (hψ : ∀ u, 0 ≤ ψ u)
    (hf : MeasureTheory.Integrable f) (hf₀ : ∀ u, 0 ≤ f u) (hm : Measurable ψ) (hB : ∀ u, ψ u ≤ B)
    (hT : ∀ u, |u| < (q : ℝ) * R / |d| → T ≤ ψ u) :
    let η (x u : ℝ) := (d * u - a * x + (c : ℝ)) / (q : ℝ)
    let N := X + |d| * Y + (q : ℝ) * R
    let G (x : ℝ) :=
      ∑ n ∈ Finset.Icc ⌈-N⌉ ⌊N⌋,
        (Int.gcd (q : ℤ) (n + c) : ℝ) * affineSmooth ψ f ((a * x + (n : ℝ)) / d)
    let H (x : ℝ) :=
      ∫ u : ℝ,
        f u *
          ‖∑ k ∈ shiftedFrequencyBlock (η x u) R,
              FourierTransform.fourier (χ : ℝ → ℂ) (L * ((k : ℝ) - η x u))‖
    MeasureTheory.MemLp G 2 MeasureTheory.volume →
      (q : ℝ) * T * (∫ x : ℝ, h x * H x) ≤
        ‖χ.toLp 1‖ * (Real.sqrt (∫ x : ℝ, h x ^ 2) * Real.sqrt (∫ x : ℝ, G x ^ 2)) := by
  intro η N G H hG₂
  have hi : MeasureTheory.Integrable (fun x ↦ h x * G x) := hh₂.integrable_mul hG₂
  let C := ‖χ.toLp 1 MeasureTheory.volume‖
  let K := (q : ℝ) * T
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg q) hT₀
  have h₀ (x : ℝ) : 0 ≤ K * (h x * H x) :=
    mul_nonneg hK
      (mul_nonneg (hh x) (MeasureTheory.integral_nonneg fun u ↦ mul_nonneg (hf₀ u) (norm_nonneg _)))
  have hle (x : ℝ) : K * (h x * H x) ≤ C * (h x * G x) := by
    by_cases hz : h x = 0
    · rw [hz, zero_mul, zero_mul, mul_zero, mul_zero]
    have he : K * H x ≤ C * G x :=
      second_poisson_supported_integral_le c (a * x) hd χ L R ψ f (hX x hz) hY hT₀ hψ hf hf₀ hm hB
        hT
    rw [mul_left_comm K, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left he (hh x)
  have hmain :=
    MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall h₀) (hi.const_mul C)
      (Filter.Eventually.of_forall hle)
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmain
  have hG₀ (x : ℝ) : 0 ≤ G x := by
    apply Finset.sum_nonneg
    intro n _
    apply mul_nonneg (Nat.cast_nonneg _)
    rw [affineSmooth, MeasureTheory.convolution_eq_swap]
    exact MeasureTheory.integral_nonneg fun u ↦ mul_nonneg (hψ _) (hf₀ u)
  have hCS :=
    MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall hh) (Filter.Eventually.of_forall hG₀)
      (by simpa only [ENNReal.ofReal_ofNat] using hh₂)
      (by simpa only [ENNReal.ofReal_ofNat] using hG₂)
  have he : (∫ x : ℝ, h x * G x) ≤ Real.sqrt (∫ x : ℝ, h x ^ 2) * Real.sqrt (∫ x : ℝ, G x ^ 2) := by
    simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using hCS
  exact hmain.trans (mul_le_mul_of_nonneg_left he (norm_nonneg (χ.toLp 1 MeasureTheory.volume)))

/-- Combine residuewise second-Poisson estimates without paying an extra
cardinality factor. The two square roots are taken after summing both energies. -/
theorem sum_affine_sqrt_bounds {ι : Type*} (A : Finset ι) (P F G : ι → ℝ) {K C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ a ∈ A, 0 ≤ F a) (hG : ∀ a ∈ A, 0 ≤ G a)
    (h : ∀ a ∈ A, K * P a ≤ C * (Real.sqrt (F a) * Real.sqrt (G a))) :
    K * (∑ a ∈ A, P a) ≤ C * (Real.sqrt (∑ a ∈ A, F a) * Real.sqrt (∑ a ∈ A, G a)) := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hC
  have hf : (∑ a ∈ A, Real.sqrt (F a) ^ 2) = ∑ a ∈ A, F a :=
    Finset.sum_congr rfl fun a ha ↦ Real.sq_sqrt (hF a ha)
  have hg : (∑ a ∈ A, Real.sqrt (G a) ^ 2) = ∑ a ∈ A, G a :=
    Finset.sum_congr rfl fun a ha ↦ Real.sq_sqrt (hG a ha)
  simpa only [hf, hg] using
    Real.sum_mul_le_sqrt_mul_sqrt A (fun a ↦ Real.sqrt (F a)) (fun a ↦ Real.sqrt (G a))

/-- Sum the second-Poisson double integrals over outer residues with a common
support cutoff. The smoothing term is the full residue second moment. -/
theorem second_poisson_residue_moment_le {ι : Type*} {q : ℕ} [NeZero q] (A : Finset ι) (c : ι → ℤ)
    {a d : ℝ} (hd : d ≠ 0) (χ : SchwartzMap ℝ ℂ) (L R : ℝ) (ψ f : ℝ → ℝ) (h : ι → ℝ → ℝ)
    {T B X Y : ℝ} (hh : ∀ b ∈ A, ∀ x, 0 ≤ h b x)
    (hh₂ : ∀ b ∈ A, MeasureTheory.MemLp (h b) 2 MeasureTheory.volume)
    (hX : ∀ b ∈ A, ∀ x, h b x ≠ 0 → |a * x| ≤ X) (hY : ∀ u, f u ≠ 0 → |u| ≤ Y) (hT₀ : 0 ≤ T)
    (hψ : ∀ u, 0 ≤ ψ u) (hf : MeasureTheory.Integrable f) (hf₀ : ∀ u, 0 ≤ f u) (hm : Measurable ψ)
    (hB : ∀ u, ψ u ≤ B) (hT : ∀ u, |u| < (q : ℝ) * R / |d| → T ≤ ψ u) :
    let η (b : ι) (x u : ℝ) := (d * u - a * x + (c b : ℝ)) / (q : ℝ)
    let N := X + |d| * Y + (q : ℝ) * R
    let G (b : ι) (x : ℝ) :=
      ∑ n ∈ Finset.Icc ⌈-N⌉ ⌊N⌋,
        (Int.gcd (q : ℤ) (n + c b) : ℝ) * affineSmooth ψ f ((a * x + (n : ℝ)) / d)
    let H (b : ι) (x : ℝ) :=
      ∫ u : ℝ,
        f u *
          ‖∑ k ∈ shiftedFrequencyBlock (η b x u) R,
              FourierTransform.fourier (χ : ℝ → ℂ) (L * ((k : ℝ) - η b x u))‖
    (∀ b ∈ A, MeasureTheory.MemLp (G b) 2 MeasureTheory.volume) →
      (q : ℝ) * T * (∑ b ∈ A, ∫ x : ℝ, h b x * H b x) ≤
        ‖χ.toLp 1‖ *
          (Real.sqrt (∑ b ∈ A, ∫ x : ℝ, h b x ^ 2) * Real.sqrt (∑ b ∈ A, ∫ x : ℝ, G b x ^ 2)) := by
  intro η N G H hG
  refine
    sum_affine_sqrt_bounds A (fun b ↦ ∫ x : ℝ, h b x * H b x) (fun b ↦ ∫ x : ℝ, h b x ^ 2)
      (fun b ↦ ∫ x : ℝ, G b x ^ 2) (norm_nonneg (χ.toLp 1 MeasureTheory.volume))
      (fun _ _ ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
      (fun _ _ ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _) ?_
  intro b hb
  exact
    second_poisson_double_integral_le (c b) hd χ L R ψ f (h b) (hh b hb) (hh₂ b hb) (hX b hb) hY hT₀
      hψ hf hf₀ hm hB hT (hG b hb)

/-- Integrate residuewise majorants and then take Cauchy–Schwarz in the
residue index. A sum of inner contributions may be used as either integrand. -/
theorem affine_residue_integral_cs {ι : Type*} (A : Finset ι) (h H G : ι → ℝ → ℝ) {K C : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hh : ∀ b ∈ A, ∀ x, 0 ≤ h b x) (hH : ∀ b ∈ A, ∀ x, 0 ≤ H b x)
    (hG : ∀ b ∈ A, ∀ x, 0 ≤ G b x) (hh₂ : ∀ b ∈ A, MeasureTheory.MemLp (h b) 2 MeasureTheory.volume)
    (hG₂ : ∀ b ∈ A, MeasureTheory.MemLp (G b) 2 MeasureTheory.volume)
    (hle : ∀ b ∈ A, ∀ x, h b x ≠ 0 → K * H b x ≤ C * G b x) :
    K * (∑ b ∈ A, ∫ x : ℝ, h b x * H b x) ≤
      C * (Real.sqrt (∑ b ∈ A, ∫ x : ℝ, h b x ^ 2) * Real.sqrt (∑ b ∈ A, ∫ x : ℝ, G b x ^ 2)) := by
  refine
    sum_affine_sqrt_bounds A _ _ _ hC
      (fun b _ ↦ MeasureTheory.integral_nonneg fun x ↦ sq_nonneg (h b x))
      (fun b _ ↦ MeasureTheory.integral_nonneg fun x ↦ sq_nonneg (G b x)) ?_
  intro b hb
  have hi : MeasureTheory.Integrable (fun x ↦ h b x * G b x) := (hh₂ b hb).integrable_mul (hG₂ b hb)
  have hp (x : ℝ) : K * (h b x * H b x) ≤ C * (h b x * G b x) := by
    by_cases hz : h b x = 0
    · simp only [hz, zero_mul, mul_zero, le_refl]
    rw [mul_left_comm K, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hle b hb x hz) (hh b hb x)
  have hmain :=
    MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg hK (mul_nonneg (hh b hb x) (hH b hb x)))
      (hi.const_mul C) (Filter.Eventually.of_forall hp)
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmain
  have hCS :=
    MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall (hh b hb)) (Filter.Eventually.of_forall (hG b hb))
      (by simpa only [ENNReal.ofReal_ofNat] using hh₂ b hb)
      (by simpa only [ENNReal.ofReal_ofNat] using hG₂ b hb)
  exact
    hmain.trans
      (mul_le_mul_of_nonneg_left (by simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using hCS) hC)

/-- An integrable, bounded nonnegative kernel gives an integrable and bounded
affine pullback of the smoothed input. In particular the pullback belongs to L². -/
theorem affineSmooth_comp_memLp_two (ψ f : ℝ → ℝ) {s : ℝ} (hs : s ≠ 0) (z : ℝ) {B : ℝ}
    (hψ : MeasureTheory.Integrable ψ) (hψ₀ : ∀ u, 0 ≤ ψ u) (hψB : ∀ u, ψ u ≤ B)
    (hf : MeasureTheory.Integrable f) (hf₀ : ∀ u, 0 ≤ f u) :
    MeasureTheory.MemLp (fun x ↦ affineSmooth ψ f (s * x + z)) 2 MeasureTheory.volume := by
  let g := affineSmooth ψ f
  let G (x : ℝ) := g (s * x + z)
  have hg : MeasureTheory.Integrable g :=
    hψ.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf
  have hz : MeasureTheory.Integrable (fun x ↦ g (x + z)) := by
    simpa only [add_comm] using hg.comp_add_left z
  have hG : MeasureTheory.Integrable G :=
    (MeasureTheory.integrable_comp_mul_left_iff (fun x ↦ g (x + z)) hs).mpr hz
  have h₀ (u : ℝ) : 0 ≤ g u := by
    dsimp only [g, affineSmooth]
    rw [MeasureTheory.convolution_eq_swap]
    exact MeasureTheory.integral_nonneg fun x ↦ mul_nonneg (hψ₀ _) (hf₀ x)
  have hle (u : ℝ) : g u ≤ B * ∫ x : ℝ, f x := by
    dsimp only [g, affineSmooth]
    rw [MeasureTheory.convolution_eq_swap, ← MeasureTheory.integral_const_mul]
    exact
      MeasureTheory.integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun x ↦ mul_nonneg (hψ₀ _) (hf₀ x)) (hf.const_mul B)
        (Filter.Eventually.of_forall fun x ↦ mul_le_mul_of_nonneg_right (hψB (u - x)) (hf₀ x))
  apply (MeasureTheory.memLp_two_iff_integrable_sq hG.aestronglyMeasurable).mpr
  refine
    (hG.const_mul (B * ∫ x : ℝ, f x)).mono' (hG.aestronglyMeasurable.pow 2)
      (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_mul_of_nonneg_right (hle (s * x + z)) (h₀ (s * x + z))

/-- Truncate the second Poisson sum for any positive radius, including
radii below one. The correction to the quadratic envelope is explicit. -/
theorem scaled_phase_poisson_truncation_le_pos (f : SchwartzMap ℝ ℂ) {L R : ℝ} (hL : 0 < L)
    (hR : 0 < R) (η : ℝ) (m : ℕ) :
    let g (k : ℤ) := FourierTransform.fourier (f : ℝ → ℂ) (L * ((k : ℝ) - η))
    let D := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) f x‖
    ‖(∑' n : ℤ,
            scaledSchwartzCutoff f hL.ne' n *
              Complex.exp ((2 * Real.pi * (n : ℝ) * η : ℝ) * Complex.I)) -
          (L : ℂ) * ∑ k ∈ shiftedFrequencyBlock η R, g k‖ ≤
      L *
        (((1 + (R ^ 2)⁻¹) * (D * (L ^ (m + 2))⁻¹) * (R ^ m)⁻¹) *
          ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹) := by
  intro g D
  let H := affineSchwartz (FourierTransform.fourier f) hL.ne' (-(L * η))
  have he (k : ℤ) : H k = g k := by
    change affineSchwartz (FourierTransform.fourier f) hL.ne' (-(L * η)) k = _
    rw [affineSchwartz_apply, SchwartzMap.fourier_coe,
      show L * (k : ℝ) + -(L * η) = L * ((k : ℝ) - η) by ring]
  have hS : Summable g := by
    have hh :=
      summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num only : 1 < (2 : ℝ)))
        ((H.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
    exact hh.congr he
  rw [scaled_phase_poisson_eq f hL η, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hL.le, tsum_sub_frequency_block g hS]
  apply mul_le_mul_of_nonneg_left _ hL.le
  have h :=
    shifted_fourier_tail_le_pos f (fun _ ↦ (1 : ℂ)) η m hL hR zero_le_one (fun _ ↦ by rw [norm_one])
  simpa only [mem_shiftedFrequencyBlock, ← not_le, ite_not, one_mul, g, D,
    SchwartzMap.fourier_coe] using h

/-- Bound the original finite phase sum by the nearby congruent shifts and a
uniform Fourier tail. Both cutoffs can be chosen directly from the two supports. -/
theorem second_poisson_finite_phase_le {q : ℕ} [NeZero q] (χ : SchwartzMap ℝ ℂ) {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hχ : ∀ x : ℝ, 1 < |x| → χ x = 0) (m : ℕ) (c : ℤ) (x u : ℝ)
    {d X Y : ℝ} (hd : d ≠ 0) (hx : |x| ≤ X) (hu : |u| ≤ Y) :
    let η := (d * u - x + (c : ℝ)) / (q : ℝ)
    let N := X + |d| * Y + (q : ℝ) * R
    let S := Finset.Icc ⌈-N⌉ ⌊N⌋
    let P := S.filter fun n ↦ (q : ℤ) ∣ n + c ∧ |(x + (n : ℝ)) / d - u| < (q : ℝ) * R / |d|
    let D := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ y : ℝ, ‖iteratedDeriv (m + 2) χ y‖
    let E :=
      L *
        (((1 + (R ^ 2)⁻¹) * (D * (L ^ (m + 2))⁻¹) * (R ^ m)⁻¹) *
          ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹)
    ‖∑ n ∈ Finset.Icc ⌈-L⌉ ⌊L⌋,
          scaledSchwartzCutoff χ hL.ne' n *
            Complex.exp ((2 * Real.pi * (n : ℝ) * η : ℝ) * Complex.I)‖ ≤
      L * (‖χ.toLp 1‖ * (P.card : ℝ)) + E := by
  intro η N S P D E
  let g (n : ℤ) :=
    scaledSchwartzCutoff χ hL.ne' n * Complex.exp ((2 * Real.pi * (n : ℝ) * η : ℝ) * Complex.I)
  let K :=
    (L : ℂ) *
      ∑ k ∈ shiftedFrequencyBlock η R, FourierTransform.fourier (χ : ℝ → ℂ) (L * ((k : ℝ) - η))
  have ht : ‖(∑' n, g n) - K‖ ≤ E := scaled_phase_poisson_truncation_le_pos χ hL hR η m
  have hs : ‖K‖ ≤ L * (‖χ.toLp 1‖ * (P.card : ℝ)) := by
    dsimp only [K]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le]
    exact
      mul_le_mul_of_nonneg_left
        (second_poisson_kernel_norm_le χ S c x u hd L R
          (fun k hk ↦ second_poisson_shift_mem c k x u hd R hx hu hk))
        hL.le
  have he : (∑' n, g n) = ∑ n ∈ Finset.Icc ⌈-L⌉ ⌊L⌋, g n :=
    tsum_eq_sum fun n hn ↦ by
      dsimp only [g]
      rw [scaled_cutoff_integer_support χ hL hχ n hn, zero_mul]
  rw [he] at ht
  have h := norm_add_le K ((∑ n ∈ Finset.Icc ⌈-L⌉ ⌊L⌋, g n) - K)
  rw [add_sub_cancel] at h
  exact h.trans (add_le_add hs ht)

/-- Integrate a congruent-shift count and a uniform remainder against a
nonnegative input. The remainder contributes its size times the input mass. -/
theorem integral_congruent_count_add_le {ι : Type*} (S : Finset ι) (W : ι → Set ℝ)
    (hm : ∀ i ∈ S, MeasurableSet (W i)) (f K : ℝ → ℝ) (C E : ℝ) (hf : MeasureTheory.Integrable f)
    (hf₀ : ∀ x, 0 ≤ f x) (hK : ∀ x, 0 ≤ K x)
    (hle : ∀ x, f x ≠ 0 → K x ≤ C * (∑ i ∈ S, (W i).indicator (fun _ ↦ (1 : ℝ)) x) + E) :
    (∫ x : ℝ, f x * K x) ≤ C * (∑ i ∈ S, ∫ x in W i, f x) + E * ∫ x : ℝ, f x := by
  let U (x : ℝ) := ∑ i ∈ S, (W i).indicator f x
  have hi (i : ι) (hi : i ∈ S) := hf.indicator (hm i hi)
  have hU : MeasureTheory.Integrable U := MeasureTheory.integrable_finsetSum S hi
  have hle' (x : ℝ) : f x * K x ≤ C * U x + E * f x := by
    by_cases hz : f x = 0
    · simp only [U, hz, Set.indicator, ite_self, Finset.sum_const_zero, mul_zero, zero_mul,
        add_zero, le_refl]
    refine (mul_le_mul_of_nonneg_left (hle x hz) (hf₀ x)).trans_eq ?_
    have hterm (i : ι) : f x * (W i).indicator (fun _ ↦ (1 : ℝ)) x = (W i).indicator f x := by
      classical
      by_cases hx : x ∈ W i
      · simp only [Set.indicator_of_mem hx, mul_one]
      · simp only [Set.indicator_of_notMem hx, mul_zero]
    simp only [U, mul_add, mul_left_comm (f x) C, Finset.mul_sum, hterm, mul_comm (f x) E]
  have hb :=
    MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg (hf₀ x) (hK x))
      ((hU.const_mul C).add (hf.const_mul E)) (Filter.Eventually.of_forall hle')
  simp only [Pi.add_apply] at hb
  rw [MeasureTheory.integral_add (hU.const_mul C) (hf.const_mul E),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hb
  dsimp only [U] at hb
  rw [MeasureTheory.integral_finsetSum S hi] at hb
  refine hb.trans_eq (congrArg (fun v ↦ C * v + E * ∫ x : ℝ, f x) ?_)
  exact Finset.sum_congr rfl fun i hi ↦ MeasureTheory.integral_indicator (hm i hi)

/-- The full finite phase sum, integrated against a supported nonnegative
input, is bounded by the smoothed affine sum plus the mass times the tail. -/
theorem second_poisson_phase_integral_le {q : ℕ} [NeZero q] (χ : SchwartzMap ℝ ℂ) {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hχ : ∀ x : ℝ, 1 < |x| → χ x = 0) (m : ℕ) (c : ℤ) (x : ℝ)
    {d X Y T B : ℝ} (hd : d ≠ 0) (hx : |x| ≤ X) (ψ f : ℝ → ℝ) (hs : ∀ u, f u ≠ 0 → |u| ≤ Y)
    (hT₀ : 0 ≤ T) (hψ : ∀ u, 0 ≤ ψ u) (hf : MeasureTheory.Integrable f) (hf₀ : ∀ u, 0 ≤ f u)
    (hm : Measurable ψ) (hB : ∀ u, ψ u ≤ B) (hT : ∀ u, |u| < (q : ℝ) * R / |d| → T ≤ ψ u) :
    let N := X + |d| * Y + (q : ℝ) * R
    let S := Finset.Icc ⌈-N⌉ ⌊N⌋
    let D := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ y : ℝ, ‖iteratedDeriv (m + 2) χ y‖
    let E :=
      L *
        (((1 + (R ^ 2)⁻¹) * (D * (L ^ (m + 2))⁻¹) * (R ^ m)⁻¹) *
          ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹)
    let η (u : ℝ) := (d * u - x + (c : ℝ)) / (q : ℝ)
    let K (u : ℝ) :=
      ‖∑ n ∈ Finset.Icc ⌈-L⌉ ⌊L⌋,
          scaledSchwartzCutoff χ hL.ne' n *
            Complex.exp ((2 * Real.pi * (n : ℝ) * η u : ℝ) * Complex.I)‖
    (q : ℝ) * T * (∫ u : ℝ, f u * K u) ≤
      (L * ‖χ.toLp 1‖) *
          (∑ n ∈ S, (Int.gcd (q : ℤ) (n + c) : ℝ) * affineSmooth ψ f ((x + (n : ℝ)) / d)) +
        ((q : ℝ) * T * E) * ∫ u : ℝ, f u := by
  intro N S D E η K
  let C := L * ‖χ.toLp 1 MeasureTheory.volume‖
  let Q := S.filter fun n ↦ (q : ℤ) ∣ n + c
  let v (n : ℤ) := (x + (n : ℝ)) / d
  let W (n : ℤ) := {u : ℝ | |v n - u| < (q : ℝ) * R / |d|}
  have hW (n : ℤ) : MeasurableSet (W n) :=
    measurableSet_lt ((continuous_const.sub continuous_id).abs.measurable) measurable_const
  have hle (u : ℝ) (hu : f u ≠ 0) :
    K u ≤ C * (∑ n ∈ Q, (W n).indicator (fun _ ↦ (1 : ℝ)) u) + E := by
    have hp := second_poisson_finite_phase_le (q := q) χ hL hR hχ m c x u hd hx (hs u hu)
    let P := Q.filter fun n ↦ u ∈ W n
    have he :
      (S.filter fun n ↦ (q : ℤ) ∣ n + c ∧ |(x + (n : ℝ)) / d - u| < (q : ℝ) * R / |d|) = P := by
      ext n
      simp only [P, Q, W, v, Finset.mem_filter, Set.mem_ofPred_eq, and_assoc]
    have hcount : (∑ n ∈ Q, (W n).indicator (fun _ ↦ (1 : ℝ)) u) = (P.card : ℝ) := by
      simp only [Set.indicator, ← Finset.sum_filter, P, Finset.sum_const, nsmul_eq_mul, mul_one]
    dsimp only [C]
    rw [hcount, ← he, mul_assoc]
    exact hp
  have hi :=
    integral_congruent_count_add_le Q W (fun n _ ↦ hW n) f K C E hf hf₀ (fun _ ↦ norm_nonneg _) hle
  have hmass := congruence_short_mass_le_gcd_sum q S c v ψ f hψ hf hf₀ hm hB hT
  rw [← Finset.mul_sum] at hmass
  let U := ∑ n ∈ Q, ∫ u in W n, f u
  let F := ∫ u : ℝ, f u
  let Z := ∑ n ∈ S, (Int.gcd (q : ℤ) (n + c) : ℝ) * affineSmooth ψ f (v n)
  change (q : ℝ) * (T * U) ≤ Z at hmass
  change (∫ u : ℝ, f u * K u) ≤ C * U + E * F at hi
  change (q : ℝ) * T * (∫ u : ℝ, f u * K u) ≤ C * Z + ((q : ℝ) * T * E) * F
  refine (mul_le_mul_of_nonneg_left hi (mul_nonneg (Nat.cast_nonneg q) hT₀)).trans ?_
  rw [mul_add, mul_left_comm ((q : ℝ) * T) C, mul_assoc (q : ℝ) T U, ← mul_assoc ((q : ℝ) * T) E F]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hmass (mul_nonneg hL.le (norm_nonneg _))) _

/-- Integrate the two terms of a residuewise majorant. Cauchy–Schwarz acts
on the smoothed term and the constant remainder is charged to the input mass. -/
theorem affine_residue_integral_cs_add {ι : Type*} (A : Finset ι) (h H G : ι → ℝ → ℝ) {K C E : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hh : ∀ b ∈ A, ∀ x, 0 ≤ h b x) (hH : ∀ b ∈ A, ∀ x, 0 ≤ H b x)
    (hG : ∀ b ∈ A, ∀ x, 0 ≤ G b x) (hh₁ : ∀ b ∈ A, MeasureTheory.Integrable (h b))
    (hh₂ : ∀ b ∈ A, MeasureTheory.MemLp (h b) 2 MeasureTheory.volume)
    (hG₂ : ∀ b ∈ A, MeasureTheory.MemLp (G b) 2 MeasureTheory.volume)
    (hle : ∀ b ∈ A, ∀ x, h b x ≠ 0 → K * H b x ≤ C * G b x + E) :
    K * (∑ b ∈ A, ∫ x : ℝ, h b x * H b x) ≤
      C * (Real.sqrt (∑ b ∈ A, ∫ x : ℝ, h b x ^ 2) * Real.sqrt (∑ b ∈ A, ∫ x : ℝ, G b x ^ 2)) +
        E * (∑ b ∈ A, ∫ x : ℝ, h b x) := by
  let P (b : ι) := K * (∫ x : ℝ, h b x * H b x) - E * (∫ x : ℝ, h b x)
  have hp (b : ι) (hb : b ∈ A) :
    1 * P b ≤ C * (Real.sqrt (∫ x : ℝ, h b x ^ 2) * Real.sqrt (∫ x : ℝ, G b x ^ 2)) := by
    have hi : MeasureTheory.Integrable (fun x ↦ C * (h b x * G b x)) :=
      ((hh₂ b hb).integrable_mul (hG₂ b hb)).const_mul C
    have hj : MeasureTheory.Integrable (fun x ↦ E * h b x) := (hh₁ b hb).const_mul E
    have ht (x : ℝ) : K * (h b x * H b x) ≤ C * (h b x * G b x) + E * h b x := by
      by_cases hz : h b x = 0
      · simp only [hz, zero_mul, mul_zero, add_zero, le_refl]
      rw [mul_left_comm K, mul_left_comm C, mul_comm E, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hle b hb x hz) (hh b hb x)
    have hmain :=
      MeasureTheory.integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun x ↦ mul_nonneg hK (mul_nonneg (hh b hb x) (hH b hb x)))
        (hi.add hj) (Filter.Eventually.of_forall ht)
    simp only [Pi.add_apply] at hmain
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hi hj,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmain
    have hCS :=
      MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Filter.Eventually.of_forall (hh b hb)) (Filter.Eventually.of_forall (hG b hb))
        (by simpa only [ENNReal.ofReal_ofNat] using hh₂ b hb)
        (by simpa only [ENNReal.ofReal_ofNat] using hG₂ b hb)
    rw [one_mul]
    exact
      (sub_le_iff_le_add.mpr hmain).trans
        (mul_le_mul_of_nonneg_left (by simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using hCS) hC)
  have hsum :=
    sum_affine_sqrt_bounds A P (fun b ↦ ∫ x : ℝ, h b x ^ 2) (fun b ↦ ∫ x : ℝ, G b x ^ 2) hC
      (fun b _ ↦ MeasureTheory.integral_nonneg fun x ↦ sq_nonneg (h b x))
      (fun b _ ↦ MeasureTheory.integral_nonneg fun x ↦ sq_nonneg (G b x)) hp
  simp only [one_mul, P, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  exact sub_le_iff_le_add.mp hsum

/-- Combine the full finite phase integrals and then apply Cauchy–Schwarz.
The uniform second-Poisson remainder is charged to the product of the input masses. -/
theorem second_poisson_family_moment_le {ι κ : Type*} {q : ℕ} [NeZero q] (A : Finset ι)
    (V : Finset κ) (c : ι → κ → ℤ) (a : ι → ℝ) (d : κ → ℝ) (ha : ∀ b ∈ A, a b ≠ 0)
    (hd : ∀ p ∈ V, d p ≠ 0) (χ : SchwartzMap ℝ ℂ) {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    (hχ : ∀ x : ℝ, 1 < |x| → χ x = 0) (m : ℕ) (ψ : ℝ → ℝ) (f : κ → ℝ → ℝ) (h : ι → ℝ → ℝ)
    (X Y : κ → ℝ) {T B : ℝ} (hh : ∀ b ∈ A, ∀ x, 0 ≤ h b x)
    (hh₁ : ∀ b ∈ A, MeasureTheory.Integrable (h b))
    (hh₂ : ∀ b ∈ A, MeasureTheory.MemLp (h b) 2 MeasureTheory.volume)
    (hX : ∀ b ∈ A, ∀ p ∈ V, ∀ x, h b x ≠ 0 → |a b * x| ≤ X p)
    (hY : ∀ p ∈ V, ∀ u, f p u ≠ 0 → |u| ≤ Y p) (hT₀ : 0 ≤ T) (hψI : MeasureTheory.Integrable ψ)
    (hψ : ∀ u, 0 ≤ ψ u) (hf : ∀ p ∈ V, MeasureTheory.Integrable (f p))
    (hf₀ : ∀ p ∈ V, ∀ u, 0 ≤ f p u) (hm : Measurable ψ) (hB : ∀ u, ψ u ≤ B)
    (hT : ∀ p ∈ V, ∀ u, |u| < (q : ℝ) * R / |d p| → T ≤ ψ u) :
    let η (b : ι) (p : κ) (x u : ℝ) := (d p * u - a b * x + (c b p : ℝ)) / (q : ℝ)
    let N (p : κ) := X p + |d p| * Y p + (q : ℝ) * R
    let g (b : ι) (p : κ) (x : ℝ) :=
      ∑ n ∈ Finset.Icc ⌈-N p⌉ ⌊N p⌋,
        (Int.gcd (q : ℤ) (n + c b p) : ℝ) * affineSmooth ψ (f p) ((a b * x + (n : ℝ)) / d p)
    let D := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ y : ℝ, ‖iteratedDeriv (m + 2) χ y‖
    let E :=
      L *
        (((1 + (R ^ 2)⁻¹) * (D * (L ^ (m + 2))⁻¹) * (R ^ m)⁻¹) *
          ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹)
    let e (b : ι) (p : κ) (x : ℝ) :=
      ∫ u : ℝ,
        f p u *
          ‖∑ n ∈ Finset.Icc ⌈-L⌉ ⌊L⌋,
              scaledSchwartzCutoff χ hL.ne' n *
                Complex.exp ((2 * Real.pi * (n : ℝ) * η b p x u : ℝ) * Complex.I)‖
    let G (b : ι) (x : ℝ) := ∑ p ∈ V, g b p x
    (q : ℝ) * T * (∑ b ∈ A, ∫ x : ℝ, h b x * ∑ p ∈ V, e b p x) ≤
      (L * ‖χ.toLp 1‖) *
          (Real.sqrt (∑ b ∈ A, ∫ x : ℝ, h b x ^ 2) * Real.sqrt (∑ b ∈ A, ∫ x : ℝ, G b x ^ 2)) +
        (∑ p ∈ V, ((q : ℝ) * T * E) * ∫ u : ℝ, f p u) * (∑ b ∈ A, ∫ x : ℝ, h b x) := by
  intro η N g D E e G
  have hG (b : ι) (hb : b ∈ A) : MeasureTheory.MemLp (G b) 2 MeasureTheory.volume := by
    refine
      MeasureTheory.memLp_finsetSum V fun p hp ↦
        MeasureTheory.memLp_finsetSum (Finset.Icc ⌈-N p⌉ ⌊N p⌋) fun n _ ↦ ?_
    have hg :=
      affineSmooth_comp_memLp_two ψ (f p) (div_ne_zero (ha b hb) (hd p hp)) ((n : ℝ) / d p) hψI hψ
        hB (hf p hp) (hf₀ p hp)
    simpa only [div_mul_eq_mul_div, ← add_div] using hg.const_mul (Int.gcd (q : ℤ) (n + c b p) : ℝ)
  refine
    affine_residue_integral_cs_add A h (fun b x ↦ ∑ p ∈ V, e b p x) G
      (mul_nonneg (Nat.cast_nonneg q) hT₀)
      (mul_nonneg hL.le (norm_nonneg (χ.toLp 1 MeasureTheory.volume))) hh ?_ ?_ hh₁ hh₂ hG ?_
  · intro b _ x
    exact
      Finset.sum_nonneg fun p hp ↦
        MeasureTheory.integral_nonneg fun u ↦ mul_nonneg (hf₀ p hp u) (norm_nonneg _)
  · intro b _ x
    refine Finset.sum_nonneg fun p hp ↦ Finset.sum_nonneg fun n _ ↦ ?_
    apply mul_nonneg (Nat.cast_nonneg _)
    rw [affineSmooth, MeasureTheory.convolution_eq_swap]
    exact MeasureTheory.integral_nonneg fun u ↦ mul_nonneg (hψ _) (hf₀ p hp u)
  · intro b hb x hx
    dsimp only [G]
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact
      Finset.sum_le_sum fun p hp ↦
        second_poisson_phase_integral_le χ hL hR hχ m (c b p) (a b * x) (hd p hp)
          (hX b hb p hp x hx) ψ (f p) (hY p hp) hT₀ hψ (hf p hp) (hf₀ p hp) hm hB (hT p hp)

/-- Expand a finite sum of paired Fourier samples as a double spatial
integral. The kernel is a finite sum of exponentials with the two phases added. -/
theorem fourier_pair_sum_eq_integral {ι : Type*} (S : Finset ι) (c : ι → ℂ) (a b : ι → ℝ)
    (f g : ℝ → ℂ) (hf : MeasureTheory.Integrable f) (hg : MeasureTheory.Integrable g) :
    (∑ n ∈ S, c n * (FourierTransform.fourier f (a n) * FourierTransform.fourier g (b n))) =
      ∫ x : ℝ,
        f x *
          ∫ y : ℝ,
            g y *
              ∑ n ∈ S,
                c n * Complex.exp ((-2 * Real.pi * (x * a n + y * b n) : ℝ) * Complex.I) := by
  let e (u t : ℝ) := Complex.exp ((-2 * Real.pi * u * t : ℝ) * Complex.I)
  have hI (h : ℝ → ℂ) (hh : MeasureTheory.Integrable h) (t : ℝ) :
    MeasureTheory.Integrable (fun x ↦ e x t * h x) := by
    have he : Continuous (fun x ↦ e x t) := by
      dsimp only [e]
      fun_prop
    refine
      hh.norm.mono' (he.aestronglyMeasurable.mul hh.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hF (h : ℝ → ℂ) (t : ℝ) : FourierTransform.fourier h t = ∫ x : ℝ, e x t * h x := by
    simp only [e, Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  have hphase (x y : ℝ) (n : ι) :
    Complex.exp ((-2 * Real.pi * (x * a n + y * b n) : ℝ) * Complex.I) = e x (a n) * e y (b n) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [hphase, Finset.mul_sum]
  have hinner (x : ℝ) (n : ι) (_ : n ∈ S) :
    MeasureTheory.Integrable (fun y ↦ g y * (c n * (e x (a n) * e y (b n)))) := by
    have he (y : ℝ) :
      g y * (c n * (e x (a n) * e y (b n))) = (c n * e x (a n)) * (e y (b n) * g y) := by ring
    simpa only [he] using (hI g hg (b n)).const_mul (c n * e x (a n))
  simp_rw [MeasureTheory.integral_finsetSum S (hinner _), Finset.mul_sum]
  have houter (n : ι) (_ : n ∈ S) :
    MeasureTheory.Integrable (fun x ↦ f x * ∫ y : ℝ, g y * (c n * (e x (a n) * e y (b n)))) := by
    have he (x : ℝ) :
      (∫ y : ℝ, g y * (c n * (e x (a n) * e y (b n)))) =
        (c n * e x (a n)) * FourierTransform.fourier g (b n) := by
      rw [hF, ← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
    simp only [he]
    refine
      ((hI f hf (a n)).const_mul (c n * FourierTransform.fourier g (b n))).congr
        (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    ring
  rw [MeasureTheory.integral_finsetSum S houter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hF f (a n), ← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [hF g (b n)]
  dsimp only
  have he (y : ℝ) :
    g y * (c n * (e x (a n) * e y (b n))) = (c n * e x (a n)) * (e y (b n) * g y) := by ring
  simp only [he, MeasureTheory.integral_const_mul]
  ring

/-- For the affine samples of the second Poisson step, separate the continuous
phase from the finite lattice phase. The latter has the displacement divided by q. -/
theorem affine_fourier_pair_phase_eq (S : Finset ℤ) (w : ℤ → ℂ) (q c d l t : ℝ) (f g : ℝ → ℂ)
    (hf : MeasureTheory.Integrable f) (hg : MeasureTheory.Integrable g) :
    (∑ n ∈ S,
        (w n * Complex.exp ((2 * Real.pi * ((n : ℝ) / q) * c : ℝ) * Complex.I)) *
          (FourierTransform.fourier f (d * ((n : ℝ) / q + t)) *
            FourierTransform.fourier g (-(l * ((n : ℝ) / q + t))))) =
      ∫ x : ℝ,
        f x *
          ∫ y : ℝ,
            g y *
              (Complex.exp ((2 * Real.pi * t * (l * y - d * x) : ℝ) * Complex.I) *
                ∑ n ∈ S,
                  w n *
                    Complex.exp
                      ((2 * Real.pi * (n : ℝ) * ((l * y - d * x + c) / q) : ℝ) * Complex.I)) := by
  rw [fourier_pair_sum_eq_integral S _ _ _ f g hf hg]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun x ↦ congrArg (f x * ·) ?_
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun y ↦ congrArg (g y * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_assoc, mul_left_comm _ (w n), ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Negating the Fourier frequency of a real-valued input conjugates the transform. -/
theorem fourier_real_neg_eq_conj (f : ℝ → ℝ) (t : ℝ) :
    FourierTransform.fourier (fun x ↦ (f x : ℂ)) (-t) =
      starRingEnd ℂ (FourierTransform.fourier (fun x ↦ (f x : ℂ)) t) := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  rw [← integral_conj]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun x ↦ ?_
  dsimp only
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  congr 2
  rw [mul_neg, Complex.ofReal_neg, neg_mul, mul_neg]

/-- Expand the square of the coherent affine Fourier amplitude into the
pairwise double integrals that contain the second Poisson kernel. -/
theorem affine_sample_square_eq_integral {ι : Type*} (S : Finset ℤ) (V : Finset ι) (w : ℤ → ℂ)
    (q t : ℝ) (d c : ι → ℝ) (F : ι → ℝ → ℝ)
    (hF : ∀ b ∈ V, MeasureTheory.Integrable (fun x ↦ (F b x : ℂ))) :
    let A (b : ι) (n : ℤ) :=
      Complex.exp ((-2 * Real.pi * ((n : ℝ) / q) * c b : ℝ) * Complex.I) *
        FourierTransform.fourier (fun x ↦ (F b x : ℂ)) (d b * ((n : ℝ) / q + t))
    (∑ n ∈ S, w n * (‖∑ b ∈ V, A b n‖ ^ 2 : ℝ)) =
      ∑ b ∈ V,
        ∑ j ∈ V,
          ∫ x : ℝ,
            (F b x : ℂ) *
              ∫ y : ℝ,
                (F j y : ℂ) *
                  (Complex.exp ((2 * Real.pi * t * (d j * y - d b * x) : ℝ) * Complex.I) *
                    ∑ n ∈ S,
                      w n *
                        Complex.exp
                          ((2 * Real.pi * (n : ℝ) * ((d j * y - d b * x + (c j - c b)) / q) : ℝ) *
                            Complex.I)) := by
  intro A
  conv_lhs =>
    simp only [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [← affine_fourier_pair_phase_eq S w q (c j - c b) (d b) (d j) t _ _ (hF b hb) (hF j hj)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only [A]
  rw [map_mul, ← fourier_real_neg_eq_conj, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  have he :
    Complex.exp (↑(-2 * Real.pi * ((n : ℝ) / q) * c b) * Complex.I) *
        Complex.exp (↑(-2 * Real.pi * ((n : ℝ) / q) * c j) * -Complex.I) =
      Complex.exp ((2 * Real.pi * ((n : ℝ) / q) * (c j - c b) : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← he]
  ring

/-- Take absolute values inside both spatial integrals and drop a unit phase.
The bounded measurable kernel supplies an integrable real majorant. -/
theorem norm_double_phase_integral_le (f g : ℝ → ℝ) (P K : ℝ × ℝ → ℂ)
    (hf : MeasureTheory.Integrable f) (hg : MeasureTheory.Integrable g) (hf₀ : ∀ x, 0 ≤ f x)
    (hg₀ : ∀ y, 0 ≤ g y) (hP : ∀ z, ‖P z‖ = 1) (hm : Measurable K) {B : ℝ} (hB : ∀ z, ‖K z‖ ≤ B) :
    MeasureTheory.Integrable (fun x ↦ f x * ∫ y : ℝ, g y * ‖K (x, y)‖) ∧
      ‖∫ x : ℝ, (f x : ℂ) * ∫ y : ℝ, (g y : ℂ) * (P (x, y) * K (x, y))‖ ≤
        ∫ x : ℝ, f x * ∫ y : ℝ, g y * ‖K (x, y)‖ := by
  let H (x : ℝ) := ∫ y : ℝ, g y * ‖K (x, y)‖
  have hHm : MeasureTheory.AEStronglyMeasurable H MeasureTheory.volume :=
    (hg.aestronglyMeasurable.comp_snd.mul hm.norm.aestronglyMeasurable).integral_prod_right'
  have hH₀ (x : ℝ) : 0 ≤ H x :=
    MeasureTheory.integral_nonneg fun y ↦ mul_nonneg (hg₀ y) (norm_nonneg _)
  have hH (x : ℝ) : H x ≤ B * ∫ y : ℝ, g y := by
    rw [← MeasureTheory.integral_const_mul]
    exact
      MeasureTheory.integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun y ↦ mul_nonneg (hg₀ y) (norm_nonneg _)) (hg.const_mul B)
        (Filter.Eventually.of_forall fun y ↦ by
          change g y * ‖K (x, y)‖ ≤ B * g y
          rw [mul_comm B]
          exact mul_le_mul_of_nonneg_left (hB (x, y)) (hg₀ y))
  have hI : MeasureTheory.Integrable (fun x ↦ f x * H x) := by
    refine
      (hf.const_mul (B * ∫ y : ℝ, g y)).mono' (hf.aestronglyMeasurable.mul hHm)
        (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf₀ x) (hH₀ x)), mul_comm (f x)]
    exact mul_le_mul_of_nonneg_right (hH x) (hf₀ x)
  refine
    ⟨hI,
      (MeasureTheory.norm_integral_le_integral_norm _).trans
        (MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          hI (Filter.Eventually.of_forall fun x ↦ ?_))⟩
  have he (y : ℝ) : ‖(g y : ℂ) * (P (x, y) * K (x, y))‖ = g y * ‖K (x, y)‖ := by
    rw [norm_mul, norm_mul, hP, one_mul, Complex.norm_real, Real.norm_of_nonneg (hg₀ y)]
  have hv : ‖∫ y : ℝ, (g y : ℂ) * (P (x, y) * K (x, y))‖ ≤ H x := by
    simpa only [H, he] using
      MeasureTheory.norm_integral_le_integral_norm (fun y ↦ (g y : ℂ) * (P (x, y) * K (x, y)))
  simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf₀ x)] using
    mul_le_mul_of_nonneg_left hv (hf₀ x)

/-- Bound the coherent sample energy by the sum of absolute second-Poisson
kernels against the input densities. The auxiliary continuous phase drops out. -/
theorem affine_sample_square_le_integral {ι : Type*} (S : Finset ℤ) (V : Finset ι) (w : ℤ → ℝ)
    (hw : ∀ n ∈ S, 0 ≤ w n) (q t : ℝ) (d c : ι → ℝ) (F : ι → ℝ → ℝ)
    (hF : ∀ b ∈ V, MeasureTheory.Integrable (F b)) (hF₀ : ∀ b ∈ V, ∀ x, 0 ≤ F b x) :
    let A (b : ι) (n : ℤ) :=
      Complex.exp ((-2 * Real.pi * ((n : ℝ) / q) * c b : ℝ) * Complex.I) *
        FourierTransform.fourier (fun x ↦ (F b x : ℂ)) (d b * ((n : ℝ) / q + t))
    (∑ n ∈ S, w n * ‖∑ b ∈ V, A b n‖ ^ 2) ≤
      ∑ b ∈ V,
        ∫ x : ℝ,
          F b x *
            ∑ j ∈ V,
              ∫ y : ℝ,
                F j y *
                  ‖∑ n ∈ S,
                      (w n : ℂ) *
                        Complex.exp
                          ((2 * Real.pi * (n : ℝ) * ((d j * y - d b * x + (c j - c b)) / q) : ℝ) *
                            Complex.I)‖ := by
  intro A
  let P (b j : ι) (z : ℝ × ℝ) :=
    Complex.exp ((2 * Real.pi * t * (d j * z.2 - d b * z.1) : ℝ) * Complex.I)
  let K (b j : ι) (z : ℝ × ℝ) :=
    ∑ n ∈ S,
      (w n : ℂ) *
        Complex.exp
          ((2 * Real.pi * (n : ℝ) * ((d j * z.2 - d b * z.1 + (c j - c b)) / q) : ℝ) * Complex.I)
  let J (b j : ι) := ∫ x : ℝ, (F b x : ℂ) * ∫ y : ℝ, (F j y : ℂ) * (P b j (x, y) * K b j (x, y))
  have hcast (b : ι) (hb : b ∈ V) : MeasureTheory.Integrable (fun x ↦ (F b x : ℂ)) :=
    Complex.ofRealLI.toContinuousLinearMap.integrable_comp (hF b hb)
  have he : ((∑ n ∈ S, w n * ‖∑ b ∈ V, A b n‖ ^ 2 : ℝ) : ℂ) = ∑ b ∈ V, ∑ j ∈ V, J b j := by
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, A, J, P, K] using
      affine_sample_square_eq_integral S V (fun n ↦ (w n : ℂ)) q t d c F hcast
  have h₀ : 0 ≤ ∑ n ∈ S, w n * ‖∑ b ∈ V, A b n‖ ^ 2 :=
    Finset.sum_nonneg fun n hn ↦ mul_nonneg (hw n hn) (sq_nonneg _)
  have hnorm := congrArg norm he
  rw [Complex.norm_real, Real.norm_of_nonneg h₀] at hnorm
  have hp (b : ι) (hb : b ∈ V) (j : ι) (hj : j ∈ V) :
    MeasureTheory.Integrable (fun x ↦ F b x * ∫ y : ℝ, F j y * ‖K b j (x, y)‖) ∧
      ‖J b j‖ ≤ ∫ x : ℝ, F b x * ∫ y : ℝ, F j y * ‖K b j (x, y)‖ := by
    refine
      norm_double_phase_integral_le (F b) (F j) (P b j) (K b j) (hF b hb) (hF j hj) (hF₀ b hb)
        (hF₀ j hj) (fun _ ↦ Complex.norm_exp_ofReal_mul_I _) ?_ (B := ∑ n ∈ S, |w n|) ?_
    · apply Continuous.measurable
      dsimp only [K]
      fun_prop
    · intro z
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb ↦ (norm_sum_le _ _).trans ?_)
  change (∑ j ∈ V, ‖J b j‖) ≤ ∫ x : ℝ, F b x * ∑ j ∈ V, ∫ y : ℝ, F j y * ‖K b j (x, y)‖
  simp only [Finset.mul_sum]
  rw [MeasureTheory.integral_finsetSum V (fun j hj ↦ (hp b hb j hj).1)]
  exact Finset.sum_le_sum fun j hj ↦ (hp b hb j hj).2

/-- Convolution with a kernel supported in an open radius-K interval
extends the closed support radius Y by less than K. -/
theorem affineSmooth_support_radius (ψ f : ℝ → ℝ) {K Y : ℝ} (hψ : ∀ u, ψ u ≠ 0 → |u| < K)
    (hf : ∀ u, f u ≠ 0 → |u| ≤ Y) {x : ℝ} (hx : affineSmooth ψ f x ≠ 0) : |x| < K + Y := by
  by_contra! h
  apply hx
  rw [affineSmooth, MeasureTheory.convolution_def]
  have hz (u : ℝ) : ψ u * f (x - u) = 0 := by
    by_contra hn
    have hh := abs_add_le u (x - u)
    rw [add_sub_cancel] at hh
    exact
      (not_lt_of_ge h)
        (hh.trans_lt
          (add_lt_add_of_lt_of_le (hψ u (left_ne_zero_of_mul hn)) (hf _ (right_ne_zero_of_mul hn))))
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hz, MeasureTheory.integral_zero]

/-- On the support of the outer input, the inner smoothed affine factor
can be nonzero only in a shift window determined by the spatial supports
of the input and the smoothing kernel. -/
theorem smoothed_pair_shift_le (ψ f : ℝ → ℝ) {a b x n X H Y : ℝ} (hb : b ≠ 0) (hx : |a * x| ≤ X)
    (hψ : ∀ u, ψ u ≠ 0 → |u| < H) (hf : ∀ u, f u ≠ 0 → |u| ≤ Y)
    (hn : affineSmooth ψ f ((a * x + n) / b) ≠ 0) : |n| ≤ X + |b| * (H + Y) := by
  have hs := affineSmooth_support_radius ψ f hψ hf hn
  rw [abs_div, div_lt_iff₀ (abs_pos.mpr hb), mul_comm (H + Y)] at hs
  calc
    |n| = |(a * x + n) + -(a * x)| := by
      rw [add_comm (a * x) n, add_assoc, add_neg_cancel, add_zero]
    _ ≤ |a * x + n| + |-(a * x)| := abs_add_le _ _
    _ ≤ X + |b| * (H + Y) := by
      rw [abs_neg, add_comm X]
      exact add_le_add hs.le hx

/-- Enlarge a finite shift sum to the full support window of the smoothed input.
Any omitted summand vanishes by the support bound. -/
private theorem smoothed_shift_sum_le {q : ℕ} (W : Finset ℤ) (c : ℤ) {x d X Y H : ℝ} (hd : d ≠ 0)
    (hx : |x| ≤ X) (ψ f : ℝ → ℝ) (hψs : ∀ u, ψ u ≠ 0 → |u| < H) (hY : ∀ u, f u ≠ 0 → |u| ≤ Y)
    (hψ : ∀ u, 0 ≤ ψ u) (hf : ∀ u, 0 ≤ f u) :
    let N := X + |d| * (H + Y)
    let w (n : ℤ) := (Int.gcd (q : ℤ) (n + c) : ℝ) * affineSmooth ψ f ((x + (n : ℝ)) / d)
    (∑ n ∈ W, w n) ≤ ∑ n ∈ Finset.Icc ⌈-N⌉ ⌊N⌋, w n := by
  classical
  intro N w
  let S := Finset.Icc ⌈-N⌉ ⌊N⌋
  have hS : (∑ n ∈ W ∩ S, w n) = ∑ n ∈ W, w n := by
    refine Finset.sum_subset Finset.inter_subset_left fun n hn hnot ↦ ?_
    have hs : affineSmooth ψ f ((x + (n : ℝ)) / d) = 0 := by
      by_contra hne
      have hx' : |(1 : ℝ) * x| ≤ X := by simpa only [one_mul] using hx
      have hn' : affineSmooth ψ f ((1 * x + (n : ℝ)) / d) ≠ 0 := by simpa only [one_mul] using hne
      have hh := abs_le.mp (smoothed_pair_shift_le ψ f hd hx' hψs hY hn')
      exact
        hnot
          (Finset.mem_inter.mpr
            ⟨hn, Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hh.1, Int.le_floor.mpr hh.2⟩⟩)
    dsimp only [w]
    rw [hs, mul_zero]
  rw [← hS]
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun n _ _ ↦ ?_
  apply mul_nonneg (Nat.cast_nonneg _)
  rw [affineSmooth, MeasureTheory.convolution_eq_swap]
  exact MeasureTheory.integral_nonneg fun u ↦ mul_nonneg (hψ _) (hf u)

/-- Apply Cauchy–Schwarz after restricting the smoothed spatial shifts
using the compact support of the kernel and the two inputs. The wider
frequency window contributes only to the second-Poisson remainder. -/
theorem second_poisson_family_local_moment_le {ι κ : Type*} {q : ℕ} [NeZero q] (A : Finset ι)
    (V : Finset κ) (c : ι → κ → ℤ) (a : ι → κ → ℝ) (d : κ → ℝ) (ha : ∀ b ∈ A, ∀ p ∈ V, a b p ≠ 0)
    (hd : ∀ p ∈ V, d p ≠ 0) (χ : SchwartzMap ℝ ℂ) {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    (hχ : ∀ x : ℝ, 1 < |x| → χ x = 0) (m : ℕ) (ψ : ℝ → ℝ) (f : κ → ℝ → ℝ) (h : ι → ℝ → ℝ)
    (X Y : κ → ℝ) {T B : ℝ} (hh : ∀ b ∈ A, ∀ x, 0 ≤ h b x)
    (hh₁ : ∀ b ∈ A, MeasureTheory.Integrable (h b))
    (hh₂ : ∀ b ∈ A, MeasureTheory.MemLp (h b) 2 MeasureTheory.volume)
    (hX : ∀ b ∈ A, ∀ p ∈ V, ∀ x, h b x ≠ 0 → |a b p * x| ≤ X p)
    (hY : ∀ p ∈ V, ∀ u, f p u ≠ 0 → |u| ≤ Y p) (hT₀ : 0 ≤ T) (hψI : MeasureTheory.Integrable ψ)
    (hψ : ∀ u, 0 ≤ ψ u) (hf : ∀ p ∈ V, MeasureTheory.Integrable (f p))
    (hf₀ : ∀ p ∈ V, ∀ u, 0 ≤ f p u) (hm : Measurable ψ) (hB : ∀ u, ψ u ≤ B)
    (hT : ∀ p ∈ V, ∀ u, |u| < (q : ℝ) * R / |d p| → T ≤ ψ u) (H : ℝ)
    (hψs : ∀ u, ψ u ≠ 0 → |u| < H) :
    let η (b : ι) (p : κ) (x u : ℝ) := (d p * u - a b p * x + (c b p : ℝ)) / (q : ℝ)
    let N (p : κ) := X p + |d p| * (H + Y p)
    let g (b : ι) (p : κ) (x : ℝ) :=
      ∑ n ∈ Finset.Icc ⌈-N p⌉ ⌊N p⌋,
        (Int.gcd (q : ℤ) (n + c b p) : ℝ) * affineSmooth ψ (f p) ((a b p * x + (n : ℝ)) / d p)
    let D := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ y : ℝ, ‖iteratedDeriv (m + 2) χ y‖
    let E :=
      L *
        (((1 + (R ^ 2)⁻¹) * (D * (L ^ (m + 2))⁻¹) * (R ^ m)⁻¹) *
          ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹)
    let e (b : ι) (p : κ) (x : ℝ) :=
      ∫ u : ℝ,
        f p u *
          ‖∑ n ∈ Finset.Icc ⌈-L⌉ ⌊L⌋,
              scaledSchwartzCutoff χ hL.ne' n *
                Complex.exp ((2 * Real.pi * (n : ℝ) * η b p x u : ℝ) * Complex.I)‖
    let G (b : ι) (x : ℝ) := ∑ p ∈ V, g b p x
    (q : ℝ) * T * (∑ b ∈ A, ∫ x : ℝ, h b x * ∑ p ∈ V, e b p x) ≤
      (L * ‖χ.toLp 1‖) *
          (Real.sqrt (∑ b ∈ A, ∫ x : ℝ, h b x ^ 2) * Real.sqrt (∑ b ∈ A, ∫ x : ℝ, G b x ^ 2)) +
        (∑ p ∈ V, ((q : ℝ) * T * E) * ∫ u : ℝ, f p u) * (∑ b ∈ A, ∫ x : ℝ, h b x) := by
  intro η N g D E e G
  have hG (b : ι) (hb : b ∈ A) : MeasureTheory.MemLp (G b) 2 MeasureTheory.volume := by
    refine
      MeasureTheory.memLp_finsetSum V fun p hp ↦
        MeasureTheory.memLp_finsetSum (Finset.Icc ⌈-N p⌉ ⌊N p⌋) fun n _ ↦ ?_
    have hg :=
      affineSmooth_comp_memLp_two ψ (f p) (div_ne_zero (ha b hb p hp) (hd p hp)) ((n : ℝ) / d p) hψI
        hψ hB (hf p hp) (hf₀ p hp)
    simpa only [div_mul_eq_mul_div, ← add_div] using hg.const_mul (Int.gcd (q : ℤ) (n + c b p) : ℝ)
  refine
    affine_residue_integral_cs_add A h (fun b x ↦ ∑ p ∈ V, e b p x) G
      (mul_nonneg (Nat.cast_nonneg q) hT₀)
      (mul_nonneg hL.le (norm_nonneg (χ.toLp 1 MeasureTheory.volume))) hh ?_ ?_ hh₁ hh₂ hG ?_
  · intro b _ x
    exact
      Finset.sum_nonneg fun p hp ↦
        MeasureTheory.integral_nonneg fun u ↦ mul_nonneg (hf₀ p hp u) (norm_nonneg _)
  · intro b _ x
    refine Finset.sum_nonneg fun p hp ↦ Finset.sum_nonneg fun n _ ↦ ?_
    apply mul_nonneg (Nat.cast_nonneg _)
    rw [affineSmooth, MeasureTheory.convolution_eq_swap]
    exact MeasureTheory.integral_nonneg fun u ↦ mul_nonneg (hψ _) (hf₀ p hp u)
  · intro b hb x hx
    dsimp only [G]
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hphase :=
      second_poisson_phase_integral_le (q := q) χ hL hR hχ m (c b p) (a b p * x) (hd p hp)
        (hX b hb p hp x hx) ψ (f p) (hY p hp) hT₀ hψ (hf p hp) (hf₀ p hp) hm hB (hT p hp)
    let W := Finset.Icc ⌈-(X p + |d p| * Y p + (q : ℝ) * R)⌉ ⌊X p + |d p| * Y p + (q : ℝ) * R⌋
    have hsum :=
      smoothed_shift_sum_le (q := q) W (c b p) (hd p hp) (hX b hb p hp x hx) ψ (f p) hψs (hY p hp)
        hψ (hf₀ p hp)
    have hscaled := mul_le_mul_of_nonneg_left hsum (mul_nonneg hL.le (norm_nonneg (χ.toLp 1)))
    exact hphase.trans (add_le_add_left hscaled (((q : ℝ) * T * E) * ∫ u : ℝ, f p u))

/-- The cutoff-weighted coherent sample energy is controlled by the smoothed
affine second moment and the second Poisson tail. Both sample labels retain
their own affine scale in the smoothed sum. -/
theorem affine_sample_square_le_smooth {ι : Type*} {q : ℕ} [NeZero q] (V : Finset ι) (d : ι → ℝ)
    (c : ι → ℤ) (hd : ∀ b ∈ V, d b ≠ 0) (F : ι → ℝ → ℝ) (Y : ι → ℝ) (X Z : ℝ) (hZ : 0 ≤ Z)
    (hF : ∀ b ∈ V, MeasureTheory.Integrable (F b)) (hF₀ : ∀ b ∈ V, ∀ x, 0 ≤ F b x)
    (hF₂ : ∀ b ∈ V, MeasureTheory.MemLp (F b) 2 MeasureTheory.volume)
    (hX : ∀ b ∈ V, ∀ x, F b x ≠ 0 → |d b * x| ≤ X) (hY : ∀ b ∈ V, ∀ x, F b x ≠ 0 → |x| ≤ Y b)
    (χ : SchwartzMap ℝ ℂ) {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (m : ℕ)
    (hχ : ∀ x : ℝ, 1 < |x| → χ x = 0) (hχreal : ∀ x : ℝ, ((χ x).re : ℂ) = χ x)
    (hχ₀ : ∀ x : ℝ, 0 ≤ (χ x).re) (ψ : ℝ → ℝ) {T B : ℝ} (hT₀ : 0 ≤ T)
    (hψI : MeasureTheory.Integrable ψ) (hψ : ∀ x, 0 ≤ ψ x) (hm : Measurable ψ) (hB : ∀ x, ψ x ≤ B)
    (hT : ∀ j ∈ V, ∀ x, |x| < (q : ℝ) * R / |d j| → T ≤ ψ x) (P : ℝ)
    (hψs : ∀ x, ψ x ≠ 0 → |x| < P) :
    let W := scaledSchwartzCutoff χ hL.ne'
    let S := Finset.Icc ⌈-L⌉ ⌊L⌋
    let w (n : ℤ) := (W n).re
    let A (t : ℝ) (b : ι) (n : ℤ) :=
      Complex.exp ((-2 * Real.pi * ((n : ℝ) / (q : ℝ)) * (c b : ℝ) : ℝ) * Complex.I) *
        FourierTransform.fourier (fun x ↦ (F b x : ℂ)) (d b * ((n : ℝ) / (q : ℝ) + t))
    let N (j : ι) := X + |d j| * (P + Y j)
    let G (b : ι) (x : ℝ) :=
      ∑ j ∈ V,
        ∑ n ∈ Finset.Icc ⌈-N j⌉ ⌊N j⌋,
          (Int.gcd (q : ℤ) (n + (c j - c b)) : ℝ) * affineSmooth ψ (F j) ((d b * x + (n : ℝ)) / d j)
    let D := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ y : ℝ, ‖iteratedDeriv (m + 2) χ y‖
    let E :=
      L *
        (((1 + (R ^ 2)⁻¹) * (D * (L ^ (m + 2))⁻¹) * (R ^ m)⁻¹) *
          ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹)
    let B₀ :=
      (L * ‖χ.toLp 1‖) *
          (Real.sqrt (∑ b ∈ V, ∫ x : ℝ, F b x ^ 2) * Real.sqrt (∑ b ∈ V, ∫ x : ℝ, G b x ^ 2)) +
        (∑ j ∈ V, ((q : ℝ) * T * E) * ∫ y : ℝ, F j y) * (∑ b ∈ V, ∫ x : ℝ, F b x)
    (q : ℝ) * T * (∫ t in Set.Icc (-Z) Z, ∑ n ∈ S, w n * ‖∑ b ∈ V, A t b n‖ ^ 2) ≤ 2 * Z * B₀ := by
  intro W S w A N G D E B₀
  let H (t : ℝ) := ∑ n ∈ S, w n * ‖∑ b ∈ V, A t b n‖ ^ 2
  have hpoint (t : ℝ) : (q : ℝ) * T * H t ≤ B₀ := by
    have hw (n : ℤ) (_ : n ∈ S) : 0 ≤ w n := by
      dsimp only [w, W]
      rw [scaledSchwartzCutoff_apply]
      exact hχ₀ _
    have he (n : ℤ) : (w n : ℂ) = W n := by
      dsimp only [w, W]
      rw [scaledSchwartzCutoff_apply]
      exact hχreal _
    have h := affine_sample_square_le_integral S V w hw (q : ℝ) t d (fun b ↦ (c b : ℝ)) F hF hF₀
    have hs :=
      second_poisson_family_local_moment_le (q := q) V V (fun b j ↦ c j - c b) (fun b _ ↦ d b) d
        (fun b hb _ _ ↦ hd b hb) hd χ hL hR hχ m ψ F F (fun _ ↦ X) Y hF₀ hF hF₂
        (fun b hb _ _ x hx ↦ hX b hb x hx) hY hT₀ hψI hψ hF hF₀ hm hB hT P hψs
    simp only [he, ← Int.cast_sub] at h
    exact (mul_le_mul_of_nonneg_left h (mul_nonneg (Nat.cast_nonneg q) hT₀)).trans hs
  have hc (b : ι) (hb : b ∈ V) : Continuous (FourierTransform.fourier (fun x ↦ (F b x : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
      (Complex.ofRealLI.toContinuousLinearMap.integrable_comp (hF b hb))
  have hA (n : ℤ) : Continuous (fun t ↦ ∑ b ∈ V, A t b n) := by
    refine continuous_finsetSum V fun b hb ↦ ?_
    dsimp only [A]
    exact
      continuous_const.mul
        ((hc b hb).comp (continuous_const.mul (continuous_const.add continuous_id)))
  have hH : Continuous H :=
    continuous_finsetSum S fun n _ ↦ continuous_const.mul ((hA n).norm.pow 2)
  have hI : MeasureTheory.IntegrableOn (fun t ↦ ((q : ℝ) * T) * H t) (Set.Icc (-Z) Z) :=
    (continuous_const.mul hH).continuousOn.integrableOn_compact isCompact_Icc
  have hfin : MeasureTheory.volume (Set.Icc (-Z) Z) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have h :=
    MeasureTheory.setIntegral_mono_on hI (MeasureTheory.integrableOn_const (C := B₀) hfin)
      measurableSet_Icc (fun t _ ↦ hpoint t)
  rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le (by linarith only [hZ]), sub_neg_eq_add, ← two_mul] at h
  exact h

/-- Translate an open frequency window to the origin and allow the endpoints.
Continuity of the sample amplitude gives integrability on the closed interval. -/
theorem integral_dual_window_center_le (H : ℝ → ℂ) (hH : Continuous H) (v R : ℝ) :
    (∫ u in {u : ℝ | |u - v| < R}, ‖H u‖ ^ 2) ≤ ∫ t in Set.Icc (-R) R, ‖H (v + t)‖ ^ 2 := by
  let I := {u : ℝ | |u - v| < R}
  let J := {t : ℝ | |t| < R}
  have hI : MeasurableSet I :=
    measurableSet_lt ((continuous_id.sub continuous_const).abs.measurable) measurable_const
  have hJ : MeasurableSet J := measurableSet_lt continuous_abs.measurable measurable_const
  have he : (∫ u in I, ‖H u‖ ^ 2) = ∫ t in J, ‖H (v + t)‖ ^ 2 := by
    rw [← MeasureTheory.integral_indicator hI, ← MeasureTheory.integral_indicator hJ, ←
      MeasureTheory.integral_add_right_eq_self (I.indicator (fun u ↦ ‖H u‖ ^ 2)) v]
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall fun t ↦ ?_
    dsimp only
    have hm : t + v ∈ I ↔ t ∈ J := by
      change |t + v - v| < R ↔ |t| < R
      rw [add_sub_cancel_right]
    by_cases ht : t ∈ J
    · rw [Set.indicator_of_mem (hm.mpr ht), Set.indicator_of_mem ht, add_comm t v]
    · simp only [Set.indicator_of_notMem ht, Set.indicator_of_notMem (fun hu ↦ ht (hm.mp hu))]
  refine he.le.trans (MeasureTheory.setIntegral_mono_set ?_ ?_ ?_)
  · exact
      ((hH.comp (continuous_const.add continuous_id)).norm.pow
            2).continuousOn |>.integrableOn_compact
        isCompact_Icc
  · exact Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
  · exact Filter.Eventually.of_forall fun t ht ↦ abs_le.mp (le_of_lt ht)

/-- A retained dual-frequency integral reduces to a sample at k/q with a
continuous error variable in the fixed interval of radius R/q. -/
theorem integral_affine_lattice_window_le (H : ℝ → ℂ) (hH : Continuous H) {s q : ℝ} (hs : s ≠ 0)
    (hq : 0 < q) (k : ℤ) (R : ℝ) :
    (∫ ξ in {ξ : ℝ | k ∈ shiftedFrequencyBlock (q * ξ / s) R}, (|s|⁻¹ * ‖H (ξ / s)‖) ^ 2) ≤
      |s|⁻¹ * ∫ t in Set.Icc (-(R / q)) (R / q), ‖H ((k : ℝ) / q + t)‖ ^ 2 := by
  have he :
    {ξ : ℝ | k ∈ shiftedFrequencyBlock (q * ξ / s) R} =
      {ξ : ℝ | |ξ / s - (k : ℝ) / q| < R / q} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, mem_shiftedFrequencyBlock]
    have h : (k : ℝ) - q * ξ / s = -(q * (ξ / s - (k : ℝ) / q)) := by
      rw [mul_sub, mul_comm q ((k : ℝ) / q), div_mul_cancel₀ _ hq.ne', mul_div_assoc, neg_sub]
    rw [h, abs_neg, abs_mul, abs_of_pos hq, lt_div_iff₀ hq, mul_comm q]
  rw [he, integral_affine_dual_window_scale H hs ((k : ℝ) / q) (R / q)]
  exact
    mul_le_mul_of_nonneg_left (integral_dual_window_center_le H hH _ _)
      (inv_nonneg.mpr (abs_nonneg _))

/-- Sum the rescaled windows over slopes and the retained integer frequencies.
A cutoff that majorizes one on the retained integers gives a common sample energy. -/
theorem sum_affine_lattice_windows_le (U S : Finset ℤ) (H : ℤ → ℝ → ℂ) (w : ℤ → ℝ)
    (hw : ∀ k ∈ S, 1 ≤ w k) (hH : ∀ k ∈ S, Continuous (H k)) (hU : ∀ j ∈ U, j ≠ 0) {q : ℝ}
    (hq : 0 < q) (R : ℝ) :
    (∑ j ∈ U,
        ∑ k ∈ S,
          ∫ ξ in {ξ : ℝ | k ∈ shiftedFrequencyBlock (q * ξ / (j : ℝ)) R},
            (|(j : ℝ)|⁻¹ * ‖H k (ξ / (j : ℝ))‖) ^ 2) ≤
      (∑ j ∈ U, |(j : ℝ)|⁻¹) *
        ∫ t in Set.Icc (-(R / q)) (R / q), ∑ k ∈ S, w k * ‖H k ((k : ℝ) / q + t)‖ ^ 2 := by
  let I := Set.Icc (-(R / q)) (R / q)
  let f (k : ℤ) (t : ℝ) := ‖H k ((k : ℝ) / q + t)‖ ^ 2
  have hi (k : ℤ) (hk : k ∈ S) : MeasureTheory.IntegrableOn (f k) I :=
    (((hH k hk).comp (continuous_const.add continuous_id)).norm.pow
          2).continuousOn |>.integrableOn_compact
      isCompact_Icc
  rw [MeasureTheory.integral_finsetSum S (fun k hk ↦ (hi k hk).const_mul (w k)), Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [Finset.mul_sum]
  refine
    Finset.sum_le_sum fun k hk ↦
      (integral_affine_lattice_window_le (H k) (hH k hk) (Int.cast_ne_zero.mpr (hU j hj)) hq k
            R).trans
        ?_
  rw [MeasureTheory.integral_const_mul]
  exact
    mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (MeasureTheory.integral_nonneg (fun _ ↦ sq_nonneg _)) (hw k hk))
      (inv_nonneg.mpr (abs_nonneg _))

/-- Bound the retained dual windows by the second Poisson moment of the input family.
The retained integers lie where the dilated cutoff majorizes one. -/
theorem affine_lattice_windows_le_smooth {ι : Type*} {q : ℕ} [NeZero q] (V : Finset ι) (d : ι → ℝ)
    (c : ι → ℤ) (hd : ∀ b ∈ V, d b ≠ 0) (F : ι → ℝ → ℝ) (Y : ι → ℝ) (X : ℝ) (U K : Finset ℤ)
    (hU : ∀ j ∈ U, j ≠ 0) (hF : ∀ b ∈ V, MeasureTheory.Integrable (F b))
    (hF₀ : ∀ b ∈ V, ∀ x, 0 ≤ F b x)
    (hF₂ : ∀ b ∈ V, MeasureTheory.MemLp (F b) 2 MeasureTheory.volume)
    (hX : ∀ b ∈ V, ∀ x, F b x ≠ 0 → |d b * x| ≤ X) (hY : ∀ b ∈ V, ∀ x, F b x ≠ 0 → |x| ≤ Y b)
    (χ : SchwartzMap ℝ ℂ) {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (m : ℕ)
    (hχ : ∀ x : ℝ, 1 < |x| → χ x = 0) (hχreal : ∀ x : ℝ, ((χ x).re : ℂ) = χ x)
    (hχ₀ : ∀ x : ℝ, 0 ≤ (χ x).re) (hK : ∀ k ∈ K, k ∈ Finset.Icc ⌈-L⌉ ⌊L⌋ ∧ 1 ≤ (χ ((k : ℝ) / L)).re)
    (ψ : ℝ → ℝ) {T B : ℝ} (hT₀ : 0 ≤ T) (hψI : MeasureTheory.Integrable ψ) (hψ : ∀ x, 0 ≤ ψ x)
    (hm : Measurable ψ) (hB : ∀ x, ψ x ≤ B) (hT : ∀ j ∈ V, ∀ x, |x| < (q : ℝ) * R / |d j| → T ≤ ψ x)
    (P : ℝ) (hψs : ∀ x, ψ x ≠ 0 → |x| < P) :
    let Z := R / (q : ℝ)
    let A (t : ℝ) (b : ι) (n : ℤ) :=
      Complex.exp ((-2 * Real.pi * ((n : ℝ) / (q : ℝ)) * (c b : ℝ) : ℝ) * Complex.I) *
        FourierTransform.fourier (fun x ↦ (F b x : ℂ)) (d b * ((n : ℝ) / (q : ℝ) + t))
    let N (j : ι) := X + |d j| * (P + Y j)
    let G (b : ι) (x : ℝ) :=
      ∑ j ∈ V,
        ∑ n ∈ Finset.Icc ⌈-N j⌉ ⌊N j⌋,
          (Int.gcd (q : ℤ) (n + (c j - c b)) : ℝ) * affineSmooth ψ (F j) ((d b * x + (n : ℝ)) / d j)
    let D := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ y : ℝ, ‖iteratedDeriv (m + 2) χ y‖
    let E :=
      L *
        (((1 + (R ^ 2)⁻¹) * (D * (L ^ (m + 2))⁻¹) * (R ^ m)⁻¹) *
          ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹)
    let B₀ :=
      (L * ‖χ.toLp 1‖) *
          (Real.sqrt (∑ b ∈ V, ∫ x : ℝ, F b x ^ 2) * Real.sqrt (∑ b ∈ V, ∫ x : ℝ, G b x ^ 2)) +
        (∑ j ∈ V, ((q : ℝ) * T * E) * ∫ y : ℝ, F j y) * (∑ b ∈ V, ∫ x : ℝ, F b x)
    (q : ℝ) * T *
        (∑ j ∈ U,
          ∑ k ∈ K,
            ∫ ξ in {ξ : ℝ | k ∈ shiftedFrequencyBlock ((q : ℝ) * ξ / (j : ℝ)) R},
              (|(j : ℝ)|⁻¹ * ‖∑ b ∈ V, A (ξ / (j : ℝ) - (k : ℝ) / (q : ℝ)) b k‖) ^ 2) ≤
      (∑ j ∈ U, |(j : ℝ)|⁻¹) * (2 * Z * B₀) := by
  intro Z A N G D E B₀
  let W := scaledSchwartzCutoff χ hL.ne'
  let S := Finset.Icc ⌈-L⌉ ⌊L⌋
  let w (k : ℤ) := (W k).re
  let H (k : ℤ) (u : ℝ) := ∑ b ∈ V, A (u - (k : ℝ) / (q : ℝ)) b k
  have hw (k : ℤ) (hk : k ∈ K) : 1 ≤ w k := by
    dsimp only [w, W]
    rw [scaledSchwartzCutoff_apply]
    exact (hK k hk).2
  have hc (k : ℤ) : Continuous (fun t ↦ ∑ b ∈ V, A t b k) := by
    refine continuous_finsetSum V fun b hb ↦ ?_
    exact
      continuous_const.mul
        ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
              (innerSL ℝ).continuous₂
              (Complex.ofRealLI.toContinuousLinearMap.integrable_comp (hF b hb))).comp
          (continuous_const.mul (continuous_const.add continuous_id)))
  have hH (k : ℤ) : Continuous (H k) := (hc k).comp (continuous_id.sub continuous_const)
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hWin := sum_affine_lattice_windows_le U K H w hw (fun k _ ↦ hH k) hU hq R
  have hshift (t : ℝ) (k : ℤ) : H k ((k : ℝ) / (q : ℝ) + t) = ∑ b ∈ V, A t b k := by
    dsimp only [H]
    rw [add_comm, add_sub_cancel_right]
  simp only [hshift] at hWin
  have hZ : 0 ≤ Z := div_nonneg hR.le hq.le
  have hS : K ⊆ S := fun k hk ↦ (hK k hk).1
  have hSum (t : ℝ) :
    (∑ k ∈ K, w k * ‖∑ b ∈ V, A t b k‖ ^ 2) ≤ ∑ k ∈ S, w k * ‖∑ b ∈ V, A t b k‖ ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hS fun k _ _ ↦ ?_
    have hw₀ : 0 ≤ w k := by
      dsimp only [w, W]
      rw [scaledSchwartzCutoff_apply]
      exact hχ₀ _
    exact mul_nonneg hw₀ (sq_nonneg _)
  have hI (J : Finset ℤ) :
    MeasureTheory.IntegrableOn (fun t ↦ ∑ k ∈ J, w k * ‖∑ b ∈ V, A t b k‖ ^ 2)
      (Set.Icc (-Z) Z) := by
    exact
      (continuous_finsetSum J fun k _ ↦
            continuous_const.mul ((hc k).norm.pow 2)).continuousOn.integrableOn_compact
        isCompact_Icc
  have hInt := MeasureTheory.integral_mono (hI K) (hI S) hSum
  have hSmooth :=
    affine_sample_square_le_smooth V d c hd F Y X Z hZ hF hF₀ hF₂ hX hY χ hL hR m hχ hχreal hχ₀ ψ
      hT₀ hψI hψ hm hB hT P hψs
  have hU₀ : 0 ≤ ∑ j ∈ U, |(j : ℝ)|⁻¹ := Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (abs_nonneg _)
  have hqT := mul_nonneg hq.le hT₀
  refine (mul_le_mul_of_nonneg_left (hWin.trans (mul_le_mul_of_nonneg_left hInt hU₀)) hqT).trans ?_
  rw [mul_left_comm ((q : ℝ) * T)]
  exact mul_le_mul_of_nonneg_left hSmooth hU₀

/-- Split a finite second-Poisson affine sum into divisor classes. The
totient weight is kept outside the whole sum in each class, so different
input indices retain their correlations when the sum is squared. -/
theorem second_poisson_sum_eq_divisors {κ : Type*} {q : ℕ} [NeZero q] (V : Finset κ)
    (S : κ → Finset ℤ) (c : κ → ℤ) (a : ℤ) (F : κ → ℤ → ℝ) :
    (∑ j ∈ V, ∑ n ∈ S j, (Int.gcd (q : ℤ) (n + (c j - a)) : ℝ) * F j n) =
      ∑ r ∈ q.divisors,
        (r.totient : ℝ) * ∑ j ∈ V, ∑ n ∈ (S j).filter (fun n ↦ (r : ℤ) ∣ n + (c j - a)), F j n := by
  classical
  have h (j : κ) :
    (∑ n ∈ S j, (Int.gcd (q : ℤ) (n + (c j - a)) : ℝ) * F j n) =
      ∑ r ∈ q.divisors,
        (r.totient : ℝ) * ∑ n ∈ (S j).filter (fun n ↦ (r : ℤ) ∣ n + (c j - a)), F j n := by
    simpa only [zero_mul, zero_add, ZMod.intCast_zmod_eq_zero_iff_dvd] using
      (gcd_twisted_affine_sum_eq (q := q) (S j) 0 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun n ↦ n + (c j - a))
        (F j))
  simp only [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum ..).symm

/-- For each divisor, reindex the admissible shifts by the progression
\(n = r k - c\). The interval is intersected with the progression before
evaluating the input function. -/
theorem sum_filter_dvd_shift_eq (r : ℤ) (S : Finset ℤ) (c : ℤ) (F : ℤ → ℝ) :
    (∑ n ∈ S.filter (fun n ↦ r ∣ n + c), F n) =
      ∑ k ∈ (S.filter (fun n ↦ r ∣ n + c)).image (fun n ↦ (n + c) / r), F (r * k - c) := by
  have he (n : ℤ) (hn : n ∈ S.filter (fun n ↦ r ∣ n + c)) : r * ((n + c) / r) - c = n := by
    rw [Int.mul_ediv_cancel' (Finset.mem_filter.mp hn).2, add_sub_cancel_right]
  rw [Finset.sum_image]
  · exact Finset.sum_congr rfl fun n hn ↦ congrArg F (he n hn).symm
  · intro n hn m hm h
    exact (he n hn).symm.trans ((congrArg (fun k ↦ r * k - c) h).trans (he m hm))

/-- Express the second-Poisson moment as the squared norm of a sum of
totient-weighted progression operators on the smoothed inputs. -/
theorem second_poisson_moment_eq_progressions {ι : Type*} {q : ℕ} [NeZero q] (V : Finset ι)
    (S : ι → Finset ℤ) (c : ι → ℤ) (d : ι → ℝ) (ψ : ℝ → ℝ) (F : ι → ℝ → ℝ) :
    let P (r : ℕ) (b j : ι) :=
      ((S j).filter (fun n ↦ (r : ℤ) ∣ n + (c j - c b))).image (fun n ↦ (n + (c j - c b)) / (r : ℤ))
    (∑ b ∈ V,
        ∫ x : ℝ,
          (∑ j ∈ V,
              ∑ n ∈ S j,
                (Int.gcd (q : ℤ) (n + (c j - c b)) : ℝ) *
                  affineSmooth ψ (F j) ((d b * x + (n : ℝ)) / d j)) ^
            2) =
      ∑ b ∈ V,
        ∫ x : ℝ,
          (∑ r ∈ q.divisors,
              (r.totient : ℝ) *
                ∑ j ∈ V,
                  ∑ k ∈ P r b j,
                    affineSmooth ψ (F j)
                      ((d b * x + (((r : ℤ) * k - (c j - c b) : ℤ) : ℝ)) / d j)) ^
            2 := by
  intro P
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun x ↦ congrArg (fun y : ℝ ↦ y ^ 2) ?_
  rw [second_poisson_sum_eq_divisors]
  refine Finset.sum_congr rfl fun r _ ↦ congrArg ((r.totient : ℝ) * ·) ?_
  exact Finset.sum_congr rfl fun j _ ↦ sum_filter_dvd_shift_eq (r : ℤ) (S j) (c j - c b) _

/-- Put the second-Poisson progression moment in a common spatial coordinate.
Each progression translates that coordinate by multiples of its divisor.
The output slope contributes the absolute inverse Jacobian. -/
theorem second_poisson_moment_eq_translates {ι : Type*} {q : ℕ} [NeZero q] (V : Finset ι)
    (S : ι → Finset ℤ) (c : ι → ℤ) (d : ι → ℝ) (ψ : ℝ → ℝ) (F : ι → ℝ → ℝ) :
    let P (r : ℕ) (b j : ι) :=
      ((S j).filter (fun n ↦ (r : ℤ) ∣ n + (c j - c b))).image (fun n ↦ (n + (c j - c b)) / (r : ℤ))
    let g (j : ι) (y : ℝ) := affineSmooth ψ (F j) ((y - (c j : ℝ)) / d j)
    (∑ b ∈ V,
        ∫ x : ℝ,
          (∑ j ∈ V,
              ∑ n ∈ S j,
                (Int.gcd (q : ℤ) (n + (c j - c b)) : ℝ) *
                  affineSmooth ψ (F j) ((d b * x + (n : ℝ)) / d j)) ^
            2) =
      ∑ b ∈ V,
        |d b|⁻¹ *
          (∫ y : ℝ,
            (∑ r ∈ q.divisors,
                (r.totient : ℝ) * ∑ j ∈ V, ∑ k ∈ P r b j, g j (y + (r : ℝ) * (k : ℝ))) ^
              2) := by
  intro P g
  rw [second_poisson_moment_eq_progressions]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  let G (y : ℝ) :=
    (∑ r ∈ q.divisors, (r.totient : ℝ) * ∑ j ∈ V, ∑ k ∈ P r b j, g j (y + (r : ℝ) * (k : ℝ))) ^ 2
  calc
    _ = ∫ x : ℝ, G (d b * x + (c b : ℝ)) := by
      apply MeasureTheory.integral_congr_ae
      refine Filter.Eventually.of_forall fun x ↦ congrArg (fun z : ℝ ↦ z ^ 2) ?_
      refine Finset.sum_congr rfl fun r _ ↦ congrArg ((r.totient : ℝ) * ·) ?_
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      apply congrArg (affineSmooth ψ (F j))
      congr 1
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sub]
      abel
    _ = _ := by
      rw [MeasureTheory.Measure.integral_comp_mul_left (fun y ↦ G (y + (c b : ℝ))), abs_inv,
        smul_eq_mul, MeasureTheory.integral_add_right_eq_self]

/-- An integral square of a finite weighted sum is bounded by its maximum
active weight times the weighted input energies. Only indices at which the
function is nonzero contribute to the active weight. -/
theorem integral_weighted_sq_le_of_overlap {ι : Type*} (I : Finset ι) (w : ι → ℝ) (f : ι → ℝ → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hf : ∀ i ∈ I, MeasureTheory.MemLp (f i) 2 MeasureTheory.volume) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ y, (∑ i ∈ I.filter (fun i ↦ f i y ≠ 0), w i) ≤ C) :
    (∫ y : ℝ, (∑ i ∈ I, w i * f i y) ^ 2) ≤ C * ∑ i ∈ I, w i * (∫ y : ℝ, f i y ^ 2) := by
  classical
  have hpoint (y : ℝ) : (∑ i ∈ I, w i * f i y) ^ 2 ≤ C * ∑ i ∈ I, w i * f i y ^ 2 := by
    let J := I.filter (fun i ↦ f i y ≠ 0)
    have hJ : J ⊆ I := Finset.filter_subset _ _
    have he : (∑ i ∈ J, w i * f i y) = ∑ i ∈ I, w i * f i y := by
      apply Finset.sum_subset hJ
      intro i hi hnot
      have hz : f i y = 0 := Classical.not_not.mp fun hn ↦ hnot (Finset.mem_filter.mpr ⟨hi, hn⟩)
      rw [hz, mul_zero]
    have hs :=
      Finset.sum_mul_sq_le_sq_mul_sq J (fun i ↦ Real.sqrt (w i)) (fun i ↦ Real.sqrt (w i) * f i y)
    have e₁ (i : ι) (hi : i ∈ J) : Real.sqrt (w i) * (Real.sqrt (w i) * f i y) = w i * f i y := by
      rw [← mul_assoc, Real.mul_self_sqrt (hw i (hJ hi))]
    have e₂ (i : ι) (hi : i ∈ J) : Real.sqrt (w i) ^ 2 = w i := Real.sq_sqrt (hw i (hJ hi))
    have e₃ (i : ι) (hi : i ∈ J) : (Real.sqrt (w i) * f i y) ^ 2 = w i * f i y ^ 2 := by
      rw [mul_pow, e₂ i hi]
    rw [Finset.sum_congr rfl e₁, Finset.sum_congr rfl e₂, Finset.sum_congr rfl e₃, he] at hs
    have hn (i : ι) (hi : i ∈ I) : 0 ≤ w i * f i y ^ 2 := mul_nonneg (hw i hi) (sq_nonneg _)
    exact
      hs.trans
        (mul_le_mul (h y) (Finset.sum_le_sum_of_subset_of_nonneg hJ fun i hi _ ↦ hn i hi)
          (Finset.sum_nonneg fun i hi ↦ hn i (hJ hi)) hC)
  have hL : MeasureTheory.MemLp (fun y ↦ ∑ i ∈ I, w i * f i y) 2 MeasureTheory.volume :=
    MeasureTheory.memLp_finsetSum I fun i hi ↦ (hf i hi).const_mul _
  have hR (i : ι) (hi : i ∈ I) : MeasureTheory.Integrable (fun y ↦ w i * f i y ^ 2) :=
    (hf i hi).integrable_sq.const_mul _
  have hh :=
    MeasureTheory.integral_mono hL.integrable_sq
      ((MeasureTheory.integrable_finsetSum I hR).const_mul C) hpoint
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum I hR] at hh
  simpa only [MeasureTheory.integral_const_mul] using hh

/-- Bound the second-Poisson moment by the total totient weight of the
translates active at each point and the energies of the dilated inputs.
The overlap bound may vary with the output index. -/
theorem second_poisson_moment_le_of_overlap {ι : Type*} {q : ℕ} [NeZero q] (V : Finset ι)
    (S : ι → Finset ℤ) (c : ι → ℤ) (d : ι → ℝ) (hd : ∀ j ∈ V, d j ≠ 0) (ψ : ℝ → ℝ) (F : ι → ℝ → ℝ)
    {B : ℝ} (hψI : MeasureTheory.Integrable ψ) (hψ : ∀ x, 0 ≤ ψ x) (hB : ∀ x, ψ x ≤ B)
    (hF : ∀ j ∈ V, MeasureTheory.Integrable (F j)) (hF₀ : ∀ j ∈ V, ∀ x, 0 ≤ F j x) (C : ι → ℝ)
    (hC : ∀ b ∈ V, 0 ≤ C b) :
    let P (r : ℕ) (b j : ι) :=
      ((S j).filter (fun n ↦ (r : ℤ) ∣ n + (c j - c b))).image (fun n ↦ (n + (c j - c b)) / (r : ℤ))
    let g (j : ι) (y : ℝ) := affineSmooth ψ (F j) ((y - (c j : ℝ)) / d j)
    let I (b : ι) := q.divisors.sigma (fun r ↦ V.sigma (P r b))
    (∀ b ∈ V,
        ∀ y,
          (∑ i ∈ (I b).filter (fun i ↦ g i.2.1 (y + (i.1 : ℝ) * (i.2.2 : ℝ)) ≠ 0),
              (i.1.totient : ℝ)) ≤
            C b) →
      (∑ b ∈ V,
          ∫ x : ℝ,
            (∑ j ∈ V,
                ∑ n ∈ S j,
                  (Int.gcd (q : ℤ) (n + (c j - c b)) : ℝ) *
                    affineSmooth ψ (F j) ((d b * x + (n : ℝ)) / d j)) ^
              2) ≤
        ∑ b ∈ V,
          |d b|⁻¹ *
            (C b *
              ∑ r ∈ q.divisors,
                (r.totient : ℝ) * ∑ j ∈ V, ((P r b j).card : ℝ) * (∫ y : ℝ, g j y ^ 2)) := by
  intro P g I h
  rw [second_poisson_moment_eq_translates]
  refine Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg _))
  let f (i : Σ _ : ℕ, Σ _ : ι, ℤ) (y : ℝ) := g i.2.1 (y + (i.1 : ℝ) * (i.2.2 : ℝ))
  have hf (i : Σ _ : ℕ, Σ _ : ι, ℤ) (hi : i ∈ I b) :
    MeasureTheory.MemLp (f i) 2 MeasureTheory.volume := by
    have hj := (Finset.mem_sigma.mp (Finset.mem_sigma.mp hi).2).1
    dsimp only [f, g]
    simp only [sub_eq_add_neg, add_assoc, div_eq_inv_mul, mul_add]
    exact
      affineSmooth_comp_memLp_two ψ (F i.2.1) (inv_ne_zero (hd _ hj)) _ hψI hψ hB (hF _ hj)
        (hF₀ _ hj)
  have hh :=
    integral_weighted_sq_le_of_overlap (I b) (fun i ↦ (i.1.totient : ℝ)) f
      (fun _ _ ↦ Nat.cast_nonneg _) hf (hC b hb) (h b hb)
  have he (i : Σ _ : ℕ, Σ _ : ι, ℤ) : (∫ y : ℝ, f i y ^ 2) = ∫ y : ℝ, g i.2.1 y ^ 2 :=
    MeasureTheory.integral_add_right_eq_self (fun y ↦ g i.2.1 y ^ 2) _
  simp only [he, I, Finset.sum_sigma, f, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hh
  exact hh

/-- Among the translates with step r, at most twice the support radius
divided by r plus one can be nonzero at a fixed point. -/
theorem active_translate_card_le (P : Finset ℤ) (g : ℝ → ℝ) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (c y : ℝ) (hg : ∀ x, g x ≠ 0 → |x - c| < R) :
    ((P.filter (fun k : ℤ ↦ g (y + r * (k : ℝ)) ≠ 0)).card : ℝ) ≤ 2 * (R / r) + 1 := by
  have hs :
    P.filter (fun k : ℤ ↦ g (y + r * (k : ℝ)) ≠ 0) ⊆
      shiftedFrequencyBlock ((c - y) / r) (R / r) := by
    intro k hk
    rw [mem_shiftedFrequencyBlock, lt_div_iff₀ hr]
    have he : ((k : ℝ) - (c - y) / r) * r = y + r * (k : ℝ) - c := by
      rw [sub_mul, div_mul_cancel₀ _ hr.ne', mul_comm (k : ℝ)]
      abel
    have h := hg _ (Finset.mem_filter.mp hk).2
    rwa [← he, abs_mul, abs_of_pos hr] at h
  exact
    (Nat.cast_le.mpr (Finset.card_le_card hs)).trans
      (shiftedFrequencyBlock_card_le _ (div_nonneg hR hr.le))

/-- Bound the active totient weight in the second-Poisson overlap estimate
by counting lattice points separately for each divisor and input support. -/
theorem active_totient_weight_le {ι : Type*} {q : ℕ} [NeZero q] (V : Finset ι)
    (P : ℕ → ι → Finset ℤ) (g : ι → ℝ → ℝ) (c R : ι → ℝ) (hR : ∀ j ∈ V, 0 ≤ R j)
    (hg : ∀ j ∈ V, ∀ x, g j x ≠ 0 → |x - c j| < R j) (y : ℝ) :
    (∑
        i ∈
          (q.divisors.sigma (fun r ↦ V.sigma (P r))).filter
            (fun i ↦ g i.2.1 (y + (i.1 : ℝ) * (i.2.2 : ℝ)) ≠ 0),
        (i.1.totient : ℝ)) ≤
      ∑ r ∈ q.divisors, ∑ j ∈ V, (r.totient : ℝ) * (2 * (R j / (r : ℝ)) + 1) := by
  rw [Finset.sum_filter, Finset.sum_sigma]
  simp only [Finset.sum_sigma]
  refine Finset.sum_le_sum fun r hr ↦ Finset.sum_le_sum fun j hj ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hr₀ : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hr)
  exact
    mul_le_mul_of_nonneg_left
      (active_translate_card_le (P r j) (g j) (hR j hj) hr₀ (c j) y (hg j hj)) (Nat.cast_nonneg _)

/-- For compactly supported smoothing, the active totient weight is
uniformly bounded in the output coordinate and each finite shift window.
The radius of the dilated input is the slope magnitude times the sum of the
kernel and input support radii. -/
theorem smoothed_totient_weight_le {ι : Type*} {q : ℕ} [NeZero q] (V : Finset ι)
    (P : ℕ → ι → Finset ℤ) (c d Y : ι → ℝ) (ψ : ℝ → ℝ) (F : ι → ℝ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hY : ∀ j ∈ V, 0 ≤ Y j) (hd : ∀ j ∈ V, d j ≠ 0) (hψ : ∀ x, ψ x ≠ 0 → |x| < K)
    (hF : ∀ j ∈ V, ∀ x, F j x ≠ 0 → |x| ≤ Y j) (y : ℝ) :
    let g (j : ι) (x : ℝ) := affineSmooth ψ (F j) ((x - c j) / d j)
    let R (j : ι) := |d j| * (K + Y j)
    (∑
        i ∈
          (q.divisors.sigma (fun r ↦ V.sigma (P r))).filter
            (fun i ↦ g i.2.1 (y + (i.1 : ℝ) * (i.2.2 : ℝ)) ≠ 0),
        (i.1.totient : ℝ)) ≤
      ∑ r ∈ q.divisors, ∑ j ∈ V, (r.totient : ℝ) * (2 * (R j / (r : ℝ)) + 1) := by
  intro g R
  have hR (j : ι) (hj : j ∈ V) : 0 ≤ R j := mul_nonneg (abs_nonneg _) (add_nonneg hK (hY j hj))
  refine active_totient_weight_le V P g c R hR (fun j hj x hx ↦ ?_) y
  have hh := affineSmooth_support_radius ψ (F j) hψ (hF j hj) hx
  rw [abs_div, div_lt_iff₀ (abs_pos.mpr (hd j hj)), mul_comm] at hh
  exact hh

/-- Bound the compactly smoothed second-Poisson moment by the support
radii and the translated input energies, with no separate overlap hypothesis. -/
theorem second_poisson_moment_le_of_radii {ι : Type*} {q : ℕ} [NeZero q] (V : Finset ι)
    (S : ι → Finset ℤ) (c : ι → ℤ) (d Y : ι → ℝ) (hd : ∀ j ∈ V, d j ≠ 0) (ψ : ℝ → ℝ) (F : ι → ℝ → ℝ)
    {B K : ℝ} (hψI : MeasureTheory.Integrable ψ) (hψ : ∀ x, 0 ≤ ψ x) (hB : ∀ x, ψ x ≤ B)
    (hF : ∀ j ∈ V, MeasureTheory.Integrable (F j)) (hF₀ : ∀ j ∈ V, ∀ x, 0 ≤ F j x) (hK : 0 ≤ K)
    (hY : ∀ j ∈ V, 0 ≤ Y j) (hψs : ∀ x, ψ x ≠ 0 → |x| < K)
    (hFs : ∀ j ∈ V, ∀ x, F j x ≠ 0 → |x| ≤ Y j) :
    let P (r : ℕ) (b j : ι) :=
      ((S j).filter (fun n ↦ (r : ℤ) ∣ n + (c j - c b))).image (fun n ↦ (n + (c j - c b)) / (r : ℤ))
    let g (j : ι) (y : ℝ) := affineSmooth ψ (F j) ((y - (c j : ℝ)) / d j)
    let C := ∑ r ∈ q.divisors, ∑ j ∈ V, (r.totient : ℝ) * (2 * ((|d j| * (K + Y j)) / (r : ℝ)) + 1)
    (∑ b ∈ V,
        ∫ x : ℝ,
          (∑ j ∈ V,
              ∑ n ∈ S j,
                (Int.gcd (q : ℤ) (n + (c j - c b)) : ℝ) *
                  affineSmooth ψ (F j) ((d b * x + (n : ℝ)) / d j)) ^
            2) ≤
      ∑ b ∈ V,
        |d b|⁻¹ *
          (C *
            ∑ r ∈ q.divisors,
              (r.totient : ℝ) * ∑ j ∈ V, ((P r b j).card : ℝ) * (∫ y : ℝ, g j y ^ 2)) := by
  intro P g C
  have hC : 0 ≤ C := by
    refine Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun j hj ↦ ?_
    exact
      mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg
          (mul_nonneg zero_le_two
            (div_nonneg (mul_nonneg (abs_nonneg _) (add_nonneg hK (hY j hj))) (Nat.cast_nonneg _)))
          zero_le_one)
  refine
    second_poisson_moment_le_of_overlap V S c d hd ψ F hψI hψ hB hF hF₀ (fun _ ↦ C) (fun _ _ ↦ hC)
      (fun b _ y ↦ ?_)
  exact
    smoothed_totient_weight_le (q := q) V (fun r ↦ P r b) (fun j ↦ (c j : ℝ)) d Y ψ F hK hY hd hψs
      hFs y

/-- The indices of the progression r k - c in the closed window [-N,N]
have cardinality at most 2N/r + 1, uniformly in the residue shift c. -/
theorem progression_window_card_le {r : ℕ} (hr : 0 < r) (c : ℤ) {N : ℝ} (hN : 0 ≤ N) :
    (((Finset.Icc ⌈-N⌉ ⌊N⌋).filter (fun n ↦ (r : ℤ) ∣ n + c)).image
          (fun n ↦ (n + c) / (r : ℤ))).card ≤
      (2 * (N / (r : ℝ)) + 1 : ℝ) := by
  have hr₀ : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  refine
    (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans
      (int_closed_window_card_le ((c : ℝ) / (r : ℝ)) (div_nonneg hN hr₀.le))
  intro k hk
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨hn, hdvd⟩ := Finset.mem_filter.mp hn
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
  have he : (((n + c) / (r : ℤ) : ℤ) : ℝ) = ((n : ℝ) + (c : ℝ)) / (r : ℝ) := by
    apply (eq_div_iff hr₀.ne').mpr
    rw [mul_comm]
    exact_mod_cast Int.mul_ediv_cancel' hdvd
  refine Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
  · rw [he, ← sub_div, div_le_div_iff_of_pos_right hr₀, sub_eq_add_neg, add_comm (n : ℝ)]
    exact add_le_add_right (Int.ceil_le.mp hl) _
  · rw [he, ← add_div, div_le_div_iff_of_pos_right hr₀, add_comm (n : ℝ)]
    exact add_le_add_right (Int.le_floor.mp hu) _

/-- Under normalized smoothing, the squared energy of a translated and
dilated input is bounded by its original energy times the absolute slope. -/
theorem smoothed_affine_energy_le (ψ f : ℝ → ℝ) (d c : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hψ : MeasureTheory.Integrable ψ) (hψ₀ : ∀ x, 0 ≤ ψ x) (hψ₁ : (∫ x, ψ x) = 1)
    (hf : MeasureTheory.Integrable f) (hfC : ∀ x, ‖f x‖ ≤ C) :
    (∫ y : ℝ, affineSmooth ψ f ((y - c) / d) ^ 2) ≤ |d| * ∫ y : ℝ, f y ^ 2 := by
  let g (y : ℝ) := affineSmooth ψ f y ^ 2
  change (∫ y : ℝ, g ((y - c) / d)) ≤ _
  have he : (∫ y : ℝ, g ((y - c) / d)) = |d| * ∫ y : ℝ, g y := by
    simp only [sub_eq_add_neg]
    calc
      _ = ∫ y : ℝ, g (y / d) := MeasureTheory.integral_add_right_eq_self (fun y ↦ g (y / d)) (-c)
      _ = _ := by
        simp only [div_eq_inv_mul]
        rw [MeasureTheory.Measure.integral_comp_mul_left g]
        simp only [inv_inv, smul_eq_mul]
  rw [he]
  exact
    mul_le_mul_of_nonneg_left (affineSmooth_sq_integral_le ψ f hC hψ hψ₀ hψ₁ hf hfC) (abs_nonneg _)

/-- For symmetric finite shift windows and a normalized smoothing kernel,
bound the second-Poisson moment using the original input energies.
The two radius factors count the active translates and the retained shifts. -/
theorem second_poisson_moment_le_of_windows {ι : Type*} {q : ℕ} [NeZero q] (V : Finset ι)
    (c : ι → ℤ) (d Y N : ι → ℝ) (hd : ∀ j ∈ V, d j ≠ 0) (hN : ∀ j ∈ V, 0 ≤ N j) (ψ : ℝ → ℝ)
    (F : ι → ℝ → ℝ) {B K M : ℝ} (hψI : MeasureTheory.Integrable ψ) (hψ : ∀ x, 0 ≤ ψ x)
    (hB : ∀ x, ψ x ≤ B) (hF : ∀ j ∈ V, MeasureTheory.Integrable (F j))
    (hF₀ : ∀ j ∈ V, ∀ x, 0 ≤ F j x) (hK : 0 ≤ K) (hY : ∀ j ∈ V, 0 ≤ Y j)
    (hψs : ∀ x, ψ x ≠ 0 → |x| < K) (hFs : ∀ j ∈ V, ∀ x, F j x ≠ 0 → |x| ≤ Y j)
    (hψ₁ : (∫ x, ψ x) = 1) (hM : 0 ≤ M) (hFM : ∀ j ∈ V, ∀ x, ‖F j x‖ ≤ M) :
    let S (j : ι) := Finset.Icc ⌈-N j⌉ ⌊N j⌋
    let C := ∑ r ∈ q.divisors, ∑ j ∈ V, (r.totient : ℝ) * (2 * ((|d j| * (K + Y j)) / (r : ℝ)) + 1)
    (∑ b ∈ V,
        ∫ x : ℝ,
          (∑ j ∈ V,
              ∑ n ∈ S j,
                (Int.gcd (q : ℤ) (n + (c j - c b)) : ℝ) *
                  affineSmooth ψ (F j) ((d b * x + (n : ℝ)) / d j)) ^
            2) ≤
      (∑ b ∈ V, |d b|⁻¹) *
        (C *
          ∑ r ∈ q.divisors,
            (r.totient : ℝ) *
              ∑ j ∈ V, (2 * (N j / (r : ℝ)) + 1) * (|d j| * ∫ y : ℝ, F j y ^ 2)) := by
  intro S C
  refine
    (second_poisson_moment_le_of_radii V S c d Y hd ψ F hψI hψ hB hF hF₀ hK hY hψs hFs).trans ?_
  rw [Finset.sum_mul]
  have hC : 0 ≤ C :=
    Finset.sum_nonneg fun r _ ↦
      Finset.sum_nonneg fun j hj ↦
        mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg
            (mul_nonneg zero_le_two
              (div_nonneg (mul_nonneg (abs_nonneg _) (add_nonneg hK (hY j hj)))
                (Nat.cast_nonneg _)))
            zero_le_one)
  refine
    Finset.sum_le_sum fun b _ ↦
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC) (inv_nonneg.mpr (abs_nonneg _))
  refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun j hj ↦ ?_
  exact
    mul_le_mul (progression_window_card_le (Nat.pos_of_mem_divisors hr) (c j - c b) (hN j hj))
      (smoothed_affine_energy_le ψ (F j) (d j) (c j : ℝ) hM hψI hψ hψ₁ (hF j hj) (hFM j hj))
      (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
      (add_nonneg (mul_nonneg zero_le_two (div_nonneg (hN j hj) (Nat.cast_nonneg _))) zero_le_one)

/-- Sum the lattice-count factor against the totient weights of the
divisors of q. The constant term sums to q and the radius term retains the
normalized totient sum. -/
theorem sum_totient_window_eq (q : ℕ) [NeZero q] (N : ℝ) :
    (∑ r ∈ q.divisors, (r.totient : ℝ) * (2 * (N / (r : ℝ)) + 1)) =
      (q : ℝ) + 2 * N * ∑ r ∈ q.divisors, (r.totient : ℝ) / (r : ℝ) := by
  have hq : (∑ r ∈ q.divisors, (r.totient : ℝ)) = (q : ℝ) := by exact_mod_cast Nat.sum_totient q
  rw [Finset.mul_sum, ← hq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [div_eq_mul_inv]
  ring

/-- Factor the divisor sum of weighted window counts by input index. -/
theorem sum_totient_weighted_windows_eq {ι : Type*} (q : ℕ) [NeZero q] (V : Finset ι)
    (N w : ι → ℝ) :
    (∑ r ∈ q.divisors, (r.totient : ℝ) * ∑ j ∈ V, (2 * (N j / (r : ℝ)) + 1) * w j) =
      ∑ j ∈ V, ((q : ℝ) + 2 * N j * ∑ r ∈ q.divisors, (r.totient : ℝ) / (r : ℝ)) * w j := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [← mul_assoc, ← Finset.sum_mul, sum_totient_window_eq]
  rw [← Finset.mul_sum]

/-- Factor the active lattice-count bound into a constant contribution
for each input and a radius contribution weighted by normalized totients. -/
theorem sum_totient_overlap_eq {ι : Type*} (q : ℕ) [NeZero q] (V : Finset ι) (N : ι → ℝ) :
    (∑ r ∈ q.divisors, ∑ j ∈ V, (r.totient : ℝ) * (2 * (N j / (r : ℝ)) + 1)) =
      ∑ j ∈ V, ((q : ℝ) + 2 * N j * ∑ r ∈ q.divisors, (r.totient : ℝ) / (r : ℝ)) := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ sum_totient_window_eq q (N j)

/-- The normalized totient factor lies between zero and the divisor count.
This allows any divisor-count bound for the modulus to be used for the radius terms. -/
theorem normalized_totient_sum_bounds (q : ℕ) :
    0 ≤ (∑ r ∈ q.divisors, (r.totient : ℝ) / (r : ℝ)) ∧
      (∑ r ∈ q.divisors, (r.totient : ℝ) / (r : ℝ)) ≤ (q.divisors.card : ℝ) := by
  refine ⟨Finset.sum_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  calc
    _ ≤ ∑ _ ∈ q.divisors, (1 : ℝ) := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hr)), one_mul]
      exact Nat.cast_le.mpr (Nat.totient_le r)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem window_energy_mono {a b c d u v e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (h : u ≤ v) :
    a * (b * (c * (d * Real.sqrt u) + e)) ≤ a * (b * (c * (d * Real.sqrt v) + e)) :=
  mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) hd) hc) le_rfl)
      hb)
    ha

/-- Bound the retained dual-window energy by the energies and masses of
the original inputs when the normalized smoothing kernel has compact support. -/
theorem affine_lattice_windows_le_energy {ι : Type*} {q : ℕ} [NeZero q] (V : Finset ι) (d : ι → ℝ)
    (c : ι → ℤ) (hd : ∀ b ∈ V, d b ≠ 0) (F : ι → ℝ → ℝ) (Y : ι → ℝ) (X : ℝ) (U K : Finset ℤ)
    (hU : ∀ j ∈ U, j ≠ 0) (hF : ∀ b ∈ V, MeasureTheory.Integrable (F b))
    (hF₀ : ∀ b ∈ V, ∀ x, 0 ≤ F b x)
    (hF₂ : ∀ b ∈ V, MeasureTheory.MemLp (F b) 2 MeasureTheory.volume)
    (hX : ∀ b ∈ V, ∀ x, F b x ≠ 0 → |d b * x| ≤ X) (hY : ∀ b ∈ V, ∀ x, F b x ≠ 0 → |x| ≤ Y b)
    (χ : SchwartzMap ℝ ℂ) {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (m : ℕ)
    (hχ : ∀ x : ℝ, 1 < |x| → χ x = 0) (hχreal : ∀ x : ℝ, ((χ x).re : ℂ) = χ x)
    (hχ₀ : ∀ x : ℝ, 0 ≤ (χ x).re) (hK : ∀ k ∈ K, k ∈ Finset.Icc ⌈-L⌉ ⌊L⌋ ∧ 1 ≤ (χ ((k : ℝ) / L)).re)
    (ψ : ℝ → ℝ) {T B H M : ℝ} (hT₀ : 0 ≤ T) (hψI : MeasureTheory.Integrable ψ) (hψ : ∀ x, 0 ≤ ψ x)
    (hm : Measurable ψ) (hB : ∀ x, ψ x ≤ B) (hT : ∀ j ∈ V, ∀ x, |x| < (q : ℝ) * R / |d j| → T ≤ ψ x)
    (hX₀ : 0 ≤ X) (hY₀ : ∀ j ∈ V, 0 ≤ Y j) (hH : 0 ≤ H) (hψs : ∀ x, ψ x ≠ 0 → |x| < H)
    (hψ₁ : (∫ x, ψ x) = 1) (hM : 0 ≤ M) (hFM : ∀ j ∈ V, ∀ x, ‖F j x‖ ≤ M) :
    let Z := R / (q : ℝ)
    let A (t : ℝ) (b : ι) (n : ℤ) :=
      Complex.exp ((-2 * Real.pi * ((n : ℝ) / (q : ℝ)) * (c b : ℝ) : ℝ) * Complex.I) *
        FourierTransform.fourier (fun x ↦ (F b x : ℂ)) (d b * ((n : ℝ) / (q : ℝ) + t))
    let N (j : ι) := X + |d j| * (H + Y j)
    let Q := ∑ r ∈ q.divisors, (r.totient : ℝ) / (r : ℝ)
    let C := ∑ j ∈ V, ((q : ℝ) + 2 * (|d j| * (H + Y j)) * Q)
    let J :=
      (∑ b ∈ V, |d b|⁻¹) * (C * ∑ j ∈ V, ((q : ℝ) + 2 * N j * Q) * (|d j| * ∫ y : ℝ, F j y ^ 2))
    let D := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ y : ℝ, ‖iteratedDeriv (m + 2) χ y‖
    let E :=
      L *
        (((1 + (R ^ 2)⁻¹) * (D * (L ^ (m + 2))⁻¹) * (R ^ m)⁻¹) *
          ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹)
    let B₀ :=
      (L * ‖χ.toLp 1‖) * (Real.sqrt (∑ b ∈ V, ∫ x : ℝ, F b x ^ 2) * Real.sqrt J) +
        (∑ j ∈ V, ((q : ℝ) * T * E) * ∫ y : ℝ, F j y) * (∑ b ∈ V, ∫ x : ℝ, F b x)
    (q : ℝ) * T *
        (∑ j ∈ U,
          ∑ k ∈ K,
            ∫ ξ in {ξ : ℝ | k ∈ shiftedFrequencyBlock ((q : ℝ) * ξ / (j : ℝ)) R},
              (|(j : ℝ)|⁻¹ * ‖∑ b ∈ V, A (ξ / (j : ℝ) - (k : ℝ) / (q : ℝ)) b k‖) ^ 2) ≤
      (∑ j ∈ U, |(j : ℝ)|⁻¹) * (2 * Z * B₀) := by
  intro Z A N Q C J D E B₀
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hR₀ : 0 ≤ R := hR.le
  have hN (j : ι) (hj : j ∈ V) : 0 ≤ N j :=
    add_nonneg hX₀ (mul_nonneg (abs_nonneg _) (add_nonneg hH (hY₀ j hj)))
  have hJ :=
    second_poisson_moment_le_of_windows (q := q) V c d Y N hd hN ψ F hψI hψ hB hF hF₀ hH hY₀ hψs hY
      hψ₁ hM hFM
  dsimp only at hJ
  rw [sum_totient_overlap_eq, sum_totient_weighted_windows_eq] at hJ
  have hWin :=
    affine_lattice_windows_le_smooth (q := q) V d c hd F Y X U K hU hF hF₀ hF₂ hX hY χ hL hR m hχ
      hχreal hχ₀ hK ψ hT₀ hψI hψ hm hB hT H hψs
  have h₁ : 0 ≤ ∑ j ∈ U, |(j : ℝ)|⁻¹ := Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (abs_nonneg _)
  have h₂ : 0 ≤ 2 * Z := mul_nonneg zero_le_two (div_nonneg hR₀ hq)
  have hh :=
    window_energy_mono h₁ h₂ (mul_nonneg hL.le (norm_nonneg (χ.toLp 1)))
      (Real.sqrt_nonneg (∑ b ∈ V, ∫ x : ℝ, F b x ^ 2)) (e :=
      (∑ j ∈ V, ((q : ℝ) * T * E) * ∫ y : ℝ, F j y) * (∑ b ∈ V, ∫ x : ℝ, F b x)) hJ
  exact hWin.trans hh

/-- In a bilinear pairing with a compactly supported outer input, intersect
any finite shift window with the interval forced by the two spatial supports.
The gcd weights and the integrand are preserved on that intersection. -/
theorem second_poisson_pair_trim_eq {κ : Type*} (V : Finset κ) (S : κ → Finset ℤ) (q : ℕ)
    (c : κ → ℤ) (a : ℝ) (d Y : κ → ℝ) (ψ h : ℝ → ℝ) (F : κ → ℝ → ℝ) {H X : ℝ}
    (hd : ∀ j ∈ V, d j ≠ 0) (hh : ∀ x, h x ≠ 0 → |a * x| ≤ X) (hψ : ∀ x, ψ x ≠ 0 → |x| < H)
    (hF : ∀ j ∈ V, ∀ x, F j x ≠ 0 → |x| ≤ Y j) :
    let N (j : κ) := X + |d j| * (H + Y j)
    let G (j : κ) (n : ℤ) (x : ℝ) :=
      (Int.gcd (q : ℤ) (n + c j) : ℝ) * affineSmooth ψ (F j) ((a * x + (n : ℝ)) / d j)
    (∫ x : ℝ, h x * ∑ j ∈ V, ∑ n ∈ S j, G j n x) =
      ∫ x : ℝ, h x * ∑ j ∈ V, ∑ n ∈ (S j).filter (fun n : ℤ ↦ |(n : ℝ)| ≤ N j), G j n x := by
  intro N G
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun x ↦ ?_
  by_cases hx : h x = 0
  · simp only [hx, zero_mul]
  refine congrArg (h x * ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot ↦ ?_
  have hzero : affineSmooth ψ (F j) ((a * x + (n : ℝ)) / d j) = 0 := by
    by_contra hne
    exact
      hnot
        (Finset.mem_filter.mpr
          ⟨hn, smoothed_pair_shift_le ψ (F j) (hd j hj) (hh x hx) hψ (hF j hj) hne⟩)
  dsimp only [G]
  rw [hzero, mul_zero]

/-- The product block for the smoothed affine moment, with a shift window
that may depend on the inner and outer integer slopes. -/
def affineSlopeBlock (V U D : Finset ℤ) (S : ℤ → ℤ → Finset ℤ) :
    Finset (Σ _ : ℤ, Σ _ : ℤ, Σ _ : ℤ, ℤ) :=
  V.sigma fun _ ↦ U.sigma fun a ↦ D.sigma fun d ↦ S a d

/-- Identify the grouped second-Poisson sum with the affine gcd sum.
The outer residue is negated to account for the difference of phases. -/
theorem affineSlopeBlock_sum_eq (q : ℕ) (V U D : Finset ℤ) (S : ℤ → ℤ → Finset ℤ) (g : ℤ → ℝ → ℝ)
    (b : ℤ) (x : ℝ) :
    affineGcdSum q (affineSlopeBlock V U D S) (fun i ↦ i.1) (fun i ↦ i.2.1) (fun i ↦ i.2.2.1)
        (fun i ↦ i.2.2.2) g (-b) x =
      ∑ j ∈ V,
        ∑ a ∈ U,
          ∑ d ∈ D,
            ∑ n ∈ S a d,
              (Int.gcd (q : ℤ) (n + (j * d - b * a)) : ℝ) *
                g j (((a : ℝ) * x + (n : ℝ)) / (d : ℝ)) := by
  simp only [affineGcdSum, affineSlopeBlock, Finset.sum_sigma, neg_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  have he : -(b * a) + j * d + n = n + (j * d - b * a) := by abel
  rw [he]

/-- Nonnegative affine gcd sums are monotone under enlargement of the
finite coefficient block. This preserves the grouping before squaring. -/
theorem affineGcdSum_le_of_subset {ι : Type*} (q : ℕ) {U W : Finset ι} (hUW : U ⊆ W)
    (b m₁ m₂ m₃ : ι → ℤ) (f : ℤ → ℝ → ℝ) (hf : ∀ j x, 0 ≤ f j x) (a : ℤ) (x : ℝ) :
    affineGcdSum q U b m₁ m₂ m₃ f a x ≤ affineGcdSum q W b m₁ m₂ m₃ f a x := by
  unfold affineGcdSum
  exact
    Finset.sum_le_sum_of_subset_of_nonneg hUW fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hf _ _)

/-- Enlarging the shift windows in a grouped affine slope block enlarges
the pointwise gcd sum for a nonnegative input family. -/
theorem affineSlopeBlock_sum_le (q : ℕ) (V U U₁ D : Finset ℤ) (S W : ℤ → ℤ → Finset ℤ)
    (hUU : U ⊆ U₁) (hSW : ∀ a ∈ U, ∀ d ∈ D, S a d ⊆ W a d) (g : ℤ → ℝ → ℝ) (hg : ∀ j x, 0 ≤ g j x)
    (b : ℤ) (x : ℝ) :
    affineGcdSum q (affineSlopeBlock V U D S) (fun i ↦ i.1) (fun i ↦ i.2.1) (fun i ↦ i.2.2.1)
        (fun i ↦ i.2.2.2) g (-b) x ≤
      affineGcdSum q (affineSlopeBlock V U₁ D W) (fun i ↦ i.1) (fun i ↦ i.2.1) (fun i ↦ i.2.2.1)
        (fun i ↦ i.2.2.2) g (-b) x := by
  refine affineGcdSum_le_of_subset q ?_ _ _ _ _ g hg (-b) x
  intro i hi
  obtain ⟨hj, ha⟩ := Finset.mem_sigma.mp hi
  obtain ⟨ha, hd⟩ := Finset.mem_sigma.mp ha
  obtain ⟨hd, hn⟩ := Finset.mem_sigma.mp hd
  exact
    Finset.mem_sigma.mpr
      ⟨hj, Finset.mem_sigma.mpr ⟨hUU ha, Finset.mem_sigma.mpr ⟨hd, hSW _ ha _ hd hn⟩⟩⟩

/-- The smoothed grouped moment is monotone under enlargement of the outer
slope block and the shift windows. -/
theorem smoothedSlopeMoment_le_of_subset (q : ℕ) (V U U₁ D : Finset ℤ) (S W : ℤ → ℤ → Finset ℤ)
    (hUU : U ⊆ U₁) (hSW : ∀ a ∈ U, ∀ d ∈ D, S a d ⊆ W a d) (hU : ∀ a ∈ U₁, a ≠ 0)
    (hD : ∀ d ∈ D, d ≠ 0) (ψ : ℝ → ℝ) (f : ℤ → ℝ → ℝ) {B : ℝ} (hψI : MeasureTheory.Integrable ψ)
    (hψ : ∀ x, 0 ≤ ψ x) (hB : ∀ x, ψ x ≤ B) (hf : ∀ j ∈ V, MeasureTheory.Integrable (f j))
    (hf₀ : ∀ j x, 0 ≤ f j x) :
    let g (j : ℤ) := affineSmooth ψ (f j)
    let A (L : Finset ℤ) (W : ℤ → ℤ → Finset ℤ) := affineSlopeBlock V L D W
    let G (L : Finset ℤ) (W : ℤ → ℤ → Finset ℤ) :=
      affineGcdSum q (A L W) (fun i ↦ i.1) (fun i ↦ i.2.1) (fun i ↦ i.2.2.1) (fun i ↦ i.2.2.2) g
    (∑ b ∈ V, ∫ x : ℝ, G U S (-b) x ^ 2) ≤
      affineGcdMoment q (A U₁ W) (fun i ↦ i.1) (fun i ↦ i.2.1) (fun i ↦ i.2.2.1) (fun i ↦ i.2.2.2)
        (V.image Neg.neg) g := by
  intro g A G
  have hg (j : ℤ) (x : ℝ) : 0 ≤ g j x := by
    dsimp only [g, affineSmooth]
    rw [MeasureTheory.convolution_eq_swap]
    exact MeasureTheory.integral_nonneg fun u ↦ mul_nonneg (hψ _) (hf₀ j u)
  have hI (L : Finset ℤ) (hL : L ⊆ U₁) (P : ℤ → ℤ → Finset ℤ) (b : ℤ) :
    MeasureTheory.MemLp (G L P (-b)) 2 MeasureTheory.volume := by
    unfold G affineGcdSum
    refine MeasureTheory.memLp_finsetSum (A L P) fun i hi ↦ ?_
    obtain ⟨hj, ha⟩ := Finset.mem_sigma.mp hi
    obtain ⟨ha, hdi⟩ := Finset.mem_sigma.mp ha
    have hd := (Finset.mem_sigma.mp hdi).1
    have hs : (i.2.1 : ℝ) / (i.2.2.1 : ℝ) ≠ 0 :=
      div_ne_zero (Int.cast_ne_zero.mpr (hU _ (hL ha))) (Int.cast_ne_zero.mpr (hD _ hd))
    have hm :=
      affineSmooth_comp_memLp_two ψ (f i.1) hs ((i.2.2.2 : ℝ) / (i.2.2.1 : ℝ)) hψI hψ hB (hf _ hj)
        (hf₀ _)
    simpa only [div_mul_eq_mul_div, ← add_div] using
      hm.const_mul (Int.gcd (q : ℤ) ((-b) * i.2.1 + i.1 * i.2.2.1 + i.2.2.2) : ℝ)
  unfold affineGcdMoment
  rw [Finset.sum_image]
  · refine Finset.sum_le_sum fun b _ ↦ ?_
    apply
      MeasureTheory.integral_mono (hI U hUU S b).integrable_sq
        (hI U₁ (fun _ h ↦ h) W b).integrable_sq
    intro x
    apply pow_le_pow_left₀ _ (affineSlopeBlock_sum_le q V U U₁ D S W hUU hSW g hg b x)
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hg i.1 _)
  · exact neg_injective.injOn

/-- A single symmetric shift window majorizes all localized windows in
the grouped smoothed moment when its radius bounds each support radius. -/
theorem smoothedSlopeMoment_le_of_radius (q : ℕ) (V U D : Finset ℤ) (N : ℤ → ℤ → ℝ) (M : ℝ)
    (hN : ∀ a ∈ U, ∀ d ∈ D, N a d ≤ M) (hU : ∀ a ∈ U, a ≠ 0) (hD : ∀ d ∈ D, d ≠ 0) (ψ : ℝ → ℝ)
    (f : ℤ → ℝ → ℝ) {B : ℝ} (hψI : MeasureTheory.Integrable ψ) (hψ : ∀ x, 0 ≤ ψ x)
    (hB : ∀ x, ψ x ≤ B) (hf : ∀ j ∈ V, MeasureTheory.Integrable (f j)) (hf₀ : ∀ j x, 0 ≤ f j x) :
    let S (a d : ℤ) := Finset.Icc ⌈-N a d⌉ ⌊N a d⌋
    let W := Finset.Icc ⌈-M⌉ ⌊M⌋
    let g (j : ℤ) := affineSmooth ψ (f j)
    (∑ b ∈ V,
        ∫ x : ℝ,
          (∑ j ∈ V,
              ∑ a ∈ U,
                ∑ d ∈ D,
                  ∑ n ∈ S a d,
                    (Int.gcd (q : ℤ) (n + (j * d - b * a)) : ℝ) *
                      g j (((a : ℝ) * x + (n : ℝ)) / (d : ℝ))) ^
            2) ≤
      affineGcdMoment q (affineSlopeBlock V U D (fun _ _ ↦ W)) (fun i ↦ i.1) (fun i ↦ i.2.1)
        (fun i ↦ i.2.2.1) (fun i ↦ i.2.2.2) (V.image Neg.neg) g := by
  intro S W g
  have hSW (a : ℤ) (ha : a ∈ U) (d : ℤ) (hd : d ∈ D) : S a d ⊆ W := by
    intro n hn
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
    exact
      Finset.mem_Icc.mpr
        ⟨(Int.ceil_mono (neg_le_neg (hN a ha d hd))).trans hl,
          hu.trans (Int.floor_mono (hN a ha d hd))⟩
  have h :=
    smoothedSlopeMoment_le_of_subset q V U U D S (fun _ _ ↦ W) (fun _ h ↦ h) hSW hU hD ψ f hψI hψ hB
      hf hf₀
  simpa only [affineSlopeBlock_sum_eq] using h

/-- Sum the second-Poisson pairings over both integer slopes before
applying Cauchy–Schwarz in the outer residue and spatial coordinate.
The localized term is majorized by the common-window smoothed moment. -/
theorem second_poisson_grouped_le {q : ℕ} [NeZero q] (V U D : Finset ℤ) (hU : ∀ a ∈ U, a ≠ 0)
    (hD : ∀ d ∈ D, d ≠ 0) (χ : SchwartzMap ℝ ℂ) {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    (hχ : ∀ x : ℝ, 1 < |x| → χ x = 0) (m : ℕ) (ψ : ℝ → ℝ) (f : ℤ → ℝ → ℝ) (X Y : ℤ → ℝ)
    {T B H M : ℝ} (hf : ∀ j ∈ V, MeasureTheory.Integrable (f j)) (hf₀ : ∀ j x, 0 ≤ f j x)
    (hf₂ : ∀ j ∈ V, MeasureTheory.MemLp (f j) 2 MeasureTheory.volume)
    (hX : ∀ b ∈ V, ∀ a ∈ U, ∀ x, f b x ≠ 0 → |(a : ℝ) * x| ≤ X a)
    (hY : ∀ j ∈ V, ∀ d ∈ D, ∀ x, f j x ≠ 0 → |x| ≤ Y d)
    (hN : ∀ a ∈ U, ∀ d ∈ D, X a + |(d : ℝ)| * (H + Y d) ≤ M) (hT₀ : 0 ≤ T)
    (hψI : MeasureTheory.Integrable ψ) (hψ : ∀ x, 0 ≤ ψ x) (hm : Measurable ψ) (hB : ∀ x, ψ x ≤ B)
    (hψs : ∀ x, ψ x ≠ 0 → |x| < H) (hT : ∀ d ∈ D, ∀ x, |x| < (q : ℝ) * R / |(d : ℝ)| → T ≤ ψ x) :
    let Q := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ y : ℝ, ‖iteratedDeriv (m + 2) χ y‖
    let E :=
      L *
        (((1 + (R ^ 2)⁻¹) * (Q * (L ^ (m + 2))⁻¹) * (R ^ m)⁻¹) *
          ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹)
    let e (b j a d : ℤ) (x : ℝ) :=
      ∫ u : ℝ,
        f j u *
          ‖∑ n ∈ Finset.Icc ⌈-L⌉ ⌊L⌋,
              scaledSchwartzCutoff χ hL.ne' n *
                Complex.exp
                  ((2 * Real.pi * (n : ℝ) *
                        (((d : ℝ) * u - (a : ℝ) * x + ((j * d - b * a : ℤ) : ℝ)) / (q : ℝ)) :
                      ℝ) *
                    Complex.I)‖
    let W := Finset.Icc ⌈-M⌉ ⌊M⌋
    let J :=
      affineGcdMoment q (affineSlopeBlock V U D (fun _ _ ↦ W)) (fun i ↦ i.1) (fun i ↦ i.2.1)
        (fun i ↦ i.2.2.1) (fun i ↦ i.2.2.2) (V.image Neg.neg) (fun j ↦ affineSmooth ψ (f j))
    (q : ℝ) * T * (∑ b ∈ V, ∫ x : ℝ, f b x * ∑ j ∈ V, ∑ a ∈ U, ∑ d ∈ D, e b j a d x) ≤
      (L * ‖χ.toLp 1‖) * (Real.sqrt (∑ b ∈ V, ∫ x : ℝ, f b x ^ 2) * Real.sqrt J) +
        (∑ j ∈ V, ∑ _ ∈ U, ∑ _ ∈ D, ((q : ℝ) * T * E) * ∫ u : ℝ, f j u) *
          (∑ b ∈ V, ∫ x : ℝ, f b x) := by
  intro Q E e W J
  let P := V.sigma fun _ ↦ U.sigma fun _ ↦ D
  have hp (p : Σ _ : ℤ, Σ _ : ℤ, ℤ) (h : p ∈ P) : p.1 ∈ V ∧ p.2.1 ∈ U ∧ p.2.2 ∈ D :=
    ⟨(Finset.mem_sigma.mp h).1, Finset.mem_sigma.mp (Finset.mem_sigma.mp h).2⟩
  have h :=
    second_poisson_family_local_moment_le (q := q) V P (fun b p ↦ p.1 * p.2.2 - b * p.2.1)
      (fun _ p ↦ (p.2.1 : ℝ)) (fun p ↦ (p.2.2 : ℝ))
      (fun _ _ p h ↦ Int.cast_ne_zero.mpr (hU _ (hp p h).2.1))
      (fun p h ↦ Int.cast_ne_zero.mpr (hD _ (hp p h).2.2)) χ hL hR hχ m ψ (fun p ↦ f p.1) f
      (fun p ↦ X p.2.1) (fun p ↦ Y p.2.2) (fun b _ ↦ hf₀ b) hf hf₂
      (fun b hb p h ↦ hX b hb p.2.1 (hp p h).2.1) (fun p h ↦ hY p.1 (hp p h).1 p.2.2 (hp p h).2.2)
      hT₀ hψI hψ (fun p h ↦ hf p.1 (hp p h).1) (fun p _ ↦ hf₀ p.1) hm hB
      (fun p h ↦ hT p.2.2 (hp p h).2.2) H hψs
  dsimp only at h
  simp only [P, Finset.sum_sigma] at h
  have hJ :=
    smoothedSlopeMoment_le_of_radius q V U D (fun a d ↦ X a + |(d : ℝ)| * (H + Y d)) M hN hU hD ψ f
      hψI hψ hB hf hf₀
  have hmain :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hJ)
        (Real.sqrt_nonneg (∑ b ∈ V, ∫ x : ℝ, f b x ^ 2)))
      (mul_nonneg hL.le (norm_nonneg (χ.toLp 1)))
  exact
    h.trans
      (add_le_add_left hmain
        ((∑ j ∈ V, ∑ _ ∈ U, ∑ _ ∈ D, ((q : ℝ) * T * E) * ∫ u : ℝ, f j u) *
          (∑ b ∈ V, ∫ x : ℝ, f b x)))

/-- In a paired Fourier-sample integral, uniformly bounded nonnegative
input weights cost at most the square of their common bound. The two
copies of the weight are removed before the spatial pairings are grouped. -/
theorem weighted_sample_square_le_integral {ι : Type*} (S : Finset ℤ) (V : Finset ι) (w : ℤ → ℝ)
    (hw : ∀ n ∈ S, 0 ≤ w n) (q t : ℝ) (d c a : ι → ℝ) (F : ι → ℝ → ℝ)
    (hF : ∀ b ∈ V, MeasureTheory.Integrable (F b)) (hF₀ : ∀ b ∈ V, ∀ x, 0 ≤ F b x) {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ b ∈ V, 0 ≤ a b ∧ a b ≤ C) :
    let A (b : ι) (n : ℤ) :=
      (a b : ℂ) *
        (Complex.exp ((-2 * Real.pi * ((n : ℝ) / q) * c b : ℝ) * Complex.I) *
          FourierTransform.fourier (fun x ↦ (F b x : ℂ)) (d b * ((n : ℝ) / q + t)))
    let K (b j : ι) (x y : ℝ) :=
      ‖∑ n ∈ S,
          (w n : ℂ) *
            Complex.exp
              ((2 * Real.pi * (n : ℝ) * ((d j * y - d b * x + (c j - c b)) / q) : ℝ) * Complex.I)‖
    (∑ n ∈ S, w n * ‖∑ b ∈ V, A b n‖ ^ 2) ≤
      C ^ 2 * ∑ b ∈ V, ∫ x : ℝ, F b x * ∑ j ∈ V, ∫ y : ℝ, F j y * K b j x y := by
  intro A K
  let G (b : ι) (x : ℝ) := a b * F b x
  have hG (b : ι) (hb : b ∈ V) := (hF b hb).const_mul (a b)
  have hG₀ (b : ι) (hb : b ∈ V) (x : ℝ) : 0 ≤ G b x := mul_nonneg (ha b hb).1 (hF₀ b hb x)
  have hfou (b : ι) (ξ : ℝ) :
    FourierTransform.fourier (fun x ↦ (G b x : ℂ)) ξ =
      (a b : ℂ) * FourierTransform.fourier (fun x ↦ (F b x : ℂ)) ξ := by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul, ←
      MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simp only [G, Complex.ofReal_mul, smul_eq_mul]
    ac_rfl
  have h := affine_sample_square_le_integral S V w hw q t d c G hG hG₀
  dsimp only at h
  simp only [hfou, mul_left_comm _ (↑(a _) : ℂ)] at h
  refine h.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb ↦ ?_
  rw [← MeasureTheory.integral_const_mul]
  have hI (j : ι) (hj : j ∈ V) :
    MeasureTheory.Integrable (fun x ↦ F b x * ∫ y : ℝ, F j y * K b j x y) := by
    let k (z : ℝ × ℝ) : ℂ :=
      ∑ n ∈ S,
        (w n : ℂ) *
          Complex.exp
            ((2 * Real.pi * (n : ℝ) * ((d j * z.2 - d b * z.1 + (c j - c b)) / q) : ℝ) * Complex.I)
    have hk : Continuous k := by
      dsimp only [k]; fun_prop
    have hkb (z : ℝ × ℝ) : ‖k z‖ ≤ ∑ n ∈ S, |w n| := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact
      (norm_double_phase_integral_le (F b) (F j) (fun _ ↦ 1) k (hF b hb) (hF j hj) (hF₀ b hb)
          (hF₀ j hj) (fun _ ↦ norm_one) hk.measurable hkb).1
  have hscaled (j : ι) (x : ℝ) :
    G b x * (∫ y : ℝ, G j y * K b j x y) = (a b * a j) * (F b x * ∫ y : ℝ, F j y * K b j x y) := by
    simp only [G, mul_assoc, MeasureTheory.integral_const_mul]
    ac_rfl
  change
    (∫ x : ℝ, G b x * ∑ j ∈ V, ∫ y : ℝ, G j y * K b j x y) ≤
      ∫ x : ℝ, C ^ 2 * (F b x * ∑ j ∈ V, ∫ y : ℝ, F j y * K b j x y)
  simp only [Finset.mul_sum, hscaled]
  rw [MeasureTheory.integral_finsetSum V (fun j hj ↦ (hI j hj).const_mul _),
    MeasureTheory.integral_finsetSum V (fun j hj ↦ (hI j hj).const_mul _)]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  simp only [MeasureTheory.integral_const_mul]
  exact
    mul_le_mul_of_nonneg_right
      (by
        rw [pow_two]; exact mul_le_mul (ha b hb).2 (ha j hj).2 (ha j hj).1 hC)
      (MeasureTheory.integral_nonneg fun x ↦
        mul_nonneg (hF₀ b hb x)
          (MeasureTheory.integral_nonneg fun y ↦ mul_nonneg (hF₀ j hj y) (norm_nonneg _)))

/-- Regroup the two residue–slope indices of a Fourier pairing by the
outer residue. The outer slope moves under the spatial integral so both
slopes can be summed before Cauchy–Schwarz. -/
theorem sum_slope_pair_integrals_eq (V U D : Finset ℤ) (f : ℤ → ℝ → ℝ) (e : ℤ → ℤ → ℤ → ℤ → ℝ → ℝ)
    (he :
      ∀ b ∈ V, ∀ a ∈ U, ∀ j ∈ V, ∀ d ∈ D, MeasureTheory.Integrable (fun x ↦ f b x * e b j a d x)) :
    (∑ b ∈ V, ∑ a ∈ U, ∫ x : ℝ, f b x * ∑ j ∈ V, ∑ d ∈ D, e b j a d x) =
      ∑ b ∈ V, ∫ x : ℝ, f b x * ∑ j ∈ V, ∑ a ∈ U, ∑ d ∈ D, e b j a d x := by
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hi (a : ℤ) (ha : a ∈ U) :
    MeasureTheory.Integrable (fun x ↦ f b x * ∑ j ∈ V, ∑ d ∈ D, e b j a d x) := by
    simp only [Finset.mul_sum]
    exact
      MeasureTheory.integrable_finsetSum V fun j hj ↦
        MeasureTheory.integrable_finsetSum D fun d hd ↦ he b hb a ha j hj d hd
  rw [← MeasureTheory.integral_finsetSum U hi]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun x ↦ ?_
  dsimp only
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The weighted Fourier samples of the residue–slope family are bounded
by the grouped spatial pairing used in the second Poisson estimate. -/
theorem slope_samples_le_grouped_integral (V D : Finset ℤ) (S : Finset ℤ) (w : ℤ → ℝ)
    (hw : ∀ n ∈ S, 0 ≤ w n) (q t : ℝ) (f : ℤ → ℝ → ℝ) (hf : ∀ b ∈ V, MeasureTheory.Integrable (f b))
    (hf₀ : ∀ b ∈ V, ∀ x, 0 ≤ f b x) {C : ℝ} (hC : 0 ≤ C) (hD : ∀ d ∈ D, 0 ≤ (d : ℝ) ∧ (d : ℝ) ≤ C) :
    let A (b d n : ℤ) :=
      (d : ℂ) *
        (Complex.exp ((-2 * Real.pi * ((n : ℝ) / q) * ((b * d : ℤ) : ℝ) : ℝ) * Complex.I) *
          FourierTransform.fourier (fun x ↦ (f b x : ℂ)) ((d : ℝ) * ((n : ℝ) / q + t)))
    let K (b j a d : ℤ) (x y : ℝ) :=
      ∑ n ∈ S,
        (w n : ℂ) *
          Complex.exp
            ((2 * Real.pi * (n : ℝ) *
                  (((d : ℝ) * y - (a : ℝ) * x + ((j * d - b * a : ℤ) : ℝ)) / q) :
                ℝ) *
              Complex.I)
    let e (b j a d : ℤ) (x : ℝ) := ∫ y : ℝ, f j y * ‖K b j a d x y‖
    (∑ n ∈ S, w n * ‖∑ b ∈ V, ∑ d ∈ D, A b d n‖ ^ 2) ≤
      C ^ 2 * ∑ b ∈ V, ∫ x : ℝ, f b x * ∑ j ∈ V, ∑ a ∈ D, ∑ d ∈ D, e b j a d x := by
  intro A K e
  let P := V.sigma fun _ ↦ D
  have hp (p : Σ _ : ℤ, ℤ) (h : p ∈ P) : p.1 ∈ V ∧ p.2 ∈ D := Finset.mem_sigma.mp h
  have hs :=
    weighted_sample_square_le_integral S P w hw q t (fun p ↦ (p.2 : ℝ))
      (fun p ↦ ((p.1 * p.2 : ℤ) : ℝ)) (fun p ↦ (p.2 : ℝ)) (fun p ↦ f p.1)
      (fun p h ↦ hf p.1 (hp p h).1) (fun p h ↦ hf₀ p.1 (hp p h).1) hC (fun p h ↦ hD p.2 (hp p h).2)
  dsimp only at hs
  simp only [P, Finset.sum_sigma, ← Int.cast_sub] at hs
  have he (b : ℤ) (hb : b ∈ V) (a : ℤ) (_ : a ∈ D) (j : ℤ) (hj : j ∈ V) (d : ℤ) (_ : d ∈ D) :
    MeasureTheory.Integrable (fun x ↦ f b x * e b j a d x) := by
    let k (z : ℝ × ℝ) := K b j a d z.1 z.2
    have hk : Continuous k := by
      dsimp only [k, K]; fun_prop
    have hkb (z : ℝ × ℝ) : ‖k z‖ ≤ ∑ n ∈ S, |w n| := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact
      (norm_double_phase_integral_le (f b) (f j) (fun _ ↦ 1) k (hf b hb) (hf j hj) (hf₀ b hb)
          (hf₀ j hj) (fun _ ↦ norm_one) hk.measurable hkb).1
  exact
    hs.trans (mul_le_mul_of_nonneg_left (sum_slope_pair_integrals_eq V D D f e he).le (sq_nonneg C))

/-- Bound the weighted residue–slope Fourier samples by the common-window
smoothed moment and the second-Poisson remainder, uniformly in the offset. -/
theorem slope_samples_le_smoothed_moment {q : ℕ} [NeZero q] (V D : Finset ℤ) (hD : ∀ d ∈ D, d ≠ 0)
    (χ : SchwartzMap ℝ ℂ) {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (hχ : ∀ x : ℝ, 1 < |x| → χ x = 0)
    (hχ₀ : ∀ x : ℝ, 0 ≤ (χ x).re) (hχreal : ∀ x : ℝ, ((χ x).re : ℂ) = χ x) (m : ℕ) (t : ℝ)
    (ψ : ℝ → ℝ) (f : ℤ → ℝ → ℝ) (X Y : ℤ → ℝ) {T B H M C : ℝ} (hC : 0 ≤ C)
    (hD₀ : ∀ d ∈ D, 0 ≤ (d : ℝ) ∧ (d : ℝ) ≤ C) (hf : ∀ j ∈ V, MeasureTheory.Integrable (f j))
    (hf₀ : ∀ j x, 0 ≤ f j x) (hf₂ : ∀ j ∈ V, MeasureTheory.MemLp (f j) 2 MeasureTheory.volume)
    (hX : ∀ b ∈ V, ∀ a ∈ D, ∀ x, f b x ≠ 0 → |(a : ℝ) * x| ≤ X a)
    (hY : ∀ j ∈ V, ∀ d ∈ D, ∀ x, f j x ≠ 0 → |x| ≤ Y d)
    (hN : ∀ a ∈ D, ∀ d ∈ D, X a + |(d : ℝ)| * (H + Y d) ≤ M) (hT₀ : 0 ≤ T)
    (hψI : MeasureTheory.Integrable ψ) (hψ : ∀ x, 0 ≤ ψ x) (hm : Measurable ψ) (hB : ∀ x, ψ x ≤ B)
    (hψs : ∀ x, ψ x ≠ 0 → |x| < H) (hT : ∀ d ∈ D, ∀ x, |x| < (q : ℝ) * R / |(d : ℝ)| → T ≤ ψ x) :
    let Q := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ y : ℝ, ‖iteratedDeriv (m + 2) χ y‖
    let E :=
      L *
        (((1 + (R ^ 2)⁻¹) * (Q * (L ^ (m + 2))⁻¹) * (R ^ m)⁻¹) *
          ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹)
    let w (n : ℤ) := (scaledSchwartzCutoff χ hL.ne' n).re
    let A (b d n : ℤ) :=
      (d : ℂ) *
        (Complex.exp ((-2 * Real.pi * ((n : ℝ) / (q : ℝ)) * ((b * d : ℤ) : ℝ) : ℝ) * Complex.I) *
          FourierTransform.fourier (fun x ↦ (f b x : ℂ)) ((d : ℝ) * ((n : ℝ) / (q : ℝ) + t)))
    let W := Finset.Icc ⌈-M⌉ ⌊M⌋
    let J :=
      affineGcdMoment q (affineSlopeBlock V D D (fun _ _ ↦ W)) (fun i ↦ i.1) (fun i ↦ i.2.1)
        (fun i ↦ i.2.2.1) (fun i ↦ i.2.2.2) (V.image Neg.neg) (fun j ↦ affineSmooth ψ (f j))
    (q : ℝ) * T * (∑ n ∈ Finset.Icc ⌈-L⌉ ⌊L⌋, w n * ‖∑ b ∈ V, ∑ d ∈ D, A b d n‖ ^ 2) ≤
      C ^ 2 *
        ((L * ‖χ.toLp 1‖) * (Real.sqrt (∑ b ∈ V, ∫ x : ℝ, f b x ^ 2) * Real.sqrt J) +
          (∑ j ∈ V, ∑ _ ∈ D, ∑ _ ∈ D, ((q : ℝ) * T * E) * ∫ u : ℝ, f j u) *
            (∑ b ∈ V, ∫ x : ℝ, f b x)) := by
  intro Q E w A W J
  have hw (n : ℤ) (_ : n ∈ Finset.Icc ⌈-L⌉ ⌊L⌋) : 0 ≤ w n := by
    dsimp only [w]
    rw [scaledSchwartzCutoff_apply]
    exact hχ₀ _
  have hwc (n : ℤ) : (w n : ℂ) = scaledSchwartzCutoff χ hL.ne' n := by
    dsimp only [w]
    rw [scaledSchwartzCutoff_apply]
    exact hχreal _
  have hs :=
    slope_samples_le_grouped_integral V D (Finset.Icc ⌈-L⌉ ⌊L⌋) w hw (q : ℝ) t f hf
      (fun j _ ↦ hf₀ j) hC hD₀
  dsimp only at hs
  simp only [hwc] at hs
  have h :=
    second_poisson_grouped_le (q := q) V D D hD hD χ hL hR hχ m ψ f X Y hf hf₀ hf₂ hX hY hN hT₀ hψI
      hψ hm hB hψs hT
  have hqT := mul_nonneg (Nat.cast_nonneg q) hT₀
  refine (mul_le_mul_of_nonneg_left hs hqT).trans ?_
  rw [mul_left_comm ((q : ℝ) * T)]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg C)

/-- Integrate a uniform weighted sample bound over the centered dual windows.
The interval length and the sum of inverse slope magnitudes give the
multiplicity factor in the resulting bound. -/
theorem sum_affine_windows_le_uniform (U K : Finset ℤ) (H : ℤ → ℝ → ℂ) (w : ℤ → ℝ)
    (hw : ∀ k ∈ K, 1 ≤ w k) (hH : ∀ k ∈ K, Continuous (H k)) (hU : ∀ j ∈ U, j ≠ 0) {q R P B : ℝ}
    (hq : 0 < q) (hR : 0 ≤ R) (hP : 0 ≤ P)
    (h : ∀ t, P * (∑ k ∈ K, w k * ‖H k ((k : ℝ) / q + t)‖ ^ 2) ≤ B) :
    P *
        (∑ j ∈ U,
          ∑ k ∈ K,
            ∫ ξ in {ξ : ℝ | k ∈ shiftedFrequencyBlock (q * ξ / (j : ℝ)) R},
              (|(j : ℝ)|⁻¹ * ‖H k (ξ / (j : ℝ))‖) ^ 2) ≤
      (∑ j ∈ U, |(j : ℝ)|⁻¹) * (2 * (R / q) * B) := by
  let I := Set.Icc (-(R / q)) (R / q)
  let G (t : ℝ) := ∑ k ∈ K, w k * ‖H k ((k : ℝ) / q + t)‖ ^ 2
  have hc : Continuous G :=
    continuous_finsetSum K fun k hk ↦
      continuous_const.mul (((hH k hk).comp (continuous_const.add continuous_id)).norm.pow 2)
  have hi : MeasureTheory.IntegrableOn (fun t ↦ P * G t) I :=
    (continuous_const.mul hc).continuousOn.integrableOn_compact isCompact_Icc
  have hfin : MeasureTheory.volume I ≠ ⊤ := by
    dsimp only [I]
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hInt :=
    MeasureTheory.setIntegral_mono_on hi (MeasureTheory.integrableOn_const (C := B) hfin)
      measurableSet_Icc (fun t _ ↦ h t)
  have hZ : 0 ≤ R / q := div_nonneg hR hq.le
  have hIcc : -(R / q) ≤ R / q := (neg_nonpos.mpr hZ).trans hZ
  dsimp only [I] at hInt
  rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le hIcc, sub_neg_eq_add, ← two_mul] at hInt
  have hwin := sum_affine_lattice_windows_le U K H w hw hH hU hq R
  refine (mul_le_mul_of_nonneg_left hwin hP).trans ?_
  rw [mul_left_comm P]
  exact mul_le_mul_of_nonneg_left hInt (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (abs_nonneg _))

/-- Integrate the residue–slope Fourier samples over the retained
dual-frequency windows and bound them by the smoothed affine moment. -/
theorem slope_windows_le_smoothed_moment {q : ℕ} [NeZero q] (V D U K : Finset ℤ)
    (hU : ∀ j ∈ U, j ≠ 0) (hD : ∀ d ∈ D, d ≠ 0) (χ : SchwartzMap ℝ ℂ) {L R R₀ : ℝ} (hL : 0 < L)
    (hR : 0 < R) (hR₀ : 0 ≤ R₀) (hχ : ∀ x : ℝ, 1 < |x| → χ x = 0) (hχ₀ : ∀ x : ℝ, 0 ≤ (χ x).re)
    (hχreal : ∀ x : ℝ, ((χ x).re : ℂ) = χ x) (m : ℕ) (ψ : ℝ → ℝ) (f : ℤ → ℝ → ℝ) (X Y : ℤ → ℝ)
    {T B H M C : ℝ} (hC : 0 ≤ C) (hD₀ : ∀ d ∈ D, 0 ≤ (d : ℝ) ∧ (d : ℝ) ≤ C)
    (hf : ∀ j ∈ V, MeasureTheory.Integrable (f j)) (hf₀ : ∀ j x, 0 ≤ f j x)
    (hf₂ : ∀ j ∈ V, MeasureTheory.MemLp (f j) 2 MeasureTheory.volume)
    (hX : ∀ b ∈ V, ∀ a ∈ D, ∀ x, f b x ≠ 0 → |(a : ℝ) * x| ≤ X a)
    (hY : ∀ j ∈ V, ∀ d ∈ D, ∀ x, f j x ≠ 0 → |x| ≤ Y d)
    (hN : ∀ a ∈ D, ∀ d ∈ D, X a + |(d : ℝ)| * (H + Y d) ≤ M) (hT₀ : 0 ≤ T)
    (hψI : MeasureTheory.Integrable ψ) (hψ : ∀ x, 0 ≤ ψ x) (hm : Measurable ψ) (hB : ∀ x, ψ x ≤ B)
    (hψs : ∀ x, ψ x ≠ 0 → |x| < H) (hT : ∀ d ∈ D, ∀ x, |x| < (q : ℝ) * R / |(d : ℝ)| → T ≤ ψ x)
    (hK : ∀ k ∈ K, k ∈ Finset.Icc ⌈-L⌉ ⌊L⌋ ∧ 1 ≤ (χ ((k : ℝ) / L)).re) :
    let Q := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ y : ℝ, ‖iteratedDeriv (m + 2) χ y‖
    let E :=
      L *
        (((1 + (R ^ 2)⁻¹) * (Q * (L ^ (m + 2))⁻¹) * (R ^ m)⁻¹) *
          ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹)
    let A (t : ℝ) (b d n : ℤ) :=
      (d : ℂ) *
        (Complex.exp ((-2 * Real.pi * ((n : ℝ) / (q : ℝ)) * ((b * d : ℤ) : ℝ) : ℝ) * Complex.I) *
          FourierTransform.fourier (fun x ↦ (f b x : ℂ)) ((d : ℝ) * ((n : ℝ) / (q : ℝ) + t)))
    let W := Finset.Icc ⌈-M⌉ ⌊M⌋
    let J :=
      affineGcdMoment q (affineSlopeBlock V D D (fun _ _ ↦ W)) (fun i ↦ i.1) (fun i ↦ i.2.1)
        (fun i ↦ i.2.2.1) (fun i ↦ i.2.2.2) (V.image Neg.neg) (fun j ↦ affineSmooth ψ (f j))
    let Z := R₀ / (q : ℝ)
    let F₀ (k : ℤ) (u : ℝ) := ∑ b ∈ V, ∑ d ∈ D, A (u - (k : ℝ) / (q : ℝ)) b d k
    (q : ℝ) * T *
        (∑ j ∈ U,
          ∑ k ∈ K,
            ∫ ξ in {ξ : ℝ | k ∈ shiftedFrequencyBlock ((q : ℝ) * ξ / (j : ℝ)) R₀},
              (|(j : ℝ)|⁻¹ * ‖F₀ k (ξ / (j : ℝ))‖) ^ 2) ≤
      (∑ j ∈ U, |(j : ℝ)|⁻¹) *
        (2 * Z *
          (C ^ 2 *
            ((L * ‖χ.toLp 1‖) * (Real.sqrt (∑ b ∈ V, ∫ x : ℝ, f b x ^ 2) * Real.sqrt J) +
              (∑ j ∈ V, ∑ _ ∈ D, ∑ _ ∈ D, ((q : ℝ) * T * E) * ∫ u : ℝ, f j u) *
                (∑ b ∈ V, ∫ x : ℝ, f b x)))) := by
  intro Q E A W J Z F₀
  let w (n : ℤ) := (scaledSchwartzCutoff χ hL.ne' n).re
  have hw (k : ℤ) (hk : k ∈ K) : 1 ≤ w k := by
    dsimp only [w]
    rw [scaledSchwartzCutoff_apply]
    exact (hK k hk).2
  have hcont (k : ℤ) (_ : k ∈ K) : Continuous (F₀ k) := by
    refine continuous_finsetSum V fun b hb ↦ continuous_finsetSum D fun d _ ↦ ?_
    have hc :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
        (Complex.ofRealLI.toContinuousLinearMap.integrable_comp (hf b hb))
    exact
      continuous_const.mul
        (continuous_const.mul
          (hc.comp
            (continuous_const.mul (continuous_const.add (continuous_id.sub continuous_const)))))
  have hshift (k : ℤ) (t : ℝ) : F₀ k ((k : ℝ) / (q : ℝ) + t) = ∑ b ∈ V, ∑ d ∈ D, A t b d k := by
    dsimp only [F₀]
    rw [add_comm ((k : ℝ) / (q : ℝ)), add_sub_cancel_right]
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hqT := mul_nonneg hq.le hT₀
  refine sum_affine_windows_le_uniform U K F₀ w hw hcont hU hq hR₀ hqT (fun t ↦ ?_)
  simp only [hshift]
  have hs :=
    slope_samples_le_smoothed_moment (q := q) V D hD χ hL hR hχ hχ₀ hχreal m t ψ f X Y hC hD₀ hf hf₀
      hf₂ hX hY hN hT₀ hψI hψ hm hB hψs hT
  refine
    (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ (hK k hk).1) (fun k _ _ ↦ ?_))
          hqT).trans
      hs
  apply mul_nonneg _ (sq_nonneg _)
  dsimp only [w]
  rw [scaledSchwartzCutoff_apply]
  exact hχ₀ _

/-- On a finite retained frequency block, the integral of the moving
window energy equals the sum of the integrals over the individual windows. -/
theorem integral_retained_window_sum (U K : Finset ℤ) (q R : ℝ) (g : ℤ → ℤ → ℝ → ℝ)
    (hg :
      ∀ j ∈ U,
        ∀ k ∈ K,
          MeasureTheory.IntegrableOn (g j k)
            {ξ : ℝ | k ∈ shiftedFrequencyBlock (q * ξ / (j : ℝ)) R}) :
    MeasureTheory.Integrable
        (fun ξ : ℝ ↦
          ∑ p ∈ (affinePoissonWindow U (q * ξ) R).filter (fun p ↦ p.2 ∈ K), g p.1 p.2 ξ) ∧
      (∫ ξ : ℝ, ∑ p ∈ (affinePoissonWindow U (q * ξ) R).filter (fun p ↦ p.2 ∈ K), g p.1 p.2 ξ) =
        ∑ j ∈ U,
          ∑ k ∈ K, ∫ ξ in {ξ : ℝ | k ∈ shiftedFrequencyBlock (q * ξ / (j : ℝ)) R}, g j k ξ := by
  classical
  let W (j k : ℤ) := {ξ : ℝ | k ∈ shiftedFrequencyBlock (q * ξ / (j : ℝ)) R}
  have hm (j : ℤ) (hj : j ∈ U) (k : ℤ) : MeasurableSet (W j k) := by
    simpa only [W, mem_affinePoissonWindow, hj, true_and] using
      measurableSet_affine_window U q R (j, k)
  have hI (j : ℤ) (hj : j ∈ U) (k : ℤ) (hk : k ∈ K) :
    MeasureTheory.Integrable ((W j k).indicator (g j k)) :=
    (MeasureTheory.integrable_indicator_iff (hm j hj k)).mpr (hg j hj k hk)
  have he (ξ : ℝ) :
    (∑ p ∈ (affinePoissonWindow U (q * ξ) R).filter (fun p ↦ p.2 ∈ K), g p.1 p.2 ξ) =
      ∑ j ∈ U, ∑ k ∈ K, (W j k).indicator (g j k) ξ := by
    rw [Finset.sum_filter, sum_affinePoissonWindow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter]
    simp only [Set.indicator_apply, W, Set.mem_ofPred_eq, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [Finset.mem_filter, and_comm]
  have hrow (j : ℤ) (hj : j ∈ U) :
    MeasureTheory.Integrable (fun ξ ↦ ∑ k ∈ K, (W j k).indicator (g j k) ξ) :=
    MeasureTheory.integrable_finsetSum K (hI j hj)
  simp only [he]
  refine ⟨MeasureTheory.integrable_finsetSum U hrow, ?_⟩
  rw [MeasureTheory.integral_finsetSum U hrow]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [MeasureTheory.integral_finsetSum K (hI j hj)]
  exact Finset.sum_congr rfl fun k _ ↦ MeasureTheory.integral_indicator (hm j hj k)

/-- Bound the scalar cutoff and gcd multiplier of a first-Poisson term,
while retaining the full squared Fourier amplitude. -/
theorem poisson_coefficient_energy_le {q : ℕ} [NeZero q] (ψ : SchwartzMap ℝ ℂ) (k : ℤ) (u s : ℝ)
    (H : ℂ) :
    ‖(((q : ℝ)⁻¹ : ℝ) • FourierTransform.fourier (ψ : ℝ → ℂ) ((k : ℝ) / q - u)) *
            gcdFourierCoefficient q k *
            ((|s|⁻¹ : ℝ) • H)‖ ^
        2 ≤
      ((q.divisors.card : ℝ) * ‖ψ.toLp 1‖) ^ 2 * (|s|⁻¹ * ‖H‖) ^ 2 := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hqi := inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) q)
  have hg := mul_le_mul_of_nonneg_left (norm_gcdFourierCoefficient_le_divisors (q := q) k) hqi
  rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul] at hg
  have hf : ‖FourierTransform.fourier (ψ : ℝ → ℂ) ((k : ℝ) / q - u)‖ ≤ ‖ψ.toLp 1‖ := by
    simpa only [SchwartzMap.fourier_coe] using
      SchwartzMap.norm_fourier_apply_le_toLp_one ψ ((k : ℝ) / q - u)
  simp only [norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hqi, abs_inv, abs_abs]
  rw [← mul_pow]
  refine
    pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (mul_nonneg hqi (norm_nonneg _)) (norm_nonneg _))
        (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (norm_nonneg _)))
      ?_ 2
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (norm_nonneg _))
  rw [mul_comm (q.divisors.card : ℝ), mul_comm ((q : ℝ)⁻¹) _, mul_assoc]
  exact mul_le_mul hf hg (mul_nonneg hqi (norm_nonneg _)) (norm_nonneg _)

/-- A continuous frequency function is integrable on each retained
dual window since the window is contained in a compact real interval. -/
theorem continuous_integrableOn_dual_window (g : ℝ → ℝ) (hg : Continuous g) {q : ℝ} (hq : 0 < q)
    {j : ℤ} (hj : j ≠ 0) (k : ℤ) (R : ℝ) :
    MeasureTheory.IntegrableOn g {ξ : ℝ | k ∈ shiftedFrequencyBlock (q * ξ / (j : ℝ)) R} := by
  let v := ((j * k : ℤ) : ℝ) / q
  let r := |(j : ℝ)| * R / q
  have hs : {ξ : ℝ | k ∈ shiftedFrequencyBlock (q * ξ / (j : ℝ)) R} ⊆ Set.Icc (v - r) (v + r) := by
    intro ξ hξ
    have hh := affine_shifted_window_le hj (le_rfl : |(j : ℝ)| ≤ |(j : ℝ)|) hξ
    have he : |v - ξ| ≤ r := by
      dsimp only [v, r]
      have heq : ((j * k : ℤ) : ℝ) / q - ξ = ((((j * k : ℤ) : ℝ) - q * ξ) / q) := by
        rw [sub_div, mul_comm q ξ, mul_div_cancel_right₀ _ hq.ne']
      rw [heq, abs_div, abs_of_pos hq, div_le_div_iff_of_pos_right hq]
      exact hh
    obtain ⟨hl, hu⟩ := abs_le.mp he
    exact ⟨by linarith only [hu], by linarith only [hl]⟩
  exact (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set hs

/-- The retained first-Poisson coefficient energy is bounded by the
individual window energies of the full amplitudes. The scalar bound
depends only on the cutoff and the number of modulus divisors. -/
theorem retained_poisson_energy_le {q : ℕ} [NeZero q] (U K : Finset ℤ) (hU : ∀ j ∈ U, j ≠ 0) (R : ℝ)
    (ψ : SchwartzMap ℝ ℂ) (H : ℤ → ℝ → ℂ) (hH : ∀ k ∈ K, Continuous (H k)) :
    let c (p : ℤ × ℤ) (ξ : ℝ) :=
      (((q : ℝ)⁻¹ : ℝ) • FourierTransform.fourier (ψ : ℝ → ℂ) ((p.2 : ℝ) / q - ξ / (p.1 : ℝ))) *
        gcdFourierCoefficient q p.2 *
        ((|(p.1 : ℝ)|⁻¹ : ℝ) • H p.2 (ξ / (p.1 : ℝ)))
    (∫ ξ : ℝ, ∑ p ∈ (affinePoissonWindow U ((q : ℝ) * ξ) R).filter (fun p ↦ p.2 ∈ K), ‖c p ξ‖ ^ 2) ≤
      ((q.divisors.card : ℝ) * ‖ψ.toLp 1‖) ^ 2 *
        ∑ j ∈ U,
          ∑ k ∈ K,
            ∫ ξ in {ξ : ℝ | k ∈ shiftedFrequencyBlock ((q : ℝ) * ξ / (j : ℝ)) R},
              (|(j : ℝ)|⁻¹ * ‖H k (ξ / (j : ℝ))‖) ^ 2 := by
  intro c
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hc (j k : ℤ) (hk : k ∈ K) : Continuous fun ξ ↦ ‖c (j, k) ξ‖ ^ 2 := by
    dsimp only [c]
    rw [← SchwartzMap.fourier_coe]
    fun_prop (disch := exact hH k hk)
  rw [(integral_retained_window_sum U K (q : ℝ) R (fun j k ξ ↦ ‖c (j, k) ξ‖ ^ 2)
        (fun j hj k hk ↦ continuous_integrableOn_dual_window _ (hc j k hk) hq (hU j hj) k R)).2]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ ?_
  rw [← MeasureTheory.integral_const_mul]
  have hA : Continuous (fun ξ : ℝ ↦ (|(j : ℝ)|⁻¹ * ‖H k (ξ / (j : ℝ))‖) ^ 2) :=
    (continuous_const.mul ((hH k hk).comp (continuous_id.div_const _)).norm).pow 2
  exact
    MeasureTheory.integral_mono (continuous_integrableOn_dual_window _ (hc j k hk) hq (hU j hj) k R)
      ((continuous_integrableOn_dual_window _ hA hq (hU j hj) k R).const_mul _)
      (fun ξ ↦ poisson_coefficient_energy_le ψ k (ξ / (j : ℝ)) (j : ℝ) (H k (ξ / (j : ℝ))))

/-- Convert the additive character of the first-Poisson coefficient to
the real Fourier phase used by the grouped sample bound. -/
theorem poisson_residue_phase_eq (q : ℕ) [NeZero q] (k c : ℤ) :
    ZMod.stdAddChar (-((k : ZMod q) * (c : ZMod q))) =
      Complex.exp ((-2 * Real.pi * ((k : ℝ) / (q : ℝ)) * (c : ℝ) : ℝ) * Complex.I) := by
  rw [← Int.cast_mul, ← Int.cast_neg, ZMod.stdAddChar_coe]
  congr 1
  simp only [Int.cast_neg, Int.cast_mul, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat, Complex.ofReal_intCast, div_eq_mul_inv, Complex.ofReal_inv,
    Complex.ofReal_natCast]
  ring

/-- Identify the first-Poisson residue–slope amplitude with the amplitude
in the dual windows. The inverse magnitude of the outer slope factors out. -/
theorem poisson_slope_amplitude_eq {q : ℕ} [NeZero q] (V D : Finset ℤ) (f : ℤ → ℝ → ℂ)
    (hD : ∀ d ∈ D, 0 ≤ d) (j k : ℤ) (ξ : ℝ) :
    (∑ b ∈ V,
        ∑ d ∈ D,
          ((|((j : ℝ) / (d : ℝ))|⁻¹ : ℝ) •
              FourierTransform.fourier (f b) (ξ / ((j : ℝ) / (d : ℝ)))) *
            ZMod.stdAddChar (-((k : ZMod q) * ((b * d : ℤ) : ZMod q)))) =
      (|(j : ℝ)|⁻¹ : ℝ) •
        (∑ b ∈ V,
          ∑ d ∈ D,
            (d : ℂ) *
              (Complex.exp
                  ((-2 * Real.pi * ((k : ℝ) / (q : ℝ)) * ((b * d : ℤ) : ℝ) : ℝ) * Complex.I) *
                FourierTransform.fourier (f b) ((d : ℝ) * (ξ / (j : ℝ))))) := by
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun d hd ↦ ?_
  have hd₀ : 0 ≤ (d : ℝ) := by exact_mod_cast hD d hd
  rw [poisson_residue_phase_eq q, abs_div, inv_div, abs_of_nonneg hd₀, div_div_eq_mul_div,
    mul_comm ξ (d : ℝ), ← mul_div_assoc]
  simp only [Complex.real_smul, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_intCast]
  ac_rfl

/-- Bound the integrated first-Poisson coefficient energy on the retained
frequencies by the common-window second-Poisson moment and its remainder. -/
theorem poisson_energy_le_smoothed_moment {q : ℕ} [NeZero q] (V D U K : Finset ℤ)
    (hU : ∀ j ∈ U, j ≠ 0) (ψ₁ : SchwartzMap ℝ ℂ) (hD : ∀ d ∈ D, d ≠ 0) (χ : SchwartzMap ℝ ℂ)
    {L R R₀ : ℝ} (hL : 0 < L) (hR : 0 < R) (hR₀ : 0 ≤ R₀) (hχ : ∀ x : ℝ, 1 < |x| → χ x = 0)
    (hχ₀ : ∀ x : ℝ, 0 ≤ (χ x).re) (hχreal : ∀ x : ℝ, ((χ x).re : ℂ) = χ x) (m : ℕ) (ψ : ℝ → ℝ)
    (f : ℤ → ℝ → ℝ) (X Y : ℤ → ℝ) {T B H M C : ℝ} (hC : 0 ≤ C)
    (hD₀ : ∀ d ∈ D, 0 ≤ (d : ℝ) ∧ (d : ℝ) ≤ C) (hf : ∀ j ∈ V, MeasureTheory.Integrable (f j))
    (hf₀ : ∀ j x, 0 ≤ f j x) (hf₂ : ∀ j ∈ V, MeasureTheory.MemLp (f j) 2 MeasureTheory.volume)
    (hX : ∀ b ∈ V, ∀ a ∈ D, ∀ x, f b x ≠ 0 → |(a : ℝ) * x| ≤ X a)
    (hY : ∀ j ∈ V, ∀ d ∈ D, ∀ x, f j x ≠ 0 → |x| ≤ Y d)
    (hN : ∀ a ∈ D, ∀ d ∈ D, X a + |(d : ℝ)| * (H + Y d) ≤ M) (hT₀ : 0 ≤ T)
    (hψI : MeasureTheory.Integrable ψ) (hψ : ∀ x, 0 ≤ ψ x) (hm : Measurable ψ) (hB : ∀ x, ψ x ≤ B)
    (hψs : ∀ x, ψ x ≠ 0 → |x| < H) (hT : ∀ d ∈ D, ∀ x, |x| < (q : ℝ) * R / |(d : ℝ)| → T ≤ ψ x)
    (hK : ∀ k ∈ K, k ∈ Finset.Icc ⌈-L⌉ ⌊L⌋ ∧ 1 ≤ (χ ((k : ℝ) / L)).re) :
    let Q := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ y : ℝ, ‖iteratedDeriv (m + 2) χ y‖
    let E :=
      L *
        (((1 + (R ^ 2)⁻¹) * (Q * (L ^ (m + 2))⁻¹) * (R ^ m)⁻¹) *
          ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹)
    let W := Finset.Icc ⌈-M⌉ ⌊M⌋
    let J :=
      affineGcdMoment q (affineSlopeBlock V D D (fun _ _ ↦ W)) (fun i ↦ i.1) (fun i ↦ i.2.1)
        (fun i ↦ i.2.2.1) (fun i ↦ i.2.2.2) (V.image Neg.neg) (fun j ↦ affineSmooth ψ (f j))
    let Z := R₀ / (q : ℝ)
    let c (p : ℤ × ℤ) (ξ : ℝ) :=
      (((q : ℝ)⁻¹ : ℝ) • FourierTransform.fourier (ψ₁ : ℝ → ℂ) ((p.2 : ℝ) / q - ξ / (p.1 : ℝ))) *
        gcdFourierCoefficient q p.2 *
        ∑ b ∈ V,
          ∑ d ∈ D,
            ((|((p.1 : ℝ) / (d : ℝ))|⁻¹ : ℝ) •
                FourierTransform.fourier (fun x ↦ (f b x : ℂ)) (ξ / ((p.1 : ℝ) / (d : ℝ)))) *
              ZMod.stdAddChar (-((p.2 : ZMod q) * ((b * d : ℤ) : ZMod q)))
    (q : ℝ) * T *
        (∫ ξ : ℝ,
          ∑ p ∈ (affinePoissonWindow U ((q : ℝ) * ξ) R₀).filter (fun p ↦ p.2 ∈ K), ‖c p ξ‖ ^ 2) ≤
      ((q.divisors.card : ℝ) * ‖ψ₁.toLp 1‖) ^ 2 *
        ((∑ j ∈ U, |(j : ℝ)|⁻¹) *
          (2 * Z *
            (C ^ 2 *
              ((L * ‖χ.toLp 1‖) * (Real.sqrt (∑ b ∈ V, ∫ x : ℝ, f b x ^ 2) * Real.sqrt J) +
                (∑ j ∈ V, ∑ _ ∈ D, ∑ _ ∈ D, ((q : ℝ) * T * E) * ∫ u : ℝ, f j u) *
                  (∑ b ∈ V, ∫ x : ℝ, f b x))))) := by
  intro Q E W J Z c
  let F₀ (k : ℤ) (u : ℝ) :=
    ∑ b ∈ V,
      ∑ d ∈ D,
        (d : ℂ) *
          (Complex.exp ((-2 * Real.pi * ((k : ℝ) / (q : ℝ)) * ((b * d : ℤ) : ℝ) : ℝ) * Complex.I) *
            FourierTransform.fourier (fun x ↦ (f b x : ℂ)) ((d : ℝ) * u))
  have hD₁ (d : ℤ) (hd : d ∈ D) : 0 ≤ d := by exact_mod_cast (hD₀ d hd).1
  have hc (p : ℤ × ℤ) (ξ : ℝ) :
    c p ξ =
      (((q : ℝ)⁻¹ : ℝ) • FourierTransform.fourier (ψ₁ : ℝ → ℂ) ((p.2 : ℝ) / q - ξ / (p.1 : ℝ))) *
        gcdFourierCoefficient q p.2 *
        ((|(p.1 : ℝ)|⁻¹ : ℝ) • F₀ p.2 (ξ / (p.1 : ℝ))) := by
    dsimp only [c]
    rw [poisson_slope_amplitude_eq V D (fun b x ↦ (f b x : ℂ)) hD₁]
  have hF₀ (k : ℤ) (_ : k ∈ K) : Continuous (F₀ k) := by
    refine continuous_finsetSum V fun b hb ↦ continuous_finsetSum D fun d _ ↦ ?_
    have ht :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
        (Complex.ofRealLI.toContinuousLinearMap.integrable_comp (hf b hb))
    exact continuous_const.mul (continuous_const.mul (ht.comp (continuous_const.mul continuous_id)))
  have h₁ := retained_poisson_energy_le (q := q) U K hU R₀ ψ₁ F₀ hF₀
  have h₂ :=
    slope_windows_le_smoothed_moment (q := q) V D U K hU hD χ hL hR hR₀ hχ hχ₀ hχreal m ψ f X Y hC
      hD₀ hf hf₀ hf₂ hX hY hN hT₀ hψI hψ hm hB hψs hT hK
  have he (u v : ℝ) : v + (u - v) = u := by abel
  dsimp only at h₂
  simp only [he] at h₂
  simp only [hc]
  have hqT := mul_nonneg (Nat.cast_nonneg q) hT₀
  refine (mul_le_mul_of_nonneg_left h₁ hqT).trans ?_
  rw [mul_left_comm ((q : ℝ) * T)]
  exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)

/-- On a bounded real frequency interval, all retained dual integers
belong to a fixed symmetric integer interval. Its radius uses the lower
bound for the slope magnitudes. -/
theorem affine_window_subset_frequency_block (U : Finset ℤ) {q X R ξ a : ℝ} (ha : 0 < a)
    (hmin : ∀ j ∈ U, a ≤ |(j : ℝ)|) (hq : 0 ≤ q) (hξ : |ξ| ≤ X) :
    ∀ p ∈ affinePoissonWindow U (q * ξ) R, p.2 ∈ Finset.Icc ⌈-(q * X / a + R)⌉ ⌊q * X / a + R⌋ := by
  intro p hp
  obtain ⟨hj, hk⟩ := mem_affinePoissonWindow.mp hp
  have hcenter : |q * ξ / (p.1 : ℝ)| ≤ q * X / a := by
    rw [abs_div, abs_mul, abs_of_nonneg hq]
    exact
      (div_le_div_of_nonneg_left (mul_nonneg hq (abs_nonneg _)) ha (hmin p.1 hj)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hξ hq) ha.le)
  have hshift := mem_shiftedFrequencyBlock.mp hk
  have habs : |(p.2 : ℝ)| ≤ q * X / a + R :=
    calc
      _ ≤ |(p.2 : ℝ) - q * ξ / (p.1 : ℝ)| + |q * ξ / (p.1 : ℝ)| := by
        simpa only [sub_add_cancel] using
          abs_add_le ((p.2 : ℝ) - q * ξ / (p.1 : ℝ)) (q * ξ / (p.1 : ℝ))
      _ ≤ _ := by
        rw [add_comm (q * X / a) R]; exact add_le_add hshift.le hcenter
  obtain ⟨hl, hu⟩ := abs_le.mp habs
  exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hl, Int.le_floor.mpr hu⟩

/-- On a bounded measurable frequency set, the selected first-Poisson
energy is dominated by the full integral over the corresponding finite
retained block. The selection can be divisibility or its complement. -/
theorem bounded_poisson_energy_le (U : Finset ℤ) (hU : ∀ j ∈ U, j ≠ 0) {q X a : ℝ} (hq : 0 < q)
    (ha : 0 < a) (hmin : ∀ j ∈ U, a ≤ |(j : ℝ)|) (R : ℝ) (A : Set ℝ) (hA : MeasurableSet A)
    (hX : ∀ ξ ∈ A, |ξ| ≤ X) (P : ℤ → Prop) [DecidablePred P] (g : ℤ → ℤ → ℝ → ℝ)
    (hc : ∀ j k, Continuous (g j k)) (hg : ∀ j k ξ, 0 ≤ g j k ξ) :
    let K := (Finset.Icc ⌈-(q * X / a + R)⌉ ⌊q * X / a + R⌋).filter P
    MeasureTheory.IntegrableOn
        (fun ξ : ℝ ↦ ∑ p ∈ (affinePoissonWindow U (q * ξ) R).filter (fun p ↦ P p.2), g p.1 p.2 ξ)
        A ∧
      (∫ ξ in A, ∑ p ∈ (affinePoissonWindow U (q * ξ) R).filter (fun p ↦ P p.2), g p.1 p.2 ξ) ≤
        ∫ ξ : ℝ, ∑ p ∈ (affinePoissonWindow U (q * ξ) R).filter (fun p ↦ p.2 ∈ K), g p.1 p.2 ξ := by
  intro K
  have he (ξ : ℝ) (hξ : ξ ∈ A) :
    (affinePoissonWindow U (q * ξ) R).filter (fun p ↦ P p.2) =
      (affinePoissonWindow U (q * ξ) R).filter (fun p ↦ p.2 ∈ K) := by
    ext p
    simp only [Finset.mem_filter, K]
    exact
      ⟨fun h ↦ ⟨h.1, affine_window_subset_frequency_block U ha hmin hq.le (hX ξ hξ) p h.1, h.2⟩,
        fun h ↦ ⟨h.1, h.2.2⟩⟩
  have hi :=
    (integral_retained_window_sum U K q R g
        (fun j hj k _ ↦ continuous_integrableOn_dual_window _ (hc j k) hq (hU j hj) k R)).1
  refine ⟨hi.integrableOn.congr_fun (fun ξ hξ ↦ ?_) hA, ?_⟩
  · dsimp only
    rw [he ξ hξ]
  have hEq :=
    MeasureTheory.setIntegral_congr_fun (μ := MeasureTheory.volume) (f := fun ξ ↦
      ∑ p ∈ (affinePoissonWindow U (q * ξ) R).filter (fun p ↦ P p.2), g p.1 p.2 ξ) (g := fun ξ ↦
      ∑ p ∈ (affinePoissonWindow U (q * ξ) R).filter (fun p ↦ p.2 ∈ K), g p.1 p.2 ξ) hA
      (fun ξ hξ ↦ by
        dsimp only
        rw [he ξ hξ])
  exact
    hEq.le.trans
      (MeasureTheory.setIntegral_le_integral hi
        (Filter.Eventually.of_forall fun ξ ↦ Finset.sum_nonneg fun p _ ↦ hg p.1 p.2 ξ))

/-- Split a Poisson approximation into a block whose phases are one and
the complementary character sum. Keep the energy of the phase-one sum
intact so it can be estimated on its actual frequency support. -/
theorem poisson_square_split {q : ℕ} [NeZero q] (A : Finset (ZMod q)) (W : Finset (ℤ × ℤ))
    (P : ℤ × ℤ → Prop) [DecidablePred P] (c : ℤ × ℤ → ℂ) (G : ZMod q → ℂ)
    (hc : ∀ p ∈ W, P p → ((p.1 * p.2 : ℤ) : ZMod q) = 0) (E : ℝ)
    (h : ∀ a ∈ A, ‖G a - ∑ p ∈ W, c p * ZMod.stdAddChar (a * (-((p.1 * p.2 : ℤ) : ZMod q)))‖ ≤ E) :
    let g := ∑ p ∈ W.filter P, c p
    let S (a : ZMod q) :=
      ∑ p ∈ W.filter (fun p ↦ ¬P p), c p * ZMod.stdAddChar (a * (-((p.1 * p.2 : ℤ) : ZMod q)))
    (∑ a ∈ A, ‖G a‖ ^ 2) ≤ 3 * ((A.card : ℝ) * (‖g‖ ^ 2 + E ^ 2) + ∑ a ∈ A, ‖S a‖ ^ 2) := by
  intro g S
  have he (a : ZMod q) :
    (∑ p ∈ W, c p * ZMod.stdAddChar (a * (-((p.1 * p.2 : ℤ) : ZMod q)))) = g + S a := by
    rw [← Finset.sum_filter_add_sum_filter_not (p := P)]
    refine congrArg (· + S a) (Finset.sum_congr rfl fun p hp ↦ ?_)
    obtain ⟨hpW, hpP⟩ := Finset.mem_filter.mp hp
    simp only [hc p hpW hpP, neg_zero, mul_zero, AddChar.map_zero_eq_one, mul_one]
  have hp (a : ZMod q) (ha : a ∈ A) : ‖G a‖ ^ 2 ≤ 3 * ((‖g‖ ^ 2 + E ^ 2) + ‖S a‖ ^ 2) := by
    have hh := h a ha
    rw [he a] at hh
    have ht := (norm_add_le (G a - (g + S a)) (g + S a)).trans (add_le_add hh (norm_add_le g (S a)))
    rw [sub_add_cancel] at ht
    exact
      (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
        (by nlinarith only [sq_nonneg (E - ‖g‖), sq_nonneg (E - ‖S a‖), sq_nonneg (‖g‖ - ‖S a‖)])
  calc
    _ ≤ ∑ a ∈ A, 3 * ((‖g‖ ^ 2 + E ^ 2) + ‖S a‖ ^ 2) := Finset.sum_le_sum hp
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

/-- Bound all nonzero dual integers by the product multiplicity, including
nonzero multiples of q. Only the actual zero dual integer is kept separate. -/
theorem affine_poisson_square_nonzero {q T : ℕ} [NeZero q] (A : Finset (ZMod q)) (U : Finset ℤ)
    (c : ℤ × ℤ → ℂ) (G : ZMod q → ℂ) {ξ R M E : ℝ} (hR : 0 ≤ R) (hM₀ : 0 ≤ M)
    (hM : ∀ j ∈ U, |(j : ℝ)| ≤ M) (hU : ∀ j ∈ U, j ≠ 0)
    (hτ :
      ∀ p ∈ affinePoissonWindow U ((q : ℝ) * ξ) R, p.2 ≠ 0 → (p.1 * p.2).natAbs.divisors.card ≤ T) :
    let W := affinePoissonWindow U ((q : ℝ) * ξ) R
    (∀ a ∈ A, ‖G a - ∑ p ∈ W, c p * ZMod.stdAddChar (a * (-((p.1 * p.2 : ℤ) : ZMod q)))‖ ≤ E) →
      (∑ a ∈ A, ‖G a‖ ^ 2) ≤
        3 *
          ((A.card : ℝ) * (‖∑ p ∈ W with p.2 = 0, c p‖ ^ 2 + E ^ 2) +
            (q : ℝ) * (⌊2 * ((M * R) / (q : ℝ)) + 1⌋₊ * (2 * T) : ℕ) *
              ∑ p ∈ W with p.2 ≠ 0, ‖c p‖ ^ 2) := by
  intro W h
  let N := W.filter (fun p ↦ p.2 ≠ 0)
  have hzero (p : ℤ × ℤ) (_ : p ∈ W) (hp : p.2 = 0) : ((p.1 * p.2 : ℤ) : ZMod q) = 0 := by
    rw [hp, mul_zero, Int.cast_zero]
  have hmain := poisson_square_split A W (fun p ↦ p.2 = 0) c G hzero E h
  have hN :=
    product_window_residue_square_wide A N c (v := (q : ℝ) * ξ) (mul_nonneg hM₀ hR)
      (fun p hp ↦ by
        obtain ⟨hj, hk⟩ := mem_affinePoissonWindow.mp (Finset.mem_filter.mp hp).1
        exact affine_shifted_window_le (hU p.1 hj) (hM p.1 hj) hk)
      (fun p hp ↦ by
        obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hp
        exact mul_ne_zero (hU p.1 (mem_affinePoissonWindow.mp hm).1) hn)
      (fun p hp ↦ hτ p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
  exact hmain.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hN) (Nat.cast_nonneg (α := ℝ) 3))

/-- The zero dual frequency can only be retained in a bounded neighborhood
of the origin whose radius is the first-Poisson width times the slope bound. -/
theorem affine_zero_frequency_support {q : ℕ} [NeZero q] (U : Finset ℤ) {ξ R M : ℝ}
    (hM : ∀ j ∈ U, |(j : ℝ)| ≤ M) (hU : ∀ j ∈ U, j ≠ 0) {p : ℤ × ℤ}
    (hp : p ∈ affinePoissonWindow U ((q : ℝ) * ξ) R) (h₀ : p.2 = 0) : |ξ| ≤ M * R / (q : ℝ) := by
  obtain ⟨hj, hk⟩ := mem_affinePoissonWindow.mp hp
  have h := affine_shifted_window_le (hU p.1 hj) (hM p.1 hj) hk
  rw [h₀, mul_zero, Int.cast_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg q),
    mul_comm (q : ℝ)] at h
  exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))).mpr h

/-- Use the same affine Poisson approximation to separate only the zero
dual integer, while treating every nonzero integer by product multiplicity. -/
theorem weighted_affine_fourier_nonzero {ι : Type*} {q T : ℕ} [NeZero q] (U S : Finset ℤ)
    (V : Finset ι) (A : Finset (ZMod q)) (d ℓ : ι → ℤ) (F : ι → SchwartzMap ℝ ℂ)
    (ψ : SchwartzMap ℝ ℂ) (f : ℤ → SchwartzMap ℝ ℂ) (ξ : ℝ) (m : ℕ) {R M : ℝ} (hR : 0 < R)
    (hM₀ : 0 ≤ M) (hM : ∀ j ∈ U, |(j : ℝ)| ≤ M) (hU : ∀ j ∈ U, j ≠ 0) (hℓ : ∀ b ∈ V, ℓ b ≠ 0)
    (hs : ∀ n : ℤ, n ∉ S → ψ n = 0)
    (hmod :
      ∀ j ∈ U,
        ∀ x : ℝ, f j x = Complex.exp ((2 * Real.pi * x * (ξ / (j : ℝ)) : ℝ) * Complex.I) * ψ x)
    (hτ :
      ∀ p ∈ affinePoissonWindow U ((q : ℝ) * ξ) R, p.2 ≠ 0 → (p.1 * p.2).natAbs.divisors.card ≤ T) :
    let G (a : ZMod q) (x : ℝ) :=
      ∑ j ∈ U,
        ∑ b ∈ V,
          ∑ n ∈ S,
            ((Int.gcd (q : ℤ) (n + ((a.val : ℤ) * j + d b)) : ℂ) * ψ n) *
              F b (((j : ℝ) * x + (n : ℝ)) / (ℓ b : ℝ))
    let w (j : ℤ) (b : ι) :=
      (|((j : ℝ) / (ℓ b : ℝ))|⁻¹ : ℝ) •
        (FourierTransform.fourier (F b) : ℝ → ℂ) (ξ / ((j : ℝ) / (ℓ b : ℝ)))
    let C (p : ℤ × ℤ) :=
      ((((q : ℝ)⁻¹ : ℝ) • (FourierTransform.fourier (ψ : ℝ → ℂ) ((p.2 : ℝ) / q - ξ / (p.1 : ℝ)))) *
          gcdFourierCoefficient q p.2) *
        ∑ b ∈ V, w p.1 b * ZMod.stdAddChar (-((p.2 : ZMod q) * (d b : ZMod q)))
    let D := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) ψ x‖
    let E :=
      poissonFirstRadiusFactor R * ((q.divisors.card : ℝ) * D * (((q : ℝ)⁻¹) ^ (m + 2))⁻¹) *
        (R ^ m)⁻¹ *
        ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹
    let e := ∑ j ∈ U, ∑ b ∈ V, ‖w j b‖ * E
    let P := affinePoissonWindow U ((q : ℝ) * ξ) R
    let N₀ := (⌊2 * ((M * R) / (q : ℝ)) + 1⌋₊ * (2 * T) : ℕ)
    (∑ a ∈ A, ‖FourierTransform.fourier (G a) ξ‖ ^ 2) ≤
      3 *
        ((A.card : ℝ) * (‖∑ p ∈ P with p.2 = 0, C p‖ ^ 2 + e ^ 2) +
          (q : ℝ) * (N₀ : ℝ) * ∑ p ∈ P with p.2 ≠ 0, ‖C p‖ ^ 2) := by
  intro G w C D E e P N₀
  refine
    affine_poisson_square_nonzero A U C (fun a ↦ FourierTransform.fourier (G a) ξ) hR.le hM₀ hM hU
      hτ ?_
  intro a ha
  rw [sum_affinePoissonWindow]
  exact weighted_affine_fourier_approx U S V A d ℓ F ψ f ξ m hR hU hℓ hs hmod a ha

/-- The zero dual integer contributes over a bounded real frequency
interval. There is at most one such term per slope, so the bound contains
no factor for the width of the dual integer window. -/
theorem affine_zero_energy_le {q : ℕ} [NeZero q] (U : Finset ℤ) {R M : ℝ} (hR : 0 ≤ R) (hM₀ : 0 ≤ M)
    (hM : ∀ j ∈ U, |(j : ℝ)| ≤ M) (hU : ∀ j ∈ U, j ≠ 0) (c : ℝ → ℤ × ℤ → ℂ) (B : ℤ → ℝ)
    (hB₀ : ∀ j, 0 ≤ B j) (hc : ∀ p, Measurable (fun ξ ↦ c ξ p))
    (hB : ∀ j ∈ U, ∀ ξ, ‖c ξ (j, 0)‖ ≤ B j) :
    let G (ξ : ℝ) := ∑ p ∈ affinePoissonWindow U ((q : ℝ) * ξ) R with p.2 = 0, c ξ p
    MeasureTheory.Integrable (fun ξ ↦ ‖G ξ‖ ^ 2) ∧
      (∫ ξ : ℝ, ‖G ξ‖ ^ 2) ≤ 2 * (M * R / (q : ℝ)) * (∑ j ∈ U, B j) ^ 2 := by
  intro G
  let X := M * R / (q : ℝ)
  let I := Set.Icc (-X) X
  let K := ∑ j ∈ U, B j
  have hX : 0 ≤ X := div_nonneg (mul_nonneg hM₀ hR) (Nat.cast_nonneg _)
  have hK (ξ : ℝ) : ‖G ξ‖ ≤ K := by
    let S := (affinePoissonWindow U ((q : ℝ) * ξ) R).filter (fun p ↦ p.2 = 0)
    have hinj : Set.InjOn Prod.fst (S : Set (ℤ × ℤ)) := by
      intro p hp z hz he
      exact Prod.ext he ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hz).2.symm)
    have hsub : S.image Prod.fst ⊆ U := by
      intro j hj
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
      exact (mem_affinePoissonWindow.mp (Finset.mem_filter.mp hp).1).1
    calc
      ‖G ξ‖ ≤ ∑ p ∈ S, ‖c ξ p‖ := norm_sum_le S (c ξ)
      _ ≤ ∑ p ∈ S, B p.1 := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        obtain ⟨hp, hz⟩ := Finset.mem_filter.mp hp
        have he : p = (p.1, 0) := Prod.ext rfl hz
        have hh := hB p.1 (mem_affinePoissonWindow.mp hp).1 ξ
        rw [← he] at hh
        exact hh
      _ ≤ K := by
        rw [← Finset.sum_image hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hB₀ j
  have hI : MeasureTheory.IntegrableOn (fun ξ ↦ ‖G ξ‖ ^ 2) I := by
    have hfin : MeasureTheory.volume I ≠ ⊤ := by
      dsimp only [I]
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    have hm := affine_window_measurable_on U (q : ℝ) R X (fun p ↦ p.2 = 0) c hc
    refine (MeasureTheory.integrableOn_const (C := K ^ 2) hfin).mono' (hm.norm.pow 2) ?_
    exact
      Filter.Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hK ξ) 2
  have he : I.indicator (fun ξ ↦ ‖G ξ‖ ^ 2) = fun ξ ↦ ‖G ξ‖ ^ 2 := by
    funext ξ
    by_cases hξ : ξ ∈ I
    · exact Set.indicator_of_mem hξ _
    · have hz : G ξ = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        obtain ⟨hp, hz⟩ := Finset.mem_filter.mp hp
        exact False.elim (hξ (abs_le.mp (affine_zero_frequency_support U hM hU hp hz)))
      rw [Set.indicator_of_notMem hξ, hz, norm_zero, zero_pow two_ne_zero]
  have hmeas : MeasurableSet I := measurableSet_Icc
  have hglobal : MeasureTheory.Integrable (fun ξ ↦ ‖G ξ‖ ^ 2) := by
    rw [← he]
    exact (MeasureTheory.integrable_indicator_iff hmeas).mpr hI
  refine ⟨hglobal, ?_⟩
  have hi :=
    MeasureTheory.integral_indicator (μ := MeasureTheory.volume) (f := fun ξ ↦ ‖G ξ‖ ^ 2) hmeas
  rw [he] at hi
  rw [hi]
  have hh :=
    affine_low_frequency_moment_le ({()} : Finset Unit) (fun _ ↦ G) hX
      (by simpa only [Finset.sum_singleton] using hI) (fun _ _ ξ _ ↦ hK ξ)
  simpa only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] using hh

/-- Integrate the first-Poisson square estimate on a bounded frequency
interval. The zero term uses its low-frequency support, the nonzero terms
use a fixed finite dual block, and the remainder uses the global input energy. -/
theorem bounded_affine_fourier_energy_le {ι : Type*} {q T : ℕ} [NeZero q] (U S : Finset ℤ)
    (V : Finset ι) (A : Finset (ZMod q)) (d ℓ : ι → ℤ) (F : ι → SchwartzMap ℝ ℂ)
    (ψ : SchwartzMap ℝ ℂ) (m : ℕ) {R M X a : ℝ} (ha : 0 < a) (hmin : ∀ j ∈ U, a ≤ |(j : ℝ)|)
    (hR : 0 < R) (hM₀ : 0 ≤ M) (hM : ∀ j ∈ U, |(j : ℝ)| ≤ M) (hU : ∀ j ∈ U, j ≠ 0)
    (hℓ : ∀ b ∈ V, ℓ b ≠ 0) (hs : ∀ n : ℤ, n ∉ S → ψ n = 0)
    (hτ :
      ∀ ξ ∈ Set.Icc (-X) X,
        ∀ p ∈ affinePoissonWindow U ((q : ℝ) * ξ) R,
          p.2 ≠ 0 → (p.1 * p.2).natAbs.divisors.card ≤ T) :
    let G (a : ZMod q) (x : ℝ) :=
      ∑ j ∈ U,
        ∑ b ∈ V,
          ∑ n ∈ S,
            ((Int.gcd (q : ℤ) (n + ((a.val : ℤ) * j + d b)) : ℂ) * ψ n) *
              F b (((j : ℝ) * x + (n : ℝ)) / (ℓ b : ℝ))
    let w (j : ℤ) (b : ι) (ξ : ℝ) :=
      (|((j : ℝ) / (ℓ b : ℝ))|⁻¹ : ℝ) •
        (FourierTransform.fourier (F b) : ℝ → ℂ) (ξ / ((j : ℝ) / (ℓ b : ℝ)))
    let C (p : ℤ × ℤ) (ξ : ℝ) :=
      ((((q : ℝ)⁻¹ : ℝ) • (FourierTransform.fourier (ψ : ℝ → ℂ) ((p.2 : ℝ) / q - ξ / (p.1 : ℝ)))) *
          gcdFourierCoefficient q p.2) *
        ∑ b ∈ V, w p.1 b ξ * ZMod.stdAddChar (-((p.2 : ZMod q) * (d b : ZMod q)))
    let D := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) ψ x‖
    let E :=
      poissonFirstRadiusFactor R * ((q.divisors.card : ℝ) * D * (((q : ℝ)⁻¹) ^ (m + 2))⁻¹) *
        (R ^ m)⁻¹ *
        ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹
    let K := Finset.Icc ⌈-((q : ℝ) * X / a + R)⌉ ⌊(q : ℝ) * X / a + R⌋
    let J :=
      ∫ ξ : ℝ,
        ∑
          p ∈
            (affinePoissonWindow U ((q : ℝ) * ξ) R).filter (fun p ↦ p.2 ∈ K.filter (fun k ↦ k ≠ 0)),
          ‖C p ξ‖ ^ 2
    let B :=
      E ^ 2 * ((U.card : ℝ) * (V.card : ℝ)) *
        ∑ j ∈ U, ∑ b ∈ V, |((j : ℝ) / (ℓ b : ℝ))|⁻¹ * ∫ x : ℝ, ‖F b x‖ ^ 2
    let Bz (j : ℤ) :=
      ((q.divisors.card : ℝ) * ‖ψ.toLp 1‖) * ∑ b ∈ V, |((j : ℝ) / (ℓ b : ℝ))|⁻¹ * ‖(F b).toLp 1‖
    let B₀ := 2 * (M * R / (q : ℝ)) * (∑ j ∈ U, Bz j) ^ 2
    let N₀ := (⌊2 * ((M * R) / (q : ℝ)) + 1⌋₊ * (2 * T) : ℕ)
    (∫ ξ in Set.Icc (-X) X, ∑ a ∈ A, ‖FourierTransform.fourier (G a) ξ‖ ^ 2) ≤
      3 * ((A.card : ℝ) * (B₀ + B) + ((q : ℝ) * (N₀ : ℝ)) * J) := by
  intro G w C D E K J B Bz B₀ N₀
  let I := Set.Icc (-X) X
  let p₀ (ξ : ℝ) := ‖∑ p ∈ affinePoissonWindow U ((q : ℝ) * ξ) R with p.2 = 0, C p ξ‖ ^ 2
  let p₁ (ξ : ℝ) := ∑ p ∈ affinePoissonWindow U ((q : ℝ) * ξ) R with p.2 ≠ 0, ‖C p ξ‖ ^ 2
  let e (ξ : ℝ) := (∑ j ∈ U, ∑ b ∈ V, ‖w j b ξ‖ * E) ^ 2
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hC (p : ℤ × ℤ) : Continuous (C p) := by
    simp only [C, w, ← SchwartzMap.fourier_coe]
    fun_prop
  have h₁ : MeasureTheory.IntegrableOn p₁ I ∧ (∫ ξ in I, p₁ ξ) ≤ J :=
    bounded_poisson_energy_le U hU hq ha hmin R I measurableSet_Icc (fun _ h ↦ abs_le.mpr h)
      (fun k ↦ k ≠ 0) (fun j k ξ ↦ ‖C (j, k) ξ‖ ^ 2) (fun j k ↦ (hC (j, k)).norm.pow 2)
      (fun _ _ _ ↦ sq_nonneg _)
  have hzero : MeasureTheory.Integrable p₀ ∧ (∫ ξ : ℝ, p₀ ξ) ≤ B₀ := by
    refine
      affine_zero_energy_le U hR.le hM₀ hM hU (fun ξ p ↦ C p ξ) Bz
        (fun j ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
            (Finset.sum_nonneg fun b _ ↦
              mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (norm_nonneg _)))
        (fun p ↦ (hC p).measurable) (fun j _ ξ ↦ ?_)
    have hqi := inv_nonneg.mpr hq.le
    have hg := mul_le_mul_of_nonneg_left (norm_gcdFourierCoefficient_le_divisors (q := q) 0) hqi
    rw [← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul] at hg
    have hs (b : ι) :
      ‖w j b ξ * ZMod.stdAddChar (-((0 : ZMod q) * (d b : ZMod q)))‖ ≤
        |((j : ℝ) / (ℓ b : ℝ))|⁻¹ * ‖(F b).toLp 1‖ := by
      simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one, w, norm_smul,
        Real.norm_eq_abs, abs_inv, abs_abs]
      exact
        mul_le_mul_of_nonneg_left (SchwartzMap.norm_fourier_apply_le_toLp_one _ _)
          (inv_nonneg.mpr (abs_nonneg _))
    have hsum := (norm_sum_le V _).trans (Finset.sum_le_sum fun b _ ↦ hs b)
    dsimp only [C, Bz]
    simp only [Int.cast_zero, norm_mul, norm_smul, Real.norm_of_nonneg hqi]
    rw [mul_right_comm ((q : ℝ)⁻¹), ← SchwartzMap.fourier_coe]
    exact
      mul_le_mul
        (mul_le_mul hg (SchwartzMap.norm_fourier_apply_le_toLp_one _ _) (norm_nonneg _)
          (Nat.cast_nonneg _))
        hsum (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
  have hz : (∫ ξ in I, p₀ ξ) ≤ B₀ :=
    (MeasureTheory.setIntegral_le_integral hzero.1
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).trans
      hzero.2
  obtain ⟨he, heB⟩ := affine_poisson_tail_integral U V ℓ F E hU hℓ
  have heI : MeasureTheory.Integrable e := he
  have he₀ : 0 ≤ᵐ[MeasureTheory.volume] e := Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
  have hB : (∫ ξ in I, e ξ) ≤ B := (MeasureTheory.setIntegral_le_integral heI he₀).trans heB
  let Q (ξ : ℝ) := 3 * ((A.card : ℝ) * (p₀ ξ + e ξ) + ((q : ℝ) * (N₀ : ℝ)) * p₁ ξ)
  have hQ : MeasureTheory.IntegrableOn Q I :=
    (((hzero.1.integrableOn.add heI.integrableOn).const_mul (A.card : ℝ)).add
          (h₁.1.const_mul ((q : ℝ) * (N₀ : ℝ)))).const_mul
      3
  have hFourier :
    MeasureTheory.IntegrableOn (fun ξ ↦ ∑ a ∈ A, ‖FourierTransform.fourier (G a) ξ‖ ^ 2) I := by
    choose F₀ hF₀ using fun a : ZMod q ↦
      weighted_affine_sum_is_schwartz q U S V d ℓ F (fun n ↦ ψ n) (a.val : ℤ) hU hℓ
    have hEq (a : ZMod q) : G a = (F₀ a : ℝ → ℂ) := (funext (hF₀ a)).symm
    simp only [hEq]
    refine (MeasureTheory.integrable_finsetSum A fun a _ ↦ ?_).integrableOn
    rw [← SchwartzMap.fourier_coe]
    exact
      ((FourierTransform.fourier (F₀ a)).memLp 2 two_ne_zero).integrable_norm_pow
        (Nat.succ_ne_zero 1)
  refine (MeasureTheory.setIntegral_mono_on hFourier hQ measurableSet_Icc (fun ξ hξ ↦ ?_)).trans ?_
  · let phase (j : ℤ) (x : ℝ) := Complex.exp ((2 * Real.pi * x * (ξ / (j : ℝ)) : ℝ) * Complex.I)
    have hp (j : ℤ) : (phase j).HasTemperateGrowth :=
      Complex.hasTemperateGrowth_exp_mul_I.comp
        (show (fun x : ℝ ↦ 2 * Real.pi * x * (ξ / (j : ℝ))).HasTemperateGrowth by fun_prop)
    let f (j : ℤ) := SchwartzMap.smulLeftCLM ℂ (phase j) ψ
    exact
      weighted_affine_fourier_nonzero U S V A d ℓ F ψ f ξ m hR hM₀ hM hU hℓ hs
        (fun j _ x ↦ SchwartzMap.smulLeftCLM_apply_apply (hp j) ψ x) (hτ ξ hξ)
  dsimp only [Q]
  have ht : MeasureTheory.IntegrableOn (fun ξ ↦ p₀ ξ + e ξ) I :=
    hzero.1.integrableOn.add heI.integrableOn
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add (ht.const_mul (A.card : ℝ)) (h₁.1.const_mul ((q : ℝ) * (N₀ : ℝ))),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add hzero.1.integrableOn heI.integrableOn]
  exact
    mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hz hB) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left h₁.2 (mul_nonneg hq.le (Nat.cast_nonneg _))))
      (Nat.cast_nonneg (α := ℝ) 3)

/-- Plancherel splits the spatial energy of a finite Schwartz family into
the energy on a bounded frequency interval and the energy on its complement. -/
theorem schwartz_moment_eq_frequency_parts {ι : Type*} (A : Finset ι) (G : ι → SchwartzMap ℝ ℂ)
    (X : ℝ) :
    let F (ξ : ℝ) := ∑ a ∈ A, ‖FourierTransform.fourier (G a : ℝ → ℂ) ξ‖ ^ 2
    let I := Set.Icc (-X) X
    (∑ a ∈ A, ∫ x : ℝ, ‖G a x‖ ^ 2) = (∫ ξ in I, F ξ) + ∫ ξ in Iᶜ, F ξ := by
  intro F I
  have hF (a : ι) (_ : a ∈ A) :
    MeasureTheory.Integrable (fun ξ : ℝ ↦ ‖FourierTransform.fourier (G a : ℝ → ℂ) ξ‖ ^ 2) := by
    rw [← SchwartzMap.fourier_coe]
    exact
      ((FourierTransform.fourier (G a)).memLp 2 two_ne_zero).integrable_norm_pow
        (Nat.succ_ne_zero 1)
  have hI : MeasurableSet I := measurableSet_Icc
  rw [MeasureTheory.integral_add_compl hI (MeasureTheory.integrable_finsetSum A hF)]
  rw [MeasureTheory.integral_finsetSum A hF]
  exact
    Finset.sum_congr rfl fun a _ ↦ by
      rw [← SchwartzMap.fourier_coe, SchwartzMap.integral_norm_sq_fourier]

/-- Each ordinary iterated derivative of a Schwartz function has a
Schwartz representative, obtained by iterating the derivative operator. -/
theorem schwartz_iterated_deriv_exists (f : SchwartzMap ℝ ℂ) (m : ℕ) :
    ∃ g : SchwartzMap ℝ ℂ, (g : ℝ → ℂ) = iteratedDeriv m f := by
  induction m with
  | zero => exact ⟨f, iteratedDeriv_zero.symm⟩
  | succ m ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨SchwartzMap.derivCLM ℂ ℂ g, ?_⟩
    funext x
    rw [SchwartzMap.derivCLM_apply, iteratedDeriv_succ, hg]

/-- The Fourier transform of a Schwartz derivative has modulus equal to the input
Fourier modulus times the corresponding power of the angular frequency. -/
theorem norm_fourier_schwartz_deriv (f g : SchwartzMap ℝ ℂ) (m : ℕ)
    (hg : (g : ℝ → ℂ) = iteratedDeriv m f) (ξ : ℝ) :
    ‖FourierTransform.fourier (g : ℝ → ℂ) ξ‖ =
      (2 * Real.pi * |ξ|) ^ m * ‖FourierTransform.fourier (f : ℝ → ℂ) ξ‖ := by
  have hI' (k : ℕ) (_ : k ≤ (m : ℕ∞)) : MeasureTheory.Integrable (iteratedDeriv k f) := by
    obtain ⟨h, hh⟩ := schwartz_iterated_deriv_exists f k
    rw [← hh]
    exact h.integrable
  have he :=
    congrFun (Real.fourier_iteratedDeriv (f.smooth m) hI' (show (m : ℕ∞) ≤ m from le_rfl)) ξ
  rw [hg, he, norm_smul, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]

/-- An integrable pointwise majorant for weighted Fourier energy also bounds
the corresponding derivative energy, by Plancherel. -/
theorem schwartz_deriv_energy_le (f : SchwartzMap ℝ ℂ) (m : ℕ) {H : ℝ → ℝ}
    (hH : MeasureTheory.Integrable H)
    (h : ∀ ξ, ((2 * Real.pi * |ξ|) ^ m * ‖FourierTransform.fourier (f : ℝ → ℂ) ξ‖) ^ 2 ≤ H ξ) :
    (∫ x : ℝ, ‖iteratedDeriv m f x‖ ^ 2) ≤ ∫ ξ : ℝ, H ξ := by
  obtain ⟨g, hg⟩ := schwartz_iterated_deriv_exists f m
  rw [← hg, ← SchwartzMap.integral_norm_sq_fourier g, SchwartzMap.fourier_coe]
  have hI :=
    ((FourierTransform.fourier g).memLp 2 two_ne_zero).integrable_norm_pow (Nat.succ_ne_zero 1)
  exact MeasureTheory.integral_mono hI hH fun ξ ↦ norm_fourier_schwartz_deriv f g m hg ξ ▸ h ξ

/-- Fourier inversion bounds a Schwartz function by its input mass and
quadratic Fourier decay. The frequency scale is free and can be chosen to
absorb the decay term when its constant contains a supremum of the input. -/
theorem schwartz_norm_le_mass_decay (f : SchwartzMap ℝ ℂ) {D H : ℝ} (hH : 0 < H)
    (hDecay : ∀ ξ : ℝ, ξ ^ 2 * ‖FourierTransform.fourier (f : ℝ → ℂ) ξ‖ ≤ D) (x : ℝ) :
    ‖f x‖ ≤ (‖f.toLp 1‖ + D / H ^ 2) * (Real.pi * H) := by
  let F := FourierTransform.fourier f
  let M := ‖f.toLp 1‖
  have hFourier (ξ : ℝ) : ‖F ξ‖ ≤ M := by
    dsimp only [M, F]
    rw [SchwartzMap.norm_toLp_one, SchwartzMap.fourier_coe]
    exact Real.norm_fourier_le_integral_norm (f : ℝ → ℂ) ξ
  have hC (ξ : ℝ) : ‖F ξ‖ ≤ (M + D / H ^ 2) * (1 + (H⁻¹ * ξ) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)), mul_add,
      mul_one, mul_pow]
    refine add_le_add (hFourier ξ) ?_
    have h := mul_le_mul_of_nonneg_left (hDecay ξ) (sq_nonneg H⁻¹)
    simpa only [inv_pow, div_eq_inv_mul, mul_left_comm, mul_comm, mul_assoc, F,
      SchwartzMap.fourier_coe] using h
  have hI := (integrable_inv_one_add_mul_sq (inv_ne_zero hH.ne')).const_mul (M + D / H ^ 2)
  have hbound := MeasureTheory.integral_mono F.integrable.norm hI hC
  rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_mul_sq,
    abs_of_pos (inv_pos.mpr hH), div_inv_eq_mul] at hbound
  have hFi : MeasureTheory.Integrable (FourierTransform.fourier (f : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact F.integrable
  have hInv := congrFun (f.continuous.fourierInv_fourier_eq f.integrable hFi) x
  rw [Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourier_coe] at hInv
  exact (hInv ▸ Real.norm_fourier_le_integral_norm (F : ℝ → ℂ) (-x)).trans hbound

/-- Recover a bound for the supremum of the input family in terms of its
total mass when the aggregate quadratic decay constant is proportional
to that supremum. The chosen frequency scale absorbs half the supremum. -/
theorem schwartz_family_sup_le_mass (V : Finset ℤ) (F : ℤ → SchwartzMap ℝ ℂ) {S D : ℝ} (hS : 0 ≤ S)
    (hD : 0 ≤ D) (hSup : ∀ B : ℝ, (∀ b ∈ V, ∀ x, ‖F b x‖ ≤ B) → S ≤ B)
    (hDecay : ∀ ξ : ℝ, ξ ^ 2 * (∑ b ∈ V, ‖FourierTransform.fourier (F b : ℝ → ℂ) ξ‖) ≤ D * S) :
    S ≤ 2 * (Real.pi * (1 + 2 * Real.pi * D)) * ∑ b ∈ V, ‖(F b).toLp 1‖ := by
  let H := 1 + 2 * Real.pi * D
  let M := ∑ b ∈ V, ‖(F b).toLp 1 MeasureTheory.volume‖
  have hH : 0 < H := by
    exact
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hD)
  have hpart (b : ℤ) (hb : b ∈ V) (x : ℝ) : ‖F b x‖ ≤ (M + D * S / H ^ 2) * (Real.pi * H) := by
    refine (schwartz_norm_le_mass_decay (F b) (D := D * S) hH ?_ x).trans ?_
    · intro ξ
      exact
        (mul_le_mul_of_nonneg_left
              (Finset.single_le_sum
                (fun j _ ↦ norm_nonneg (FourierTransform.fourier (F j : ℝ → ℂ) ξ)) hb)
              (sq_nonneg ξ)).trans
          (hDecay ξ)
    · exact
        mul_le_mul_of_nonneg_right
          (add_le_add_left
            (Finset.single_le_sum (fun j _ ↦ norm_nonneg ((F j).toLp 1 MeasureTheory.volume)) hb) _)
          (mul_nonneg Real.pi_pos.le hH.le)
  have hsmall : D * S / H ^ 2 * (Real.pi * H) ≤ S / 2 := by
    have he : D * S / H ^ 2 * (Real.pi * H) = (Real.pi * D * S) / H := by
      rw [sq, ← div_div, mul_left_comm, div_mul_cancel₀ _ hH.ne']
      ring
    rw [he, div_le_div_iff₀ hH zero_lt_two]
    have hh : 2 * Real.pi * D ≤ H := le_add_of_nonneg_left zero_le_one
    nlinarith only [mul_le_mul_of_nonneg_right hh hS]
  have hh := hSup _ hpart
  change S ≤ 2 * (Real.pi * H) * M
  nlinarith only [hh, hsmall]

/-- Combine two adjacent Fourier power bounds into a bound uniform at zero
and decaying at infinity. The constants for the two powers may differ. -/
theorem fourier_adjacent_powers_le {u z A B : ℝ} (h₀ : u ≤ A) (h₁ : |z| * u ≤ B) :
    u ≤ (A + B) / (1 + |z|) := by
  rw [le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg z)), mul_add, mul_one,
    mul_comm u |z|]
  exact add_le_add h₀ h₁

/-- A linear inverse decay bound on the angular-frequency weighted Fourier
modulus gives a Cauchy majorant for the corresponding Fourier energy. -/
theorem fourier_energy_le_cauchy {u K z : ℝ} (hu : 0 ≤ u) (h : u ≤ K / (1 + |z|)) :
    u ^ 2 ≤ K ^ 2 * (1 + z ^ 2)⁻¹ := by
  have hp : 0 < 1 + |z| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg z)
  have hsq : 1 + z ^ 2 ≤ (1 + |z|) ^ 2 := by
    rw [add_sq, sq_abs]
    linarith only [abs_nonneg z]
  calc
    u ^ 2 ≤ (K / (1 + |z|)) ^ 2 := pow_le_pow_left₀ hu h 2
    _ = K ^ 2 * ((1 + |z|) ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)) hsq)
        (sq_nonneg _)

/-- Integrate the Cauchy majorant to bound a Schwartz derivative energy
by the squared weighted Fourier amplitude divided by the decay scale. -/
theorem schwartz_deriv_energy_le_cauchy (f : SchwartzMap ℝ ℂ) (m : ℕ) {K b : ℝ} (hb : 0 < b)
    (h :
      ∀ ξ, (2 * Real.pi * |ξ|) ^ m * ‖FourierTransform.fourier (f : ℝ → ℂ) ξ‖ ≤ K / (1 + |b * ξ|)) :
    (∫ x : ℝ, ‖iteratedDeriv m f x‖ ^ 2) ≤ K ^ 2 * (Real.pi / b) := by
  have hi := (integrable_inv_one_add_mul_sq hb.ne').const_mul (K ^ 2)
  refine
    (schwartz_deriv_energy_le f m hi fun ξ ↦
          fourier_energy_le_cauchy
            (mul_nonneg
              (pow_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (abs_nonneg _)) _)
              (norm_nonneg _))
            (h ξ)).trans_eq
      ?_
  rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos hb]

/-- The Fourier energy outside a symmetric interval is at most the
squared-derivative energy times the inverse squared cutoff scale. The
derivative order can be chosen independently of the cutoff. -/
theorem schwartz_fourier_tail_le_deriv (f : SchwartzMap ℝ ℂ) (m : ℕ) {X : ℝ} (hX : 0 < X) :
    (∫ ξ in (Set.Icc (-X) X)ᶜ, ‖FourierTransform.fourier (f : ℝ → ℂ) ξ‖ ^ 2) ≤
      ((2 * Real.pi * X) ^ m)⁻¹ ^ 2 * ∫ x : ℝ, ‖iteratedDeriv m f x‖ ^ 2 := by
  obtain ⟨g, hg⟩ := schwartz_iterated_deriv_exists f m
  let E (F : SchwartzMap ℝ ℂ) (ξ : ℝ) := ‖FourierTransform.fourier (F : ℝ → ℂ) ξ‖ ^ 2
  have hI (F : SchwartzMap ℝ ℂ) : MeasureTheory.Integrable (E F) := by
    dsimp only [E]
    rw [← SchwartzMap.fourier_coe]
    exact
      ((FourierTransform.fourier F).memLp 2 two_ne_zero).integrable_norm_pow (Nat.succ_ne_zero 1)
  let a := (2 * Real.pi * X) ^ m
  have ha : 0 < a := pow_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) hX) _
  have hC (ξ : ℝ) (hξ : ξ ∈ (Set.Icc (-X) X)ᶜ) : E f ξ ≤ a⁻¹ ^ 2 * E g ξ := by
    have hn := norm_fourier_schwartz_deriv f g m hg ξ
    have hξ' : X ≤ |ξ| := le_of_not_ge fun hh ↦ hξ (abs_le.mp hh)
    have hpow : a ≤ (2 * Real.pi * |ξ|) ^ m :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hX.le)
        (mul_le_mul_of_nonneg_left hξ' (mul_nonneg zero_le_two Real.pi_pos.le)) _
    have hf :
      ‖FourierTransform.fourier (f : ℝ → ℂ) ξ‖ ≤
        a⁻¹ * ‖FourierTransform.fourier (g : ℝ → ℂ) ξ‖ := by
      rw [← div_eq_inv_mul, le_div_iff₀ ha, mul_comm _ a, hn]
      exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hf _
  have h :=
    MeasureTheory.setIntegral_mono_on (hI f).integrableOn ((hI g).const_mul (a⁻¹ ^ 2)).integrableOn
      measurableSet_Icc.compl hC
  rw [MeasureTheory.integral_const_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  refine
    (MeasureTheory.setIntegral_le_integral (hI g)
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).trans_eq
      ?_
  dsimp only [E]
  rw [← SchwartzMap.fourier_coe, SchwartzMap.integral_norm_sq_fourier, ← hg]

/-- Apply the high-frequency derivative bound to the affine Schwartz sum
used in first Poisson. The derivative energy is summed over the same residues. -/
theorem affine_fourier_tail_le_deriv {ι : Type*} {q : ℕ} (U S : Finset ℤ) (V : Finset ι)
    (A : Finset (ZMod q)) (d ℓ : ι → ℤ) (F : ι → SchwartzMap ℝ ℂ) (ψ : ℤ → ℂ) (hU : ∀ j ∈ U, j ≠ 0)
    (hℓ : ∀ b ∈ V, ℓ b ≠ 0) (m : ℕ) {X : ℝ} (hX : 0 < X) :
    let G (a : ZMod q) (x : ℝ) :=
      ∑ j ∈ U,
        ∑ b ∈ V,
          ∑ n ∈ S,
            ((Int.gcd (q : ℤ) (n + ((a.val : ℤ) * j + d b)) : ℂ) * ψ n) *
              F b (((j : ℝ) * x + (n : ℝ)) / (ℓ b : ℝ))
    (∫ ξ in (Set.Icc (-X) X)ᶜ, ∑ a ∈ A, ‖FourierTransform.fourier (G a) ξ‖ ^ 2) ≤
      ((2 * Real.pi * X) ^ m)⁻¹ ^ 2 * ∑ a ∈ A, ∫ x : ℝ, ‖iteratedDeriv m (G a) x‖ ^ 2 := by
  intro G
  choose F₀ hF₀ using fun a : ZMod q ↦
    weighted_affine_sum_is_schwartz q U S V d ℓ F ψ (a.val : ℤ) hU hℓ
  have hEq (a : ZMod q) : G a = (F₀ a : ℝ → ℂ) := (funext (hF₀ a)).symm
  have hi (a : ZMod q) (_ : a ∈ A) :
    MeasureTheory.IntegrableOn (fun ξ ↦ ‖FourierTransform.fourier (F₀ a : ℝ → ℂ) ξ‖ ^ 2)
      (Set.Icc (-X) X)ᶜ := by
    rw [← SchwartzMap.fourier_coe]
    exact
      (((FourierTransform.fourier (F₀ a)).memLp 2 two_ne_zero).integrable_norm_pow
          (Nat.succ_ne_zero 1)).integrableOn
  simp only [hEq]
  rw [MeasureTheory.integral_finsetSum A hi, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ ↦ schwartz_fourier_tail_le_deriv (F₀ a) m hX

/-- Differentiating a real affine pullback of a complex Schwartz function
introduces one copy of the real slope for each derivative. -/
theorem iteratedDeriv_schwartz_affine (f : SchwartzMap ℝ ℂ) (m : ℕ) (s t x : ℝ) :
    iteratedDeriv m (fun y ↦ f (s * y + t)) x = s ^ m • iteratedDeriv m f (s * x + t) := by
  induction m generalizing f with
  | zero => rw [iteratedDeriv_zero, iteratedDeriv_zero, pow_zero, one_smul]
  | succ m ih =>
    let g := SchwartzMap.derivCLM ℂ ℂ f
    have hg : (g : ℝ → ℂ) = deriv f := funext (SchwartzMap.derivCLM_apply ℂ f)
    have h (y : ℝ) : deriv (fun y ↦ f (s * y + t)) y = s • g (s * y + t) := by
      have hlin : HasDerivAt (fun y : ℝ ↦ s * y + t) s y := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id y).const_mul s).add_const t
      rw [hg]
      exact ((f.differentiable (s * y + t)).hasDerivAt.scomp y hlin).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', funext h, iteratedDeriv_fun_const_smul_field,
      ih g, hg, pow_succ', smul_smul]

/-- Differentiate a finite affine gcd sum termwise while keeping the
slope power and cutoff weight on each individual summand. -/
theorem iteratedDeriv_weighted_affine_sum {ι : Type*} (U S : Finset ℤ) (V : Finset ι)
    (s : ℤ → ι → ℝ) (t : ι → ℤ → ℝ) (c : ℤ → ι → ℤ → ℂ) (F : ι → SchwartzMap ℝ ℂ) (m : ℕ) (x : ℝ) :
    iteratedDeriv m (fun y ↦ ∑ j ∈ U, ∑ b ∈ V, ∑ n ∈ S, c j b n * F b (s j b * y + t b n)) x =
      ∑ j ∈ U,
        ∑ b ∈ V, ∑ n ∈ S, c j b n * (s j b ^ m • iteratedDeriv m (F b) (s j b * x + t b n)) := by
  have hs (j : ℤ) (b : ι) (n : ℤ) : ContDiff ℝ m (fun y ↦ c j b n * F b (s j b * y + t b n)) := by
    have hf := (F b).smooth m
    exact contDiff_const.mul (hf.comp ((contDiff_const.mul contDiff_id).add contDiff_const))
  rw [iteratedDeriv_fun_sum
      (fun j _ ↦ (ContDiff.sum fun b _ ↦ ContDiff.sum fun n _ ↦ hs j b n).contDiffAt)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_fun_sum (fun b _ ↦ (ContDiff.sum fun n _ ↦ hs j b n).contDiffAt)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [iteratedDeriv_fun_sum (fun n _ ↦ (hs j b n).contDiffAt)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change iteratedDeriv m (fun y ↦ c j b n • F b (s j b * y + t b n)) x = _
  rw [iteratedDeriv_fun_const_smul_field, iteratedDeriv_schwartz_affine]
  rfl

/-- The squared energy of one differentiated affine term is the input
derivative energy times the cutoff weight, slope power, and Jacobian. -/
theorem affine_derivative_term_energy (f : SchwartzMap ℝ ℂ) (m : ℕ) (s t : ℝ) (c : ℂ) :
    (∫ x : ℝ, ‖c * (s ^ m • iteratedDeriv m f (s * x + t))‖ ^ 2) =
      (‖c‖ * |s| ^ m) ^ 2 * |s|⁻¹ * ∫ x : ℝ, ‖iteratedDeriv m f x‖ ^ 2 := by
  simp only [norm_mul, norm_smul, Real.norm_eq_abs, abs_pow, ← mul_assoc, mul_pow]
  rw [MeasureTheory.integral_const_mul]
  rw [MeasureTheory.Measure.integral_comp_mul_left (fun x ↦ ‖iteratedDeriv m f (x + t)‖ ^ 2),
    abs_inv, smul_eq_mul,
    MeasureTheory.integral_add_right_eq_self (fun x ↦ ‖iteratedDeriv m f x‖ ^ 2) t]
  simp only [mul_assoc]

/-- The squared integral of a finite sum of Schwartz functions is
bounded by the number of summands times their total squared energy. -/
theorem schwartz_sum_energy_le {ι : Type*} (I : Finset ι) (F : ι → SchwartzMap ℝ ℂ) :
    (∫ x : ℝ, ‖∑ i ∈ I, F i x‖ ^ 2) ≤ (I.card : ℝ) * ∑ i ∈ I, ∫ x : ℝ, ‖F i x‖ ^ 2 := by
  have hF (i : ι) (_ : i ∈ I) : MeasureTheory.Integrable (fun x ↦ ‖F i x‖ ^ 2) :=
    ((F i).memLp 2 two_ne_zero).integrable_norm_pow (Nat.succ_ne_zero 1)
  have hI : MeasureTheory.Integrable (fun x ↦ ‖∑ i ∈ I, F i x‖ ^ 2) := by
    simpa only [sum_apply] using
      (((∑ i ∈ I, F i).memLp 2 two_ne_zero).integrable_norm_pow (Nat.succ_ne_zero 1))
  have h :=
    MeasureTheory.integral_mono hI
      ((MeasureTheory.integrable_finsetSum I hF).const_mul (I.card : ℝ))
      (fun x ↦
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le I (fun i ↦ F i x)) 2).trans
          (sq_sum_le_card_mul_sum_sq (s := I) (f := fun i ↦ ‖F i x‖)))
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum I hF] at h
  exact h

/-- Bound the differentiated affine sum by the input derivative energies.
Each term keeps its own cutoff coefficient, slope power, and Jacobian. -/
theorem affine_derivative_sum_energy_le {ι : Type*} (U S : Finset ℤ) (V : Finset ι) (s : ℤ → ι → ℝ)
    (t : ι → ℤ → ℝ) (c : ℤ → ι → ℤ → ℂ) (F : ι → SchwartzMap ℝ ℂ) (m : ℕ)
    (hs : ∀ j ∈ U, ∀ b ∈ V, s j b ≠ 0) :
    let G (x : ℝ) := ∑ j ∈ U, ∑ b ∈ V, ∑ n ∈ S, c j b n * F b (s j b * x + t b n)
    (∫ x : ℝ, ‖iteratedDeriv m G x‖ ^ 2) ≤
      ((U.card : ℝ) * (V.card : ℝ) * (S.card : ℝ)) *
        ∑ j ∈ U,
          ∑ b ∈ V,
            ∑ n ∈ S,
              (‖c j b n‖ * |s j b| ^ m) ^ 2 * |s j b|⁻¹ *
                ∫ x : ℝ, ‖iteratedDeriv m (F b) x‖ ^ 2 := by
  intro G
  classical
  choose F₀ hF₀ using fun b : ι ↦ schwartz_iterated_deriv_exists (F b) m
  let I := U.attach ×ˢ (V.attach ×ˢ S)
  let H (i : U × (V × ℤ)) : SchwartzMap ℝ ℂ :=
    (c i.1 i.2.1 i.2.2 * (s i.1 i.2.1 : ℂ) ^ m) •
      affineSchwartz (F₀ i.2.1) (hs i.1 i.1.property i.2.1 i.2.1.property) (t i.2.1 i.2.2)
  have he (i : U × (V × ℤ)) (x : ℝ) :
    H i x =
      c i.1 i.2.1 i.2.2 *
        (s i.1 i.2.1 ^ m • iteratedDeriv m (F i.2.1) (s i.1 i.2.1 * x + t i.2.1 i.2.2)) := by
    simp only [H, smul_apply, smul_eq_mul, affineSchwartz_apply, hF₀, Complex.real_smul,
      Complex.ofReal_pow, mul_assoc]
  have hattach {α : Type} [AddCommMonoid α] (g : ℤ → ι → α) :
    (∑ j ∈ U.attach, ∑ b ∈ V.attach, g j.val b.val) = ∑ j ∈ U, ∑ b ∈ V, g j b := by
    calc
      _ = ∑ j ∈ U.attach, ∑ b ∈ V, g j.val b :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_attach V (g j.val)
      _ = _ := Finset.sum_attach U (fun j ↦ ∑ b ∈ V, g j b)
  have hterms (x : ℝ) :
    (∑ j ∈ U.attach,
        ∑ b ∈ V.attach,
          ∑ n ∈ S,
            c j.val b.val n *
              (s j.val b.val ^ m • iteratedDeriv m (F b.val) (s j.val b.val * x + t b.val n))) =
      iteratedDeriv m G x :=
    (hattach
          (fun j b ↦
            ∑ n ∈ S, c j b n * (s j b ^ m • iteratedDeriv m (F b) (s j b * x + t b n)))).trans
      (iteratedDeriv_weighted_affine_sum U S V s t c F m x).symm
  have h := schwartz_sum_energy_le I H
  simp only [I, Finset.card_product, Finset.card_attach, Nat.cast_mul, ← mul_assoc,
    Finset.sum_product, he, hterms, affine_derivative_term_energy] at h
  rw [hattach
      (fun j b ↦
        ∑ n ∈ S,
          (‖c j b n‖ * |s j b| ^ m) ^ 2 * |s j b|⁻¹ * ∫ x : ℝ, ‖iteratedDeriv m (F b) x‖ ^ 2)] at h
  exact h

/-- The retained energy splits exactly into a chosen frequency class and
its complement. Both integrals are finite under the individual window
integrability hypotheses. -/
theorem retained_window_energy_partition (U K : Finset ℤ) (q R : ℝ) (g : ℤ → ℤ → ℝ → ℝ)
    (P : ℤ → Prop) [DecidablePred P]
    (hg :
      ∀ j ∈ U,
        ∀ k ∈ K,
          MeasureTheory.IntegrableOn (g j k)
            {ξ : ℝ | k ∈ shiftedFrequencyBlock (q * ξ / (j : ℝ)) R}) :
    let J (S : Finset ℤ) :=
      ∫ ξ : ℝ, ∑ p ∈ (affinePoissonWindow U (q * ξ) R).filter (fun p ↦ p.2 ∈ S), g p.1 p.2 ξ
    J (K.filter P) + J (K.filter (fun k ↦ ¬P k)) = J K := by
  intro J
  let F (S : Finset ℤ) (ξ : ℝ) :=
    ∑ p ∈ (affinePoissonWindow U (q * ξ) R).filter (fun p ↦ p.2 ∈ S), g p.1 p.2 ξ
  have hI (S : Finset ℤ) (hS : S ⊆ K) : MeasureTheory.Integrable (F S) :=
    (integral_retained_window_sum U S q R g (fun j hj k hk ↦ hg j hj k (hS hk))).1
  change (∫ ξ : ℝ, F (K.filter P) ξ) + (∫ ξ : ℝ, F (K.filter (fun k ↦ ¬P k)) ξ) = _
  rw [←
    MeasureTheory.integral_add (hI _ (Finset.filter_subset _ _)) (hI _ (Finset.filter_subset _ _))]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun ξ ↦ ?_
  change F (K.filter P) ξ + F (K.filter (fun k ↦ ¬P k)) ξ = F K ξ
  simp only [F, Finset.mem_filter, ← Finset.filter_filter]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

/-- Two retained frequency classes with nonnegative energy can be charged
to their combined block using the larger of their two coefficients. -/
theorem retained_window_energy_weighted_le (U K : Finset ℤ) (q R : ℝ) (g : ℤ → ℤ → ℝ → ℝ)
    (P : ℤ → Prop) [DecidablePred P] (hg : ∀ j k ξ, 0 ≤ g j k ξ)
    (hi :
      ∀ j ∈ U,
        ∀ k ∈ K,
          MeasureTheory.IntegrableOn (g j k)
            {ξ : ℝ | k ∈ shiftedFrequencyBlock (q * ξ / (j : ℝ)) R})
    (a b : ℝ) :
    let J (S : Finset ℤ) :=
      ∫ ξ : ℝ, ∑ p ∈ (affinePoissonWindow U (q * ξ) R).filter (fun p ↦ p.2 ∈ S), g p.1 p.2 ξ
    a * J (K.filter P) + b * J (K.filter (fun k ↦ ¬P k)) ≤ max a b * J K := by
  intro J
  have h₀ (S : Finset ℤ) : 0 ≤ J S :=
    MeasureTheory.integral_nonneg fun ξ ↦ Finset.sum_nonneg fun p _ ↦ hg p.1 p.2 ξ
  have h : J (K.filter P) + J (K.filter (fun k ↦ ¬P k)) = J K :=
    retained_window_energy_partition U K q R g P hi
  rw [← h, mul_add]
  exact
    add_le_add (mul_le_mul_of_nonneg_right (le_max_left a b) (h₀ _))
      (mul_le_mul_of_nonneg_right (le_max_right a b) (h₀ _))

/-- Choose one divisor multiplicity for every nonzero dual product in
a bounded Fourier interval by using the endpoint in the divisor estimate. -/
theorem bounded_window_divisor_card_le {q r : ℕ} (hr : 0 < r) (U : Finset ℤ) {R M X : ℝ}
    (hR : 0 ≤ R) (hX : 0 ≤ X) (hM : ∀ j ∈ U, |(j : ℝ)| ≤ M) (hU : ∀ j ∈ U, j ≠ 0) :
    let B :=
      ((NumberTheory.Heilbronn.divisorPowerBoundConstant r : ℝ) * ((q : ℝ) * X + max 0 M * R + 1)) ^
        (1 / (r : ℝ))
    ∀ ξ ∈ Set.Icc (-X) X,
      ∀ p ∈ affinePoissonWindow U ((q : ℝ) * ξ) R,
        p.2 ≠ 0 → (p.1 * p.2).natAbs.divisors.card ≤ ⌊B⌋₊ := by
  intro B ξ hξ p hp hd
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hMR : 0 ≤ max 0 M * R := mul_nonneg (le_max_left _ _) hR
  have hB : 0 ≤ B :=
    Real.rpow_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (add_nonneg (mul_nonneg hq hX) hMR) zero_le_one))
      _
  refine
    (Nat.le_floor_iff hB).mpr
      ((affine_window_divisors_of_ne_zero (q := q) hr U ξ
            (fun j hj ↦ (hM j hj).trans (le_max_right 0 M)) hU hp hd).trans
        ?_)
  apply Real.rpow_le_rpow
  · apply mul_nonneg (Nat.cast_nonneg _)
    exact add_nonneg (add_nonneg (abs_nonneg _) hMR) zero_le_one
  · refine mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left ?_ _) _) (Nat.cast_nonneg _)
    rw [abs_mul, abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr hξ) hq
  · exact one_div_nonneg.mpr (Nat.cast_nonneg _)

/-- Bound the spatial affine moment by the finite-window Poisson estimate
and a tail bound in the input derivative energies. -/
theorem affine_moment_le_bounded_poisson {ι : Type*} {q k : ℕ} [NeZero q] (U S : Finset ℤ)
    (V : Finset ι) (A : Finset (ZMod q)) (d ℓ : ι → ℤ) (F : ι → SchwartzMap ℝ ℂ)
    (ψ : SchwartzMap ℝ ℂ) (m r : ℕ) (hk : 0 < k) {R M X a : ℝ} (hX : 0 < X) (ha : 0 < a)
    (hmin : ∀ j ∈ U, a ≤ |(j : ℝ)|) (hR : 0 < R) (hM₀ : 0 ≤ M) (hM : ∀ j ∈ U, |(j : ℝ)| ≤ M)
    (hU : ∀ j ∈ U, j ≠ 0) (hℓ : ∀ b ∈ V, ℓ b ≠ 0) (hs : ∀ n : ℤ, n ∉ S → ψ n = 0) :
    let Bτ :=
      ((NumberTheory.Heilbronn.divisorPowerBoundConstant k : ℝ) * ((q : ℝ) * X + max 0 M * R + 1)) ^
        (1 / (k : ℝ))
    let T := ⌊Bτ⌋₊
    let G (a : ZMod q) (x : ℝ) :=
      ∑ j ∈ U,
        ∑ b ∈ V,
          ∑ n ∈ S,
            ((Int.gcd (q : ℤ) (n + ((a.val : ℤ) * j + d b)) : ℂ) * ψ n) *
              F b (((j : ℝ) * x + (n : ℝ)) / (ℓ b : ℝ))
    let w (j : ℤ) (b : ι) (ξ : ℝ) :=
      (|((j : ℝ) / (ℓ b : ℝ))|⁻¹ : ℝ) •
        (FourierTransform.fourier (F b) : ℝ → ℂ) (ξ / ((j : ℝ) / (ℓ b : ℝ)))
    let C (p : ℤ × ℤ) (ξ : ℝ) :=
      ((((q : ℝ)⁻¹ : ℝ) • (FourierTransform.fourier (ψ : ℝ → ℂ) ((p.2 : ℝ) / q - ξ / (p.1 : ℝ)))) *
          gcdFourierCoefficient q p.2) *
        ∑ b ∈ V, w p.1 b ξ * ZMod.stdAddChar (-((p.2 : ZMod q) * (d b : ZMod q)))
    let D := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) ψ x‖
    let E :=
      poissonFirstRadiusFactor R * ((q.divisors.card : ℝ) * D * (((q : ℝ)⁻¹) ^ (m + 2))⁻¹) *
        (R ^ m)⁻¹ *
        ∑' k : ℤ, if k = 0 then 1 else 2 * (|(k : ℝ)| ^ 2)⁻¹
    let K := Finset.Icc ⌈-((q : ℝ) * X / a + R)⌉ ⌊(q : ℝ) * X / a + R⌋
    let J :=
      ∫ ξ : ℝ,
        ∑
          p ∈
            (affinePoissonWindow U ((q : ℝ) * ξ) R).filter (fun p ↦ p.2 ∈ K.filter (fun k ↦ k ≠ 0)),
          ‖C p ξ‖ ^ 2
    let B :=
      E ^ 2 * ((U.card : ℝ) * (V.card : ℝ)) *
        ∑ j ∈ U, ∑ b ∈ V, |((j : ℝ) / (ℓ b : ℝ))|⁻¹ * ∫ x : ℝ, ‖F b x‖ ^ 2
    let s (j : ℤ) (b : ι) := (j : ℝ) / (ℓ b : ℝ)
    let c (a : ZMod q) (j : ℤ) (b : ι) (n : ℤ) :=
      (Int.gcd (q : ℤ) (n + ((a.val : ℤ) * j + d b)) : ℂ) * ψ n
    let Bz :=
      2 * (M * R / (q : ℝ)) *
        (∑ j ∈ U, ((q.divisors.card : ℝ) * ‖ψ.toLp 1‖) * ∑ b ∈ V, |s j b|⁻¹ * ‖(F b).toLp 1‖) ^ 2
    let N₀ := (⌊2 * ((M * R) / (q : ℝ)) + 1⌋₊ * (2 * T) : ℕ)
    (∑ a ∈ A, ∫ x : ℝ, ‖G a x‖ ^ 2) ≤
      3 * ((A.card : ℝ) * (Bz + B) + ((q : ℝ) * (N₀ : ℝ)) * J) +
        ((2 * Real.pi * X) ^ r)⁻¹ ^ 2 *
          ∑ a ∈ A,
            ((U.card : ℝ) * (V.card : ℝ) * (S.card : ℝ)) *
              ∑ j ∈ U,
                ∑ b ∈ V,
                  ∑ n ∈ S,
                    (‖c a j b n‖ * |s j b| ^ r) ^ 2 * |s j b|⁻¹ *
                      ∫ x : ℝ, ‖iteratedDeriv r (F b) x‖ ^ 2 := by
  intro Bτ T G w C D E K J B s c Bz N₀
  have hτ := bounded_window_divisor_card_le (q := q) hk U hR.le hX.le hM hU
  choose F₀ hF₀ using fun a : ZMod q ↦
    weighted_affine_sum_is_schwartz q U S V d ℓ F (fun n ↦ ψ n) (a.val : ℤ) hU hℓ
  have hEq (a : ZMod q) : (F₀ a : ℝ → ℂ) = G a := funext (hF₀ a)
  have hsplit := schwartz_moment_eq_frequency_parts A F₀ X
  dsimp only at hsplit
  simp only [hEq] at hsplit
  rw [hsplit]
  refine
    add_le_add (bounded_affine_fourier_energy_le U S V A d ℓ F ψ m ha hmin hR hM₀ hM hU hℓ hs hτ) ?_
  refine (affine_fourier_tail_le_deriv U S V A d ℓ F (fun n ↦ ψ n) hU hℓ r hX).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) (sq_nonneg _)
  have h :=
    affine_derivative_sum_energy_le U S V s (fun b n ↦ (n : ℝ) / (ℓ b : ℝ)) (c a) F r
      (fun j hj b hb ↦
        div_ne_zero (Int.cast_ne_zero.mpr (hU j hj)) (Int.cast_ne_zero.mpr (hℓ b hb)))
  dsimp only at h
  simpa only [G, s, c, div_mul_eq_mul_div, ← add_div] using h

/-- In positive derivative order, combine the affine slope powers with
the Jacobian before bounding the slope. No lower bound on its magnitude
is needed beyond the nonzero hypothesis for change of variables. -/
theorem affine_derivative_weight_le {c : ℂ} {s C D : ℝ} (hs : s ≠ 0) (hC : ‖c‖ ≤ C) (hD : |s| ≤ D)
    (m : ℕ) : (‖c‖ * |s| ^ (m + 1)) ^ 2 * |s|⁻¹ ≤ C ^ 2 * D ^ (2 * m + 1) := by
  have hpow : (|s| ^ (m + 1)) ^ 2 * |s|⁻¹ = |s| ^ (2 * m + 1) := by
    rw [← pow_mul, show (m + 1) * 2 = (2 * m + 1) + 1 by ring, pow_succ, mul_assoc,
      mul_inv_cancel₀ (abs_ne_zero.mpr hs), mul_one]
  rw [mul_pow, mul_assoc, hpow]
  exact
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hC _) (pow_le_pow_left₀ (abs_nonneg _) hD _)
      (pow_nonneg (abs_nonneg _) _) (sq_nonneg _)

/-- For a finite affine sum, bound the high-frequency remainder in terms
of a uniform cutoff bound, a uniform upper slope bound, and the input
derivative energies. The gcd coefficient contributes at most the modulus. -/
theorem affine_fourier_tail_le_input_energy {ι : Type*} {q : ℕ} [NeZero q] (U S : Finset ℤ)
    (V : Finset ι) (A : Finset (ZMod q)) (d ℓ : ι → ℤ) (F : ι → SchwartzMap ℝ ℂ) (ψ : ℤ → ℂ)
    (hU : ∀ j ∈ U, j ≠ 0) (hℓ : ∀ b ∈ V, ℓ b ≠ 0) {X C D : ℝ} (hX : 0 < X) (hψ : ∀ n ∈ S, ‖ψ n‖ ≤ C)
    (hD : ∀ j ∈ U, ∀ b ∈ V, |(j : ℝ) / (ℓ b : ℝ)| ≤ D) (m : ℕ) :
    let G (a : ZMod q) (x : ℝ) :=
      ∑ j ∈ U,
        ∑ b ∈ V,
          ∑ n ∈ S,
            ((Int.gcd (q : ℤ) (n + ((a.val : ℤ) * j + d b)) : ℂ) * ψ n) *
              F b (((j : ℝ) * x + (n : ℝ)) / (ℓ b : ℝ))
    (∫ ξ in (Set.Icc (-X) X)ᶜ, ∑ a ∈ A, ‖FourierTransform.fourier (G a) ξ‖ ^ 2) ≤
      ((2 * Real.pi * X) ^ (m + 1))⁻¹ ^ 2 *
        ((A.card : ℝ) *
          (((U.card : ℝ) * (V.card : ℝ) * (S.card : ℝ)) *
            ((U.card : ℝ) * ((S.card : ℝ) * (((q : ℝ) * C) ^ 2 * D ^ (2 * m + 1))) *
              ∑ b ∈ V, ∫ x : ℝ, ‖iteratedDeriv (m + 1) (F b) x‖ ^ 2))) := by
  intro G
  let s (j : ℤ) (b : ι) := (j : ℝ) / (ℓ b : ℝ)
  let c (a : ZMod q) (j : ℤ) (b : ι) (n : ℤ) :=
    (Int.gcd (q : ℤ) (n + ((a.val : ℤ) * j + d b)) : ℂ) * ψ n
  let W := ((q : ℝ) * C) ^ 2 * D ^ (2 * m + 1)
  let E (b : ι) := ∫ x : ℝ, ‖iteratedDeriv (m + 1) (F b) x‖ ^ 2
  have hs (j : ℤ) (hj : j ∈ U) (b : ι) (hb : b ∈ V) : s j b ≠ 0 :=
    div_ne_zero (Int.cast_ne_zero.mpr (hU j hj)) (Int.cast_ne_zero.mpr (hℓ b hb))
  have hc (a : ZMod q) (j : ℤ) (b : ι) (n : ℤ) (hn : n ∈ S) : ‖c a j b n‖ ≤ (q : ℝ) * C := by
    have hq := Nat.pos_of_ne_zero (NeZero.ne q)
    have hg :=
      Nat.le_of_dvd hq
        (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (q : ℤ) (n + ((a.val : ℤ) * j + d b))))
    simp only [c, norm_mul, Complex.norm_natCast]
    exact mul_le_mul (Nat.cast_le.mpr hg) (hψ n hn) (norm_nonneg _) (Nat.cast_nonneg _)
  refine (affine_fourier_tail_le_deriv U S V A d ℓ F ψ hU hℓ (m + 1) hX).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have h :=
    affine_derivative_sum_energy_le U S V s (fun b n ↦ (n : ℝ) / (ℓ b : ℝ)) (c a) F (m + 1) hs
  dsimp only at h
  simp only [s, div_mul_eq_mul_div, ← add_div] at h
  refine
    h.trans
      (mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
  change
    (∑ j ∈ U, ∑ b ∈ V, ∑ n ∈ S, (‖c a j b n‖ * |s j b| ^ (m + 1)) ^ 2 * |s j b|⁻¹ * E b) ≤
      (U.card : ℝ) * ((S.card : ℝ) * W) * ∑ b ∈ V, E b
  have hfactor :
    (∑ _ ∈ U, ∑ b ∈ V, ∑ _ ∈ S, W * E b) = (U.card : ℝ) * ((S.card : ℝ) * W) * ∑ b ∈ V, E b := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc, Finset.mul_sum]
  rw [← hfactor]
  exact
    Finset.sum_le_sum fun j hj ↦
      Finset.sum_le_sum fun b hb ↦
        Finset.sum_le_sum fun n hn ↦
          mul_le_mul_of_nonneg_right
            (affine_derivative_weight_le (hs j hj b hb) (hc a j b n hn) (hD j hj b hb) m)
            (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)

/-- Choose the second-Poisson radius from the available smoothing width
and the least input slope. The resulting displacement windows fit inside
the interval on which the smoothing kernel has the prescribed height. -/
theorem second_poisson_radius_fits {ι : Type*} {q : ℝ} (hq : 0 < q) (V : Finset ι) (d : ι → ℝ)
    {a H T : ℝ} (ha : 0 < a) (hH : 0 < H) (hd : ∀ j ∈ V, a ≤ |d j|) (ψ : ℝ → ℝ)
    (hψ : ∀ x, |x| < H → T ≤ ψ x) :
    let R := a * H / q
    0 < R ∧ ∀ j ∈ V, ∀ x, |x| < q * R / |d j| → T ≤ ψ x := by
  intro R
  refine ⟨div_pos (mul_pos ha hH) hq, fun j hj x hx ↦ hψ x (hx.trans_le ?_)⟩
  have hd₀ := ha.trans_le (hd j hj)
  dsimp only [R]
  rw [mul_comm q, div_mul_cancel₀ _ hq.ne', div_le_iff₀ hd₀, mul_comm a]
  exact mul_le_mul_of_nonneg_left (hd j hj) hH.le

/-- A complex cutoff with real part at least one on the selected block
majorizes its nonnegative real affine sum in norm. Outside the selected
block only nonnegativity of the real part is needed. -/
theorem norm_cutoff_sum_ge_of_subset {ι : Type*} {U S : Finset ι} (hUS : U ⊆ S) (f : ι → ℝ)
    (w : ι → ℂ) (hf : ∀ i ∈ S, 0 ≤ f i) (hw₀ : ∀ i ∈ S, 0 ≤ (w i).re)
    (hw₁ : ∀ i ∈ U, 1 ≤ (w i).re) : (∑ i ∈ U, f i) ≤ ‖∑ i ∈ S, w i * (f i : ℂ)‖ := by
  calc
    _ ≤ ∑ i ∈ U, (w i).re * f i :=
      Finset.sum_le_sum fun i hi ↦ le_mul_of_one_le_left (hf i (hUS hi)) (hw₁ i hi)
    _ ≤ ∑ i ∈ S, (w i).re * f i :=
      Finset.sum_le_sum_of_subset_of_nonneg hUS fun i hi _ ↦ mul_nonneg (hw₀ i hi) (hf i hi)
    _ = (∑ i ∈ S, w i * (f i : ℂ)).re := by
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
    _ ≤ _ := Complex.re_le_norm _

/-- A cutoff that majorizes one on the selected shifts bounds the real
affine moment by the complex weighted moment. Finite Schwartz sums give
integrability on both sides. -/
theorem affine_real_moment_le_cutoff {ι : Type*} {q : ℕ} (U S₀ S : Finset ℤ) (V : Finset ι)
    (A : Finset (ZMod q)) (d ℓ : ι → ℤ) (F : ι → SchwartzMap ℝ ℂ) (f : ι → ℝ → ℝ)
    (hf : ∀ b, (F b : ℝ → ℂ) = fun x ↦ (f b x : ℂ)) (hf₀ : ∀ b x, 0 ≤ f b x) (ψ : ℤ → ℂ)
    (hU : ∀ j ∈ U, j ≠ 0) (hℓ : ∀ b ∈ V, ℓ b ≠ 0) (hS : S₀ ⊆ S) (hψ₀ : ∀ n ∈ S, 0 ≤ (ψ n).re)
    (hψ₁ : ∀ n ∈ S₀, 1 ≤ (ψ n).re) :
    let h (a : ZMod q) (x : ℝ) :=
      ∑ j ∈ U,
        ∑ b ∈ V,
          ∑ n ∈ S₀,
            (Int.gcd (q : ℤ) (n + ((a.val : ℤ) * j + d b)) : ℝ) *
              f b (((j : ℝ) * x + (n : ℝ)) / (ℓ b : ℝ))
    let G (a : ZMod q) (x : ℝ) :=
      ∑ j ∈ U,
        ∑ b ∈ V,
          ∑ n ∈ S,
            ((Int.gcd (q : ℤ) (n + ((a.val : ℤ) * j + d b)) : ℂ) * ψ n) *
              F b (((j : ℝ) * x + (n : ℝ)) / (ℓ b : ℝ))
    (∑ a ∈ A, ∫ x : ℝ, h a x ^ 2) ≤ ∑ a ∈ A, ∫ x : ℝ, ‖G a x‖ ^ 2 := by
  intro h G
  classical
  refine Finset.sum_le_sum fun a _ ↦ ?_
  obtain ⟨H, hH⟩ := weighted_affine_sum_is_schwartz q U S₀ V d ℓ F (fun _ ↦ 1) (a.val : ℤ) hU hℓ
  obtain ⟨G₀, hG₀⟩ := weighted_affine_sum_is_schwartz q U S V d ℓ F ψ (a.val : ℤ) hU hℓ
  have he (x : ℝ) : H x = (h a x : ℂ) := by
    simpa only [h, hf, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
      mul_one] using hH x
  have hn (x : ℝ) : 0 ≤ h a x :=
    Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun b _ ↦
        Finset.sum_nonneg fun n _ ↦ mul_nonneg (Nat.cast_nonneg _) (hf₀ b _)
  have hI : MeasureTheory.Integrable (fun x ↦ h a x ^ 2) := by
    refine ((H.memLp 2 two_ne_zero).integrable_norm_pow (Nat.succ_ne_zero 1)).congr ?_
    exact
      Filter.Eventually.of_forall fun x ↦ by
        dsimp only
        rw [he, Complex.norm_real, Real.norm_of_nonneg (hn x)]
  have hJ : MeasureTheory.Integrable (fun x ↦ ‖G a x‖ ^ 2) :=
    ((G₀.memLp 2 two_ne_zero).integrable_norm_pow (Nat.succ_ne_zero 1)).congr
      (Filter.Eventually.of_forall fun x ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (hG₀ x))
  apply MeasureTheory.integral_mono hI hJ
  intro x
  let h₁ (i : ℤ × (ι × ℤ)) :=
    (Int.gcd (q : ℤ) (i.2.2 + ((a.val : ℤ) * i.1 + d i.2.1)) : ℝ) *
      f i.2.1 (((i.1 : ℝ) * x + (i.2.2 : ℝ)) / (ℓ i.2.1 : ℝ))
  have hsub : U ×ˢ (V ×ˢ S₀) ⊆ U ×ˢ (V ×ˢ S) := by
    intro i hi
    obtain ⟨hj, ht⟩ := Finset.mem_product.mp hi
    obtain ⟨hb, hn⟩ := Finset.mem_product.mp ht
    exact Finset.mem_product.mpr ⟨hj, Finset.mem_product.mpr ⟨hb, hS hn⟩⟩
  have hh :=
    norm_cutoff_sum_ge_of_subset hsub h₁ (fun i ↦ ψ i.2.2)
      (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hf₀ i.2.1 _))
      (fun i hi ↦ hψ₀ i.2.2 (Finset.mem_product.mp (Finset.mem_product.mp hi).2).2)
      (fun i hi ↦ hψ₁ i.2.2 (Finset.mem_product.mp (Finset.mem_product.mp hi).2).2)
  apply pow_le_pow_left₀ (hn x) _ 2
  simpa only [Finset.sum_product, h₁, h, G, Complex.ofReal_mul, Complex.ofReal_natCast, hf,
    mul_left_comm (ψ _), ← mul_assoc] using hh

/-- Identify the unweighted residue–slope expression with the existing
affine gcd moment on the integer representatives of the outer residues. -/
theorem affine_slope_moment_eq {q : ℕ} [NeZero q] (V D U S : Finset ℤ) (A : Finset (ZMod q))
    (f : ℤ → ℝ → ℝ) :
    affineGcdMoment q (affineSlopeBlock V U D (fun _ _ ↦ S)) (fun i ↦ i.1) (fun i ↦ i.2.1)
        (fun i ↦ i.2.2.1) (fun i ↦ i.2.2.2) (A.image (fun a ↦ (a.val : ℤ))) f =
      ∑ a ∈ A,
        ∫ x : ℝ,
          (∑ j ∈ U,
              ∑ b ∈ V ×ˢ D,
                ∑ n ∈ S,
                  (Int.gcd (q : ℤ) (n + ((a.val : ℤ) * j + b.1 * b.2)) : ℝ) *
                    f b.1 (((j : ℝ) * x + (n : ℝ)) / (b.2 : ℝ))) ^
            2 := by
  unfold affineGcdMoment
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall fun x ↦ congrArg (fun y : ℝ ↦ y ^ 2) ?_
    simp only [affineGcdSum, affineSlopeBlock, Finset.sum_sigma, Finset.sum_product]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [add_comm ((a.val : ℤ) * j + b * d) n]
  · intro a _ b _ h
    change (a.val : ℤ) = (b.val : ℤ) at h
    exact ZMod.val_injective q (by exact_mod_cast h)

/-- Combine both Poisson steps for the residue–slope family. The affine
spatial moment is bounded by the common-window smoothed moment, the
two Poisson remainders, and the input derivative energies. -/
theorem affine_moment_le_smoothed_poisson {q k : ℕ} [NeZero q] (V D U S₀ S : Finset ℤ)
    (A : Finset (ZMod q)) (F : ℤ → SchwartzMap ℝ ℂ) (hU : ∀ j ∈ U, j ≠ 0) (ψ₁ : SchwartzMap ℝ ℂ)
    (hD : ∀ d ∈ D, d ≠ 0) (χ : SchwartzMap ℝ ℂ) {L R R₀ : ℝ} (hL : 0 < L) (hR : 0 < R)
    (hR₀ : 0 < R₀) (m₀ r : ℕ) (hk : 0 < k) {M₀ X₀ a₀ : ℝ} (hX₀ : 0 < X₀) (ha₀ : 0 < a₀)
    (hmin₀ : ∀ j ∈ U, a₀ ≤ |(j : ℝ)|) (hM₀nn : 0 ≤ M₀) (hM₀ : ∀ j ∈ U, |(j : ℝ)| ≤ M₀)
    (hs : ∀ n : ℤ, n ∉ S → ψ₁ n = 0) (hS : S₀ ⊆ S) (hψ₁₀ : ∀ n ∈ S, 0 ≤ (ψ₁ n).re)
    (hψ₁₁ : ∀ n ∈ S₀, 1 ≤ (ψ₁ n).re) (hχ : ∀ x : ℝ, 1 < |x| → χ x = 0) (hχ₀ : ∀ x : ℝ, 0 ≤ (χ x).re)
    (hχreal : ∀ x : ℝ, ((χ x).re : ℂ) = χ x) (m : ℕ) (ψ : ℝ → ℝ) (f : ℤ → ℝ → ℝ)
    (hF : ∀ b, (F b : ℝ → ℂ) = fun x ↦ (f b x : ℂ)) (X Y : ℤ → ℝ) {T B H M C : ℝ} (hC : 0 ≤ C)
    (hD₀ : ∀ d ∈ D, 0 ≤ (d : ℝ) ∧ (d : ℝ) ≤ C) (hf : ∀ j ∈ V, MeasureTheory.Integrable (f j))
    (hf₀ : ∀ j x, 0 ≤ f j x) (hf₂ : ∀ j ∈ V, MeasureTheory.MemLp (f j) 2 MeasureTheory.volume)
    (hX : ∀ b ∈ V, ∀ a ∈ D, ∀ x, f b x ≠ 0 → |(a : ℝ) * x| ≤ X a)
    (hY : ∀ j ∈ V, ∀ d ∈ D, ∀ x, f j x ≠ 0 → |x| ≤ Y d)
    (hN : ∀ a ∈ D, ∀ d ∈ D, X a + |(d : ℝ)| * (H + Y d) ≤ M) (hT₀ : 0 ≤ T)
    (hψI : MeasureTheory.Integrable ψ) (hψ : ∀ x, 0 ≤ ψ x) (hm : Measurable ψ) (hB : ∀ x, ψ x ≤ B)
    (hψs : ∀ x, ψ x ≠ 0 → |x| < H) (hT : ∀ d ∈ D, ∀ x, |x| < (q : ℝ) * R / |(d : ℝ)| → T ≤ ψ x)
    (hK :
      ∀ n ∈ Finset.Icc ⌈-((q : ℝ) * X₀ / a₀ + R₀)⌉ ⌊(q : ℝ) * X₀ / a₀ + R₀⌋,
        n ∈ Finset.Icc ⌈-L⌉ ⌊L⌋ ∧ 1 ≤ (χ ((n : ℝ) / L)).re) :
    let Bτ :=
      ((NumberTheory.Heilbronn.divisorPowerBoundConstant k : ℝ) *
          ((q : ℝ) * X₀ + max 0 M₀ * R₀ + 1)) ^
        (1 / (k : ℝ))
    let Nτ := ⌊Bτ⌋₊
    let P := V ×ˢ D
    let s (j : ℤ) (b : ℤ × ℤ) := (j : ℝ) / (b.2 : ℝ)
    let c (a : ZMod q) (j : ℤ) (b : ℤ × ℤ) (n : ℤ) :=
      (Int.gcd (q : ℤ) (n + ((a.val : ℤ) * j + b.1 * b.2)) : ℂ) * ψ₁ n
    let D₁ := ((2 * Real.pi) ^ (m₀ + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m₀ + 2) ψ₁ x‖
    let E₁ :=
      poissonFirstRadiusFactor R₀ * ((q.divisors.card : ℝ) * D₁ * (((q : ℝ)⁻¹) ^ (m₀ + 2))⁻¹) *
        (R₀ ^ m₀)⁻¹ *
        ∑' n : ℤ, if n = 0 then 1 else 2 * (|(n : ℝ)| ^ 2)⁻¹
    let B₁ :=
      E₁ ^ 2 * ((U.card : ℝ) * (P.card : ℝ)) * ∑ j ∈ U, ∑ b ∈ P, |s j b|⁻¹ * ∫ x : ℝ, ‖F b.1 x‖ ^ 2
    let B₂ :=
      ((2 * Real.pi * X₀) ^ r)⁻¹ ^ 2 *
        ∑ a ∈ A,
          ((U.card : ℝ) * (P.card : ℝ) * (S.card : ℝ)) *
            ∑ j ∈ U,
              ∑ b ∈ P,
                ∑ n ∈ S,
                  (‖c a j b n‖ * |s j b| ^ r) ^ 2 * |s j b|⁻¹ *
                    ∫ x : ℝ, ‖iteratedDeriv r (F b.1) x‖ ^ 2
    let Q := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ y : ℝ, ‖iteratedDeriv (m + 2) χ y‖
    let E :=
      L *
        (((1 + (R ^ 2)⁻¹) * (Q * (L ^ (m + 2))⁻¹) * (R ^ m)⁻¹) *
          ∑' n : ℤ, if n = 0 then 1 else 2 * (|(n : ℝ)| ^ 2)⁻¹)
    let W := Finset.Icc ⌈-M⌉ ⌊M⌋
    let J :=
      affineGcdMoment q (affineSlopeBlock V D D (fun _ _ ↦ W)) (fun i ↦ i.1) (fun i ↦ i.2.1)
        (fun i ↦ i.2.2.1) (fun i ↦ i.2.2.2) (V.image Neg.neg) (fun j ↦ affineSmooth ψ (f j))
    let B₀ :=
      ((q.divisors.card : ℝ) * ‖ψ₁.toLp 1‖) ^ 2 *
        ((∑ j ∈ U, |(j : ℝ)|⁻¹) *
          (2 * (R₀ / (q : ℝ)) *
            (C ^ 2 *
              ((L * ‖χ.toLp 1‖) * (Real.sqrt (∑ b ∈ V, ∫ x : ℝ, f b x ^ 2) * Real.sqrt J) +
                (∑ j ∈ V, ∑ _ ∈ D, ∑ _ ∈ D, ((q : ℝ) * T * E) * ∫ u : ℝ, f j u) *
                  (∑ b ∈ V, ∫ x : ℝ, f b x)))))
    let Bz :=
      2 * (M₀ * R₀ / (q : ℝ)) *
        (∑ j ∈ U, ((q.divisors.card : ℝ) * ‖ψ₁.toLp 1‖) * ∑ b ∈ P, |s j b|⁻¹ * ‖(F b.1).toLp 1‖) ^ 2
    let N₀ := (⌊2 * ((M₀ * R₀) / (q : ℝ)) + 1⌋₊ * (2 * Nτ) : ℕ)
    (q : ℝ) * T *
        affineGcdMoment q (affineSlopeBlock V U D (fun _ _ ↦ S₀)) (fun i ↦ i.1) (fun i ↦ i.2.1)
          (fun i ↦ i.2.2.1) (fun i ↦ i.2.2.2) (A.image (fun a ↦ (a.val : ℤ))) f ≤
      3 * ((q : ℝ) * (N₀ : ℝ) * B₀ + (A.card : ℝ) * (((q : ℝ) * T) * (Bz + B₁))) +
        ((q : ℝ) * T) * B₂ := by
  intro Bτ Nτ P s c D₁ E₁ B₁ B₂ Q E W J B₀ Bz N₀
  let G (a : ZMod q) (x : ℝ) :=
    ∑ j ∈ U, ∑ b ∈ P, ∑ n ∈ S, c a j b n * F b.1 (((j : ℝ) * x + (n : ℝ)) / (b.2 : ℝ))
  let K := (Finset.Icc ⌈-((q : ℝ) * X₀ / a₀ + R₀)⌉ ⌊(q : ℝ) * X₀ / a₀ + R₀⌋).filter (fun k ↦ k ≠ 0)
  let H₀ (p : ℤ × ℤ) (ξ : ℝ) :=
    (((q : ℝ)⁻¹ : ℝ) • FourierTransform.fourier (ψ₁ : ℝ → ℂ) ((p.2 : ℝ) / q - ξ / (p.1 : ℝ))) *
      gcdFourierCoefficient q p.2 *
      ∑ b ∈ P,
        ((|s p.1 b|⁻¹ : ℝ) • FourierTransform.fourier (F b.1 : ℝ → ℂ) (ξ / s p.1 b)) *
          ZMod.stdAddChar (-((p.2 : ZMod q) * ((b.1 * b.2 : ℤ) : ZMod q)))
  let J₀ :=
    ∫ ξ : ℝ, ∑ p ∈ (affinePoissonWindow U ((q : ℝ) * ξ) R₀).filter (fun p ↦ p.2 ∈ K), ‖H₀ p ξ‖ ^ 2
  let W₀ := (q : ℝ) * (N₀ : ℝ)
  let a := (q : ℝ) * T
  have h₁ : (∑ b ∈ A, ∫ x : ℝ, ‖G b x‖ ^ 2) ≤ 3 * ((A.card : ℝ) * (Bz + B₁) + W₀ * J₀) + B₂ :=
    affine_moment_le_bounded_poisson (q := q) U S P A (fun b ↦ b.1 * b.2) Prod.snd (fun b ↦ F b.1)
      ψ₁ m₀ r hk hX₀ ha₀ hmin₀ hR₀ hM₀nn hM₀ hU (fun b hb ↦ hD b.2 (Finset.mem_product.mp hb).2) hs
  have h₂ : a * J₀ ≤ B₀ := by
    have hh :=
      poisson_energy_le_smoothed_moment (q := q) V D U K hU ψ₁ hD χ hL hR hR₀.le hχ hχ₀ hχreal m ψ f
        X Y hC hD₀ hf hf₀ hf₂ hX hY hN hT₀ hψI hψ hm hB hψs hT
        (fun n hn ↦ hK n (Finset.mem_filter.mp hn).1)
    simpa only [a, J₀, H₀, s, P, hF, Finset.sum_product] using hh
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hT₀
  have hW : 0 ≤ W₀ := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [affine_slope_moment_eq]
  have hcut :=
    affine_real_moment_le_cutoff (q := q) U S₀ S P A (fun b ↦ b.1 * b.2) Prod.snd (fun b ↦ F b.1)
      (fun b ↦ f b.1) (fun b ↦ hF b.1) (fun b ↦ hf₀ b.1) (fun n ↦ ψ₁ n) hU
      (fun b hb ↦ hD b.2 (Finset.mem_product.mp hb).2) hS hψ₁₀ hψ₁₁
  refine (mul_le_mul_of_nonneg_left (hcut.trans h₁) ha).trans ?_
  calc
    _ = 3 * (W₀ * (a * J₀) + (A.card : ℝ) * (a * (Bz + B₁))) + a * B₂ := by ring
    _ ≤ _ :=
      add_le_add_left
        (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left h₂ hW) _)
          (Nat.cast_nonneg (α := ℝ) 3))
        _

/-- The real affine gcd sum depends on the outer integer only through
its residue modulo q. The spatial argument is unchanged by a new representative. -/
theorem affineGcdSum_eq_of_residue {ι : Type*} {q : ℕ} (U : Finset ι) (b m₁ m₂ m₃ : ι → ℤ)
    (f : ℤ → ℝ → ℝ) {a a' : ℤ} (h : (a : ZMod q) = (a' : ZMod q)) (x : ℝ) :
    affineGcdSum q U b m₁ m₂ m₃ f a x = affineGcdSum q U b m₁ m₂ m₃ f a' x := by
  unfold affineGcdSum
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let c (z : ℤ) := z * m₁ i + b i * m₂ i + m₃ i
  have hc : (c a : ZMod q) = (c a' : ZMod q) := by simp only [c, Int.cast_add, Int.cast_mul, h]
  have hm := (ZMod.intCast_eq_intCast_iff' (c a) (c a') q).mp hc
  have hg : Int.gcd (q : ℤ) (c a) = Int.gcd (q : ℤ) (c a') := by
    rw [Int.gcd_comm (q : ℤ), Int.gcd_comm (q : ℤ), ← Int.gcd_emod (c a) (q : ℤ), hm, Int.gcd_emod]
  change (Int.gcd (q : ℤ) (c a) : ℝ) * _ = (Int.gcd (q : ℤ) (c a') : ℝ) * _
  rw [hg]

/-- Negating the integer representatives preserves the moment on a
negation-invariant residue set, such as the set of units modulo q. -/
theorem affineGcdMoment_neg_reps_eq {ι : Type*} {q : ℕ} [NeZero q] (U : Finset ι)
    (b m₁ m₂ m₃ : ι → ℤ) (A : Finset (ZMod q)) (f : ℤ → ℝ → ℝ) (hA : A.image Neg.neg = A) :
    let V := A.image (fun a ↦ (a.val : ℤ))
    affineGcdMoment q U b m₁ m₂ m₃ (V.image Neg.neg) f = affineGcdMoment q U b m₁ m₂ m₃ V f := by
  intro V
  let E (z : ℤ) := ∫ x : ℝ, affineGcdSum q U b m₁ m₂ m₃ f z x ^ 2
  have hv : Function.Injective (fun a : ZMod q ↦ (a.val : ℤ)) := by
    intro a a' h
    change (a.val : ℤ) = (a'.val : ℤ) at h
    exact ZMod.val_injective q (by exact_mod_cast h)
  have hE (a : ZMod q) : E (-(a.val : ℤ)) = E ((-a).val : ℤ) := by
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall fun x ↦ congrArg (fun y : ℝ ↦ y ^ 2) ?_
    apply affineGcdSum_eq_of_residue
    simp only [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  change (∑ z ∈ V.image Neg.neg, E z) = ∑ z ∈ V, E z
  rw [Finset.sum_image neg_injective.injOn]
  dsimp only [V]
  rw [Finset.sum_image hv.injOn, Finset.sum_image hv.injOn]
  calc
    _ = ∑ a ∈ A, E ((-a).val : ℤ) := Finset.sum_congr rfl fun a _ ↦ hE a
    _ = ∑ a ∈ A.image Neg.neg, E (a.val : ℤ) := by rw [Finset.sum_image neg_injective.injOn]
    _ = _ := by rw [hA]

/-- The affine moment for a fixed finite triple of outer slopes, input
slopes and shifts. Both residue sets are fixed independently of the windows. -/
noncomputable def affineSlopeMoment (q : ℕ) (V A : Finset ℤ) (w : Finset ℤ × Finset ℤ × Finset ℤ)
    (f : ℤ → ℝ → ℝ) : ℝ :=
  affineGcdMoment q (affineSlopeBlock V w.1 w.2.1 (fun _ _ ↦ w.2.2)) (fun i ↦ i.1) (fun i ↦ i.2.1)
    (fun i ↦ i.2.2.1) (fun i ↦ i.2.2.2) A f

/-- Maximize the affine moment over a nonempty finite family of admissible
slope and shift windows. Each candidate uses the same residue sets. -/
noncomputable def affineSlopeMomentSup (q : ℕ) (V A : Finset ℤ)
    (W : Finset (Finset ℤ × Finset ℤ × Finset ℤ)) (hW : W.Nonempty) (f : ℤ → ℝ → ℝ) : ℝ :=
  W.sup' hW (fun w ↦ affineSlopeMoment q V A w f)

/-- The common smoothed window is bounded by the finite window maximum
once the window occurs in the candidate family. The residue symmetry
allows the maximum to use the original integer representatives. -/
theorem smoothed_slope_moment_le_sup {q : ℕ} [NeZero q] (A : Finset (ZMod q))
    (hA : A.image Neg.neg = A) (V : Finset ℤ) (hV : V = A.image (fun a ↦ (a.val : ℤ)))
    (D S : Finset ℤ) (W : Finset (Finset ℤ × Finset ℤ × Finset ℤ)) (hw : (D, D, S) ∈ W) (ψ : ℝ → ℝ)
    (f : ℤ → ℝ → ℝ) :
    affineSlopeMoment q V (V.image Neg.neg) (D, D, S) (fun b ↦ affineSmooth ψ (f b)) ≤
      affineSlopeMomentSup q V V W ⟨(D, D, S), hw⟩ (fun b ↦ affineSmooth ψ (f b)) := by
  let g (b : ℤ) := affineSmooth ψ (f b)
  have he :
    affineSlopeMoment q V (V.image Neg.neg) (D, D, S) g = affineSlopeMoment q V V (D, D, S) g := by
    unfold affineSlopeMoment
    simpa only [← hV] using
      affineGcdMoment_neg_reps_eq (affineSlopeBlock V D D (fun _ _ ↦ S)) (fun i ↦ i.1)
        (fun i ↦ i.2.1) (fun i ↦ i.2.2.1) (fun i ↦ i.2.2.2) A g hA
  exact he.le.trans (Finset.le_sup' (fun w ↦ affineSlopeMoment q V V w g) hw)

/-- Lift a uniform Poisson recurrence over individual windows to the
finite maximum. At a maximizing window the smoothed successor is another
candidate, so its moment is bounded by the maximum for the smoothed family. -/
theorem affineSlopeMomentSup_recurrence {q : ℕ} [NeZero q] (A : Finset (ZMod q))
    (hA : A.image Neg.neg = A) (V : Finset ℤ) (hV : V = A.image (fun a ↦ (a.val : ℤ)))
    (W : Finset (Finset ℤ × Finset ℤ × Finset ℤ)) (hW : W.Nonempty)
    (S : Finset ℤ × Finset ℤ × Finset ℤ → Finset ℤ) (hS : ∀ w ∈ W, (w.2.1, w.2.1, S w) ∈ W)
    (ψ : ℝ → ℝ) (f : ℤ → ℝ → ℝ) (a B : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h :
      ∀ w ∈ W,
        a * affineSlopeMoment q V V w f ≤
          B +
            C *
              Real.sqrt
                (affineSlopeMoment q V (V.image Neg.neg) (w.2.1, w.2.1, S w)
                  (fun b ↦ affineSmooth ψ (f b)))) :
    a * affineSlopeMomentSup q V V W hW f ≤
      B + C * Real.sqrt (affineSlopeMomentSup q V V W hW (fun b ↦ affineSmooth ψ (f b))) := by
  obtain ⟨w, hw, he⟩ := Finset.exists_mem_eq_sup' hW (fun w ↦ affineSlopeMoment q V V w f)
  change affineSlopeMomentSup q V V W hW f = affineSlopeMoment q V V w f at he
  rw [he]
  refine (h w hw).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC))
  exact smoothed_slope_moment_le_sup A hA V hV w.2.1 (S w) W (hS w hw) ψ f

end PseudoPrime.AnalyticNumberTheory.LogFreeDensity
