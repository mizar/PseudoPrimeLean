/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors

/-! # Divisor intervals for smooth moduli in zero-density estimates -/

public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity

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
      field_simp [hd.ne']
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
    apply (Real.log_le_log_iff (by positivity) hM).mp
    simp only [Real.log_mul (by positivity : (q * d ^ (-1 / 2 : ℝ) * T ^ (1 / 2 : ℝ)) ≠ 0)
          (Real.rpow_pos_of_pos hp _).ne',
      Real.log_mul (by positivity : q * d ^ (-1 / 2 : ℝ) ≠ 0) (Real.rpow_pos_of_pos hT _).ne',
      Real.log_mul hq.ne' (Real.rpow_pos_of_pos hd _).ne', Real.log_rpow hp, Real.log_rpow hT,
      Real.log_rpow hd, hlog]
    linarith only [h₂]
  have hC : q * d ^ (1 / 3 : ℝ) * T * L ^ (2 - 4 * σ) ≤ M := by
    apply (Real.log_le_log_iff (by positivity) hM).mp
    simp only [Real.log_mul (by positivity : q * d ^ (1 / 3 : ℝ) * T ≠ 0)
          (Real.rpow_pos_of_pos hp _).ne',
      Real.log_mul (by positivity : q * d ^ (1 / 3 : ℝ) ≠ 0) hT.ne',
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
  exact (smooth_short_of_four_terms hq hT hs hlo hhi hC hl hu hfour).trans
    (mul_le_mul_of_nonneg_left (smooth_short_power_le hQ hlo hhi)
      (mul_nonneg (by norm_num only) hC))

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity
