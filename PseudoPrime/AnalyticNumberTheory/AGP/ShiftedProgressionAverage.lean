/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.ProgressionTheta
import PseudoPrime.AnalyticNumberTheory.AGP.BrunTitchmarshSpecialization

/-! # Finite AGP averaging with shifted reciprocal losses -/

public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- A reciprocal sum at most `1/60` leaves at least a quarter of the
unscaled theta main term after removing bad quotients. The raw prime
count follows directly from the theta lower bound and the logarithm cap. -/
theorem shifted_crt_count_allowance {L d X : ℕ} (hX : 2 ^ 56 ≤ X) (hL : 0 < L) (hd : 0 < d)
    (hdL : d ∣ L) (hdX : d ≤ X ^ 2) (hL4 : L.Coprime 4) (hfactors : ∀ r ∈ L.primeFactors, r ≤ X)
    (hrec : (∑ r ∈ L.primeFactors, (r : ℝ)⁻¹) ≤ 1 / 60) (hd4 : d.Coprime 4)
    (hθ :
      ((d * X ^ 3 : ℕ) : ℝ) / (2 * ((d * 4).totient : ℝ)) ≤
        thetaInProgressionReal ((d * X ^ 3 : ℕ) : ℝ) (d * 4)
          (progressionCoprimeResidue d 4 3 hd4)) :
    let y := d * X ^ 3
    let M := (y : ℝ) / ((d * 4).totient : ℝ) / Real.log ((X ^ 5 : ℕ) : ℝ)
    M / 4 + (badQuotientPrimeCountInProgression y d 4 3 L hd4 : ℝ) ≤
      (primeCountInProgression y (d * 4) (progressionCoprimeResidue d 4 3 hd4) : ℝ) := by
  dsimp only
  let y := d * X ^ 3
  let ℓ := Real.log ((X ^ 5 : ℕ) : ℝ)
  let M := (y : ℝ) / ((d * 4).totient : ℝ) / ℓ
  have hX₁ : 1 < X := (by decide : 1 < (2 : ℕ) ^ 56).trans_le hX
  have hℓ : 0 < ℓ :=
    Real.log_pos (by exact_mod_cast hX₁.trans_le (Nat.le_self_pow (by decide : 5 ≠ 0) X))
  have hy : 0 < y := Nat.mul_pos hd (pow_pos (Nat.zero_lt_one.trans hX₁) _)
  have hyle : y ≤ X ^ 5 := by exact (Nat.mul_le_mul_right (X ^ 3) hdX).trans_eq (by rw [← pow_add])
  have hφ : (0 : ℝ) < (d * 4).totient :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos hd (by decide)))
  have hM : 0 ≤ M := div_nonneg (div_nonneg (Nat.cast_nonneg y) hφ.le) hℓ.le
  have hraw :
    M / 2 ≤ (primeCountInProgression y (d * 4) (progressionCoprimeResidue d 4 3 hd4) : ℝ) := by
    have he : M / 2 = ((y : ℝ) / (2 * ((d * 4).totient : ℝ))) / ℓ := by
      dsimp only [M]
      ring
    rw [he]
    apply (div_le_iff₀ hℓ).mpr
    rw [thetaInProgressionReal_natCast] at hθ
    refine hθ.trans ((thetaInProgression_le_primeCount_mul_log y (d * 4) _).trans ?_)
    exact
      mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hy) (Nat.cast_le.mpr hyle))
        (Nat.cast_nonneg _)
  have hshift :=
    shifted_prime_reciprocals_le L.primeFactors (δ := 1 / 60) (by norm_num only)
      (fun _ h => Nat.prime_of_mem_primeFactors h) hrec
  have hshift' : (∑ r ∈ L.primeFactors, ((r : ℝ) - 1)⁻¹) ≤ 1 / 59 := by
    convert hshift using 1
    norm_num only
  have hsum :
    (∑ r ∈ L.primeFactors.attach,
        (primeCountInProgression y (d * r.val * 4)
            (progressionCoprimeResidue (d * r.val) 4 3
              (Nat.Coprime.mul_left hd4
                (hL4.coprime_dvd_left (Nat.mem_primeFactors.mp r.property).2.1))) :
          ℝ)) ≤
      7 * (∑ r ∈ L.primeFactors, ((r : ℝ) - 1)⁻¹) * M := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_attach L.primeFactors]
    apply Finset.sum_le_sum
    intro r _
    obtain ⟨hr, hrL, _⟩ := Nat.mem_primeFactors.mp r.property
    exact agp_sieve_bound_shifted hX hL hd hdL hr hrL (hfactors r.val r.property) hL4 hrec
  have hbad := badQuotientCount_le_factor_crt y d 4 3 L hd hL.ne' hd4 (by decide) hL4
  have hbadR := (Nat.cast_le (α := ℝ)).mpr hbad
  rw [Nat.cast_sum] at hbadR
  have hbudget :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hshift' (by norm_num only : (0 : ℝ) ≤ 7))
      hM
  change M / 4 + _ ≤ _
  linarith only [hraw, hbadR.trans hsum, hbudget, hM]

/-- For each divisor of L ≤ X, convert the theta lower bound using log(LX³).
With shifted reciprocal sum at most 1/60, the bad quotient cost uses log(X⁵). -/
theorem proper_divisor_count_allowance {L d X : ℕ} (hX : 2 ^ 56 ≤ X) (hL : 0 < L) (hd : 0 < d)
    (hdL : d ∣ L) (hLX : L ≤ X) (hL4 : L.Coprime 4)
    (hrec : (∑ r ∈ L.primeFactors, ((r : ℝ) - 1)⁻¹) ≤ 1 / 60) (hd4 : d.Coprime 4)
    (hθ :
      ((d * X ^ 3 : ℕ) : ℝ) / (2 * ((d * 4).totient : ℝ)) ≤
        thetaInProgressionReal ((d * X ^ 3 : ℕ) : ℝ) (d * 4)
          (progressionCoprimeResidue d 4 3 hd4)) :
    let y := d * X ^ 3
    let M := (y : ℝ) / ((d * 4).totient : ℝ) / Real.log ((X ^ 5 : ℕ) : ℝ)
    ((y : ℝ) / (2 * ((d * 4).totient : ℝ))) / Real.log ((L * X ^ 3 : ℕ) : ℝ) - 7 / 60 * M +
        (badQuotientPrimeCountInProgression y d 4 3 L hd4 : ℝ) ≤
      (primeCountInProgression y (d * 4) (progressionCoprimeResidue d 4 3 hd4) : ℝ) := by
  dsimp only
  let y := d * X ^ 3
  let ℓ := Real.log ((X ^ 5 : ℕ) : ℝ)
  let M := (y : ℝ) / ((d * 4).totient : ℝ) / ℓ
  have hX₁ : 1 < X := (by decide : 1 < (2 : ℕ) ^ 56).trans_le hX
  have hℓ : 0 < ℓ :=
    Real.log_pos (by exact_mod_cast hX₁.trans_le (Nat.le_self_pow (by decide : 5 ≠ 0) X))
  have hy : 0 < y := Nat.mul_pos hd (pow_pos (Nat.zero_lt_one.trans hX₁) _)
  have hyle := Nat.mul_le_mul_right (X ^ 3) (Nat.le_of_dvd hL hdL)
  have hB : 0 < Real.log ((L * X ^ 3 : ℕ) : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (Nat.one_lt_pow (by decide : 3 ≠ 0) hX₁).trans_le (Nat.le_mul_of_pos_left _ hL)
  have hφ : (0 : ℝ) < (d * 4).totient :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos hd (by decide)))
  have hM : 0 ≤ M := div_nonneg (div_nonneg (Nat.cast_nonneg y) hφ.le) hℓ.le
  have hraw :
    ((y : ℝ) / (2 * ((d * 4).totient : ℝ))) / Real.log ((L * X ^ 3 : ℕ) : ℝ) ≤
      (primeCountInProgression y (d * 4) (progressionCoprimeResidue d 4 3 hd4) : ℝ) := by
    apply (div_le_iff₀ hB).mpr
    rw [thetaInProgressionReal_natCast] at hθ
    refine hθ.trans ((thetaInProgression_le_primeCount_mul_log y (d * 4) _).trans ?_)
    exact
      mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hy) (Nat.cast_le.mpr hyle))
        (Nat.cast_nonneg _)
  have hrec' : (∑ r ∈ L.primeFactors, (r : ℝ)⁻¹) ≤ 1 / 60 := by
    apply le_trans _ hrec
    apply Finset.sum_le_sum
    intro r hr
    apply inv_anti₀ _ (sub_le_self _ zero_le_one)
    exact sub_pos.mpr (Nat.one_lt_cast.mpr (Nat.prime_of_mem_primeFactors hr).one_lt)
  have hsum :
    (∑ r ∈ L.primeFactors.attach,
        (primeCountInProgression y (d * r.val * 4)
            (progressionCoprimeResidue (d * r.val) 4 3
              (Nat.Coprime.mul_left hd4
                (hL4.coprime_dvd_left (Nat.mem_primeFactors.mp r.property).2.1))) :
          ℝ)) ≤
      7 * (∑ r ∈ L.primeFactors, ((r : ℝ) - 1)⁻¹) * M := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_attach L.primeFactors]
    apply Finset.sum_le_sum
    intro r _
    obtain ⟨hr, hrL, _⟩ := Nat.mem_primeFactors.mp r.property
    exact agp_sieve_bound_shifted hX hL hd hdL hr hrL ((Nat.le_of_dvd hL hrL).trans hLX) hL4 hrec'
  have hbad := badQuotientCount_le_factor_crt y d 4 3 L hd hL.ne' hd4 (by decide) hL4
  have hbadR := (Nat.cast_le (α := ℝ)).mpr hbad
  rw [Nat.cast_sum] at hbadR
  have hbudget :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrec (by norm_num only : (0 : ℝ) ≤ 7)) hM
  change _ - 7 / 60 * M + _ ≤ _
  linarith only [hraw, hbadR.trans hsum, hbudget]

/-- For positive logarithms B ≤ 4l, the net coefficient is positive. Replacing
the totient by its upper bound 2d therefore gives the uniform proper-divisor allowance. -/
theorem proper_divisor_net_lower {B l d φ X : ℝ} (hB : 0 < B) (hl : 0 < l) (hcap : B ≤ 4 * l)
    (hφ : 0 < φ) (hφd : φ ≤ 2 * d) (hX : 0 ≤ X) :
    (1 / (4 * B) - 7 / (600 * l)) * X ≤ d * X / (2 * φ) / B - 7 / 60 * (d * X / φ / (5 * l)) := by
  have hcoef : 0 ≤ 1 / (4 * B) - 7 / (600 * l) := by
    apply sub_nonneg.mpr
    rw [div_le_div_iff₀ (mul_pos (by norm_num only) hl) (mul_pos (by norm_num only) hB)]
    linarith only [hcap, hl]
  have hscale : X ≤ 2 * d * X / φ := by
    rw [le_div_iff₀ hφ, mul_comm X]
    exact mul_le_mul_of_nonneg_right hφd hX
  refine (mul_le_mul_of_nonneg_left hscale hcoef).trans_eq ?_
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The shifted sieve and the theta bound at dX³ guarantee the uniform per-divisor
allowance used before removing forbidden primes and averaging over quotients. -/
theorem proper_divisor_good_count {L d X : ℕ} (hX : 2 ^ 56 ≤ X) (hL : 0 < L) (hd : 0 < d)
    (hdL : d ∣ L) (hLX : L ≤ X) (hL4 : L.Coprime 4)
    (hrec : (∑ r ∈ L.primeFactors, ((r : ℝ) - 1)⁻¹) ≤ 1 / 60) (hd4 : d.Coprime 4)
    (hθ :
      ((d * X ^ 3 : ℕ) : ℝ) / (2 * ((d * 4).totient : ℝ)) ≤
        thetaInProgressionReal ((d * X ^ 3 : ℕ) : ℝ) (d * 4)
          (progressionCoprimeResidue d 4 3 hd4)) :
    (1 / (4 * Real.log ((L * X ^ 3 : ℕ) : ℝ)) - 7 / (600 * Real.log X)) * (X : ℝ) ^ 3 +
        (badQuotientPrimeCountInProgression (d * X ^ 3) d 4 3 L hd4 : ℝ) ≤
      (primeCountInProgression (d * X ^ 3) (d * 4) (progressionCoprimeResidue d 4 3 hd4) : ℝ) := by
  have hx : 1 < X := (by decide : 1 < (2 : ℕ) ^ 56).trans_le hX
  have hl := Real.log_pos (Nat.one_lt_cast.mpr hx : (1 : ℝ) < X)
  have hB :=
    Real.log_pos
      (Nat.one_lt_cast.mpr
          ((Nat.one_lt_pow (by decide : 3 ≠ 0) hx).trans_le (Nat.le_mul_of_pos_left _ hL)) :
        (1 : ℝ) < (L * X ^ 3 : ℕ))
  have hpow : L * X ^ 3 ≤ X ^ 4 := by exact (Nat.mul_le_mul_right (X ^ 3) hLX).trans_eq (by ring)
  have hcap :=
    Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hL (pow_pos (Nat.zero_lt_of_lt hx) _)))
      (Nat.cast_le.mpr hpow : ((L * X ^ 3 : ℕ) : ℝ) ≤ (X ^ 4 : ℕ))
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hcap
  have hφ : (0 : ℝ) < (d * 4).totient :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos hd (by decide)))
  have hφd : ((d * 4).totient : ℝ) ≤ 2 * (d : ℝ) := by
    rw [Nat.totient_mul hd4, Nat.cast_mul, show Nat.totient 4 = 2 by decide, Nat.cast_ofNat,
      mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.totient_le d)) (by norm_num only)
  have h := proper_divisor_count_allowance hX hL hd hdL hLX hL4 hrec hd4 hθ
  dsimp only at h
  rw [Nat.cast_pow (n := 5), Real.log_pow, Nat.cast_ofNat, Nat.cast_mul d, Nat.cast_pow] at h
  exact
    (add_le_add_left (proper_divisor_net_lower hB hl hcap hφ hφd (pow_nonneg (Nat.cast_nonneg X) 3))
          _).trans
      h

/-- Average the shifted-reciprocal allowance over a finite set of seed
divisors. A divisor count exceeding `16*T*log(X^5)` provides more than
`T` primes at a single quotient coprime to the seed modulus. -/
theorem exists_primes_of_shifted_average {L X T : ℕ} (D : Finset ℕ) (hX : 2 ^ 56 ≤ X) (hL : 0 < L)
    (hL4 : L.Coprime 4) (hfactor : ∀ r ∈ L.primeFactors, r ≤ X)
    (hrec : (∑ r ∈ L.primeFactors, (r : ℝ)⁻¹) ≤ 1 / 60) (hD : ∀ d ∈ D, 0 < d ∧ d ∣ L ∧ d ≤ X ^ 2)
    (hθ :
      ∀ d ∈ D,
        ∀ hd4 : d.Coprime 4,
          ((d * X ^ 3 : ℕ) : ℝ) / (2 * ((d * 4).totient : ℝ)) ≤
            thetaInProgressionReal ((d * X ^ 3 : ℕ) : ℝ) (d * 4)
              (progressionCoprimeResidue d 4 3 hd4))
    (hcount : 16 * (T : ℝ) * Real.log ((X ^ 5 : ℕ) : ℝ) < D.card) :
    ∃ k ∈ positiveCoprimeParameters L (X ^ 3),
      ∃ P : Finset ℕ,
        T < P.card ∧ ∀ p ∈ P, Nat.Prime p ∧ p ≤ X ^ 5 ∧ p % 4 = 3 ∧ ∃ d ∈ D, p = d * k + 1 := by
  let x (d : ℕ) := d * X ^ 3
  let ℓ := Real.log ((X ^ 5 : ℕ) : ℝ)
  let c := (X : ℝ) ^ 3 / (16 * ℓ)
  have hX₁ : 1 < X := (by decide : 1 < (2 : ℕ) ^ 56).trans_le hX
  have hℓ : 0 < ℓ :=
    Real.log_pos (by exact_mod_cast hX₁.trans_le (Nat.le_self_pow (by decide : 5 ≠ 0) X))
  have hc : 0 < c :=
    div_pos (pow_pos (Nat.cast_pos.mpr (Nat.zero_lt_one.trans hX₁)) _)
      (mul_pos (by norm_num only) hℓ)
  have hK : (positiveCoprimeParameters L (X ^ 3)).card ≤ X ^ 3 :=
    (Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel])
  have hmargin : (↑((positiveCoprimeParameters L (X ^ 3)).card * T) : ℝ) < c * (D.card : ℝ) := by
    have hK' : (↑((positiveCoprimeParameters L (X ^ 3)).card * T) : ℝ) ≤ (X : ℝ) ^ 3 * (T : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right T hK
    have he : (X : ℝ) ^ 3 * (T : ℝ) = c * (16 * (T : ℝ) * ℓ) := by
      dsimp only [c]
      rw [mul_right_comm (16 : ℝ) (T : ℝ), ← mul_assoc,
        div_mul_cancel₀ _ (mul_pos (by norm_num only) hℓ).ne']
    exact (hK'.trans_eq he).trans_lt (mul_lt_mul_of_pos_left hcount hc)
  have hcop (d : ℕ) (hd : d ∈ D) := hL4.coprime_dvd_left (hD d hd).2.1
  obtain ⟨k, hk, P, hP, hp⟩ :=
    exists_primes_of_crt_badAllowance D x (X ^ 5) (X ^ 3) 4 3 L T c (fun d hd => (hD d hd).1) hcop
      (by decide) (fun _ _ => Nat.le_succ _)
      (fun d hd => (Nat.mul_le_mul_right (X ^ 3) (hD d hd).2.2).trans_eq (by rw [← pow_add]))
      hmargin
      (by
        intro d hd
        have hraw :=
          shifted_crt_count_allowance hX hL (hD d hd).1 (hD d hd).2.1 (hD d hd).2.2 hL4 hfactor hrec
            (hcop d hd) (hθ d hd (hcop d hd))
        have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (hD d hd).1
        have hφ : (0 : ℝ) < (d * 4).totient :=
          Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos (hD d hd).1 (by decide)))
        have hφle : ((d * 4).totient : ℝ) ≤ (d : ℝ) * 4 := by exact_mod_cast Nat.totient_le (d * 4)
        have hmain : c ≤ ((x d : ℝ) / ((d * 4).totient : ℝ) / ℓ) / 4 := by
          have hf : (X : ℝ) ^ 3 / 4 ≤ (x d : ℝ) / ((d * 4).totient : ℝ) := by
            apply (le_div_iff₀ hφ).mpr
            dsimp only [x]
            rw [Nat.cast_mul, Nat.cast_pow]
            have h :=
              mul_le_mul_of_nonneg_left hφle
                (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by norm_num only) :
                  0 ≤ (X : ℝ) ^ 3 / 4)
            linarith only [h]
          have he : c = ((X : ℝ) ^ 3 / 4 / ℓ) / 4 := by
            dsimp only [c]; ring
          rw [he]
          exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hf hℓ.le) (by norm_num only)
        exact (add_le_add hmain le_rfl).trans hraw)
  exact ⟨k, hk, P, hP, fun p h => by simpa only [show (3 : ℕ) % 4 = 3 by decide] using hp p h⟩

/-- Use precisely `s` first-stage seed primes, then apply the modulus-four
sieve to the remaining divisors after exceptional-factor removal. The
explicit margin pays for excluding divisors at most `q`. The output retains
the size and totient bounds of the original seed used for coprimality. -/
theorem exists_primes_of_exact_seed (S E : Finset ℕ) {s M R X q T : ℕ} (hs : 0 < s) (hM : 0 < M)
    (hMR : M ≤ R) (hX : 2 ^ 56 ≤ X) (hRX : R + 1 ≤ X) (hsize : (R + 1) ^ s ≤ X ^ 2)
    (hprime : ∀ p ∈ S, p.Prime) (hprev : ∀ p ∈ S, p - 1 ∣ M)
    (hcount : s + Nat.primeCounting (60 * s) ≤ S.card) (hE : ∀ e ∈ E, 1 < e) (hE4 : ∀ e ∈ E, ¬e ∣ 4)
    (hθ :
      ∀ d : ℕ,
        q < d →
          d ≤ X ^ 2 →
          (∀ e ∈ E, ¬e ∣ d * 4) →
          ∀ hd4 : d.Coprime 4,
            ((d * X ^ 3 : ℕ) : ℝ) / (2 * ((d * 4).totient : ℝ)) ≤
              thetaInProgressionReal ((d * X ^ 3 : ℕ) : ℝ) (d * 4)
                (progressionCoprimeResidue d 4 3 hd4))
    (hmargin :
      16 * (T : ℝ) * Real.log ((X ^ 5 : ℕ) : ℝ) + (q + 1 : ℝ) < ((2 ^ (s - E.card) : ℕ) : ℝ)) :
    ∃ L : ℕ,
      2 < L ∧
        3 ≤ ArithmeticFunction.carmichael L ∧
        L.primeFactors.card = s ∧
        (∀ p ∈ L.primeFactors, p ≤ R + 1) ∧
        ArithmeticFunction.carmichael L ∣ M ∧
        ArithmeticFunction.carmichael L ≤ R ∧
        L ≤ (R + 1) ^ s ∧
        L.totient ≤ R ^ s ∧
        ∃ k ∈ positiveCoprimeParameters L (X ^ 3),
          ∃ P : Finset ℕ,
            T < P.card ∧
              ∀ p ∈ P,
                Nat.Prime p ∧
                  p ≤ X ^ 5 ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ q < d ∧ d ≤ X ^ 2 ∧ p = d * k + 1 := by
  obtain ⟨S', hsub, hcard, hcut, hsq, hfac, _, hrec, _, hlam, hlamR, hLR, hφ⟩ :=
    exists_exact_seed_modulus S 60 s M R (by decide) hM hMR hprime hprev hcount
  let L := S'.prod id
  have hL : 0 < L := Nat.pos_of_ne_zero hsq.ne_zero
  have hω : L.primeFactors.card = s := by rw [hfac, hcard]
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (hcard ▸ hs)
  have hrPrime := hprime r (hsub hr)
  have hrL := Nat.dvd_of_mem_primeFactors (hfac ▸ hr)
  have hcutFour (p : ℕ) (hp : p ∈ S') : 4 < p :=
    ((by decide : 4 ≤ 60).trans (Nat.le_mul_of_pos_right 60 hs)).trans_lt (hcut p hp)
  have hrLarge := hcutFour r hr
  have hLtwo := (by decide : 2 < 4).trans (hrLarge.trans_le (Nat.le_of_dvd hL hrL))
  have hlamDvd := ArithmeticFunction.carmichael_dvd hrL
  rw [ArithmeticFunction.carmichael_of_prime hrPrime] at hlamDvd
  have hlamPos := Nat.pos_of_dvd_of_pos hlam hM
  have hlamThree := (Nat.sub_le_sub_right hrLarge.le 1).trans (Nat.le_of_dvd hlamPos hlamDvd)
  have hL4 : L.Coprime 4 := by
    by_contra hn
    obtain ⟨p, hp, hpL, hp4⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpL, hsq.ne_zero⟩
    rw [hfac] at hmem
    exact (hcutFour p hmem).not_ge (Nat.le_of_dvd (by decide : 0 < 4) hp4)
  have hbound (p : ℕ) (hp : p ∈ L.primeFactors) : p ≤ R + 1 := by
    rw [hfac] at hp
    exact Nat.sub_le_iff_le_add.mp ((Nat.le_of_dvd hM (hprev p (hsub hp))).trans hMR)
  let F := exceptionalFreePartForModulus L E 4
  let D := largeRestrictedDivisors F (X ^ 2) q
  have hF := exceptionalFreePartForModulus_properties L E 4 hsq.ne_zero hsq
  have hFle : F ≤ X ^ 2 := (Nat.le_of_dvd hL hF.2.2.1).trans (hLR.trans hsize)
  have htail := restrictedDivisors_card_sub_threshold_le_large F (X ^ 2) q
  rw [restrictedDivisors_eq_divisors_of_le hF.1.ne_zero hFle] at htail
  have hcardD : (2 ^ (s - E.card) : ℕ) ≤ D.card + (q + 1) :=
    (exact_seed_exceptional_divisor_lower E 4 hsq hω).2.2.trans (Nat.sub_le_iff_le_add.mp htail)
  have hcardR : ((2 ^ (s - E.card) : ℕ) : ℝ) ≤ (D.card : ℝ) + (q + 1 : ℝ) := by
    exact_mod_cast hcardD
  have hcountD := lt_of_add_lt_add_right (hmargin.trans_le hcardR)
  have hmem (d : ℕ) (hd : d ∈ D) := (mem_largeRestrictedDivisors hF.1.ne_zero).mp hd
  obtain ⟨k, hk, P, hP, hp⟩ :=
    exists_primes_of_shifted_average D hX hL hL4 (fun r h => (hbound r h).trans hRX)
      (by simpa only [Nat.cast_ofNat, one_div] using hrec)
      (fun d hd =>
        ⟨(Nat.zero_le q).trans_lt (hmem d hd).2.2, (hmem d hd).1.trans hF.2.2.1, (hmem d hd).2.1⟩)
      (fun d hd hd4 =>
        hθ d (hmem d hd).2.2 (hmem d hd).2.1
          (exceptionalFreePartForModulus_divisors_avoid L E 4 hsq.ne_zero hsq hE hE4 hL4 d
            (hmem d hd).1)
          hd4)
      hcountD
  refine ⟨L, hLtwo, hlamThree, hω, hbound, hlam, hlamR, hLR, hφ, k, hk, P, hP, fun p hpP => ?_⟩
  obtain ⟨hprime, hle, hmod, d, hd, heq⟩ := hp p hpP
  exact ⟨hprime, hle, hmod, d, (hmem d hd).1.trans hF.2.2.1, (hmem d hd).2.2, (hmem d hd).2.1, heq⟩

/-- There are at most (N+2)/4 positive coprime multipliers through N in the
class two modulo four. Division by four injects them into the corresponding range. -/
theorem two_mod_four_parameters_card_le (L N : ℕ) :
    ((positiveCoprimeParameters L N).filter (fun k ↦ k % 4 = 2)).card ≤ (N + 2) / 4 := by
  apply
    Finset.card_le_card_of_injOn (fun k ↦ k / 4) (t := Finset.range ((N + 2) / 4)) _ _ |>.trans_eq
      (Finset.card_range _)
  · intro k hk
    obtain ⟨hk, hr⟩ := Finset.mem_filter.mp hk
    have hn := (mem_positiveCoprimeParameters.mp hk).2.1
    apply Finset.mem_range.mpr
    change k / 4 < (N + 2) / 4
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    have hkey := Nat.mod_add_div k 4
    rw [hr] at hkey
    rw [Nat.succ_mul, Nat.mul_comm (k / 4)]
    linarith only [hn, hkey]
  · intro a ha b hb he
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    change a / 4 = b / 4 at he
    exact
      (Nat.mod_add_div a 4).symm.trans
        ((congrArg₂ (· + ·) (ha'.trans hb'.symm) (congrArg (4 * ·) he)).trans (Nat.mod_add_div b 4))

/-- For odd r, division by r sends excluded multipliers in the class two modulo
four injectively into the same class up to N/r. -/
theorem excluded_parameters_card_le {r L N : ℕ} (hr : Odd r) (K : Finset ℕ)
    (hK : K ⊆ (positiveCoprimeParameters L N).filter (fun k ↦ k % 4 = 2)) :
    (K.filter (fun k ↦ r ∣ k)).card ≤ (N / r + 2) / 4 := by
  have hpos : 0 < r := Nat.pos_of_ne_zero (fun h ↦ Nat.not_odd_zero (h ▸ hr : Odd (0 : ℕ)))
  apply le_trans _ (two_mod_four_parameters_card_le L (N / r))
  apply Finset.card_le_card_of_injOn (fun k ↦ k / r)
  · intro k hk
    obtain ⟨hkK, hd⟩ := Finset.mem_filter.mp hk
    obtain ⟨hpar, hm⟩ := Finset.mem_filter.mp (hK hkK)
    obtain ⟨hkpos, hkN, hc⟩ := mem_positiveCoprimeParameters.mp hpar
    obtain ⟨e, rfl⟩ := hd
    change r * e / r ∈ (positiveCoprimeParameters L (N / r)).filter (fun k ↦ k % 4 = 2)
    rw [Nat.mul_div_cancel_left e hpos]
    apply Finset.mem_filter.mpr
    refine ⟨mem_positiveCoprimeParameters.mpr ⟨Nat.pos_of_mul_pos_left hkpos, ?_, ?_⟩, ?_⟩
    · exact (Nat.le_div_iff_mul_le hpos).mpr ((Nat.mul_comm e r).trans_le hkN)
    · exact hc.coprime_dvd_left (dvd_mul_left e r)
    · have hodd : Nat.ModEq 2 r 1 := Nat.odd_iff.mp hr
      have hmul : Nat.ModEq 4 (r * e) 2 := hm
      have hcop : Nat.Coprime 4 r := (Nat.coprime_two_right.mpr hr).symm.pow_left 2
      exact Nat.ModEq.cancel_left_of_coprime hcop (hmul.trans (hodd.mul_right' 2).symm)
  · intro a ha b hb he
    obtain ⟨_, ha'⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hb'⟩ := Finset.mem_filter.mp hb
    exact
      (Nat.div_mul_cancel ha').symm.trans
        ((congrArg (fun n ↦ n * r) he).trans (Nat.div_mul_cancel hb'))

/-- Over any divisor family D, the total number of old prime pairs lost on
excluding multiples of an odd r is bounded uniformly by the number of labels
times the maximum number of eligible multiples. -/
theorem lost_prime_pairs_le {r L N : ℕ} (hr : Odd r) (D K : Finset ℕ)
    (hK : K ⊆ (positiveCoprimeParameters L N).filter (fun k ↦ k % 4 = 2)) :
    (∑ d ∈ D, ((K.filter (fun k ↦ Nat.Prime (d * k + 1))).filter (fun k ↦ r ∣ k)).card) ≤
      D.card * ((N / r + 2) / 4) := by
  have h (d : ℕ) :
    ((K.filter (fun k ↦ Nat.Prime (d * k + 1))).filter (fun k ↦ r ∣ k)).card ≤ (N / r + 2) / 4 := by
    apply le_trans _ (excluded_parameters_card_le hr K hK)
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using
    Finset.sum_le_sum (s := D) (fun d _ ↦ h d)

/-- If the prime factors of the selected multipliers do not cover the candidate set,
one fresh candidate preserves every multiplier and all old prime pairs. -/
theorem exists_prime_preserving_pairs {L N : ℕ} (hL : L ≠ 0) (R K : Finset ℕ)
    (hR : ∀ r ∈ R, Nat.Prime r ∧ ¬r ∣ L) (hK : K ⊆ positiveCoprimeParameters L N)
    (hc : (R ∩ K.biUnion Nat.primeFactors).card < R.card) (y q : ℕ) :
    ∃ r ∈ R,
      K ⊆ positiveCoprimeParameters (r * L) N ∧
        (∑ d ∈ largeRestrictedDivisors L y q, (K.filter (fun k ↦ Nat.Prime (d * k + 1))).card) ≤
          ∑ d ∈ largeRestrictedDivisors (r * L) y q,
            (K.filter (fun k ↦ Nat.Prime (d * k + 1))).card := by
  obtain ⟨r, hr, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨hp, hf⟩ := hR r hr
  refine ⟨r, hr, ?_, ?_⟩
  · intro k hk
    obtain ⟨hpos, hle, hcop⟩ := mem_positiveCoprimeParameters.mp (hK hk)
    have hnd : ¬r ∣ k := fun hd ↦
      hout
        (Finset.mem_inter.mpr
          ⟨hr,
            Finset.mem_biUnion.mpr ⟨k, hk, Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.ne_of_gt hpos⟩⟩⟩)
    exact
      mem_positiveCoprimeParameters.mpr
        ⟨hpos, hle, (hp.coprime_iff_not_dvd.mpr hnd).symm.mul_right hcop⟩
  · rw [sum_large_divisors_mul_prime hL hp hf]
    exact Nat.le_add_right _ _

/-- On any chosen subset of eligible multipliers, an average exceeding T gives one
multiplier with more than T distinct primes from the odd divisor labels. -/
theorem exists_primes_of_selected_parameters (D K : Finset ℕ) (L X T : ℕ) (hD : ∀ d ∈ D, Odd d)
    (hK : K ⊆ (positiveCoprimeParameters L (X ^ 3)).filter (fun k ↦ k % 4 = 2))
    (h :
      K.card * T < ∑ d ∈ D, (K.filter (fun k ↦ Nat.Prime (d * k + 1) ∧ d * k + 1 ≤ X ^ 5)).card) :
    ∃ k ∈ positiveCoprimeParameters L (X ^ 3),
      ∃ P : Finset ℕ,
        T < P.card ∧ ∀ p ∈ P, Nat.Prime p ∧ p ≤ X ^ 5 ∧ p % 4 = 3 ∧ ∃ d ∈ D, p = d * k + 1 := by
  have hm (d : ℕ) (hd : d ∈ D) (k : ℕ) (hk : k ∈ K) : (d * k + 1) % 4 = 3 % 4 := by
    have hk' := (Finset.mem_filter.mp (hK hk)).2
    have hodd : Nat.ModEq 2 d 1 := Nat.odd_iff.mp (hD d hd)
    have htwo : Nat.ModEq 4 k 2 := hk'
    exact ((htwo.mul_left d).trans (hodd.mul_right' 2)).add_right 1
  have he (d : ℕ) (hd : d ∈ D) :
    K.filter (fun k ↦ Nat.Prime (d * k + 1) ∧ d * k + 1 ≤ X ^ 5 ∧ (d * k + 1) % 4 = 3 % 4) =
      K.filter (fun k ↦ Nat.Prime (d * k + 1) ∧ d * k + 1 ≤ X ^ 5) := by
    apply Finset.filter_congr
    intro k hk
    simp only [hm d hd k hk, and_true]
  obtain ⟨k, hk, P, hp⟩ :=
    exists_prime_set_from_divisor_pair_count D K (X ^ 5) 4 3 T
      (fun _ hk ↦ (mem_positiveCoprimeParameters.mp (Finset.mem_filter.mp (hK hk)).1).1)
      (by simpa only [Finset.sum_congr rfl (fun d hd ↦ congrArg Finset.card (he d hd))] using h)
  exact ⟨k, (Finset.mem_filter.mp (hK hk)).1, P, hp⟩

/-- For odd divisor labels, every prime congruent to three modulo four uses a
multiplier congruent to two. Averaging over just these coprime multipliers
gives a prime set from one aggregate count with no per-divisor lower bound. -/
theorem exists_primes_of_even_parameter_count (D : Finset ℕ) (L X T : ℕ)
    (hD : ∀ d ∈ D, Odd d)
    (h : let K := (positiveCoprimeParameters L (X ^ 3)).filter (fun k ↦ k % 4 = 2)
         K.card * T < ∑ d ∈ D,
           (K.filter (fun k ↦ Nat.Prime (d * k + 1) ∧ d * k + 1 ≤ X ^ 5)).card) :
    ∃ k ∈ positiveCoprimeParameters L (X ^ 3), ∃ P : Finset ℕ,
      T < P.card ∧ ∀ p ∈ P, Nat.Prime p ∧ p ≤ X ^ 5 ∧ p % 4 = 3 ∧ ∃ d ∈ D, p = d * k + 1 := by
  exact exists_primes_of_selected_parameters D _ L X T hD (fun _ hk ↦ hk) h

/-- Among pairs (d,k) with positive divisor d of L and k coprime to L, the value
kd+1 determines the pair. Its predecessor recovers d by taking the gcd with L. -/
theorem progression_prime_injOn {L : ℕ} {P : Finset (ℕ × ℕ)} (hd : ∀ z ∈ P, 0 < z.1 ∧ z.1 ∣ L)
    (hk : ∀ z ∈ P, z.2.Coprime L) : Set.InjOn (fun z : ℕ × ℕ ↦ z.2 * z.1 + 1) P := by
  intro a ha b hb he
  have hm : a.2 * a.1 = b.2 * b.1 := Nat.add_right_cancel he
  have h₁ :=
    (Nat.gcd_mul_of_coprime_of_dvd (hk a ha) (hd a ha).2).symm.trans
      ((congrArg (fun n ↦ Nat.gcd n L) hm).trans
        (Nat.gcd_mul_of_coprime_of_dvd (hk b hb) (hd b hb).2))
  exact Prod.ext h₁ (Nat.eq_of_mul_eq_mul_right (hd b hb).1 (h₁ ▸ hm))

/-- Before averaging over k, removing all pairs with kd+1 in a finite forbidden set
costs at most its cardinality across the entire family. -/
theorem good_pairs_avoid_finite_primes {L : ℕ} (P : Finset (ℕ × ℕ)) (F : Finset ℕ)
    (hd : ∀ z ∈ P, 0 < z.1 ∧ z.1 ∣ L) (hk : ∀ z ∈ P, z.2.Coprime L) :
    P.card ≤ (P.filter (fun z ↦ z.2 * z.1 + 1 ∉ F)).card + F.card := by
  let p (z : ℕ × ℕ) := z.2 * z.1 + 1 ∈ F
  have hi := progression_prime_injOn hd hk
  have hb : (P.filter p).card ≤ F.card :=
    Finset.card_le_card_of_injOn (fun z ↦ z.2 * z.1 + 1) (fun _ hz ↦ (Finset.mem_filter.mp hz).2)
      (fun _ ha _ hb he ↦ hi (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 he)
  have h := Finset.card_filter_add_card_filter_not (s := P) p
  change P.card ≤ (P.filter (fun z ↦ ¬p z)).card + F.card
  linarith only [h, hb]

/-- If the raw pairs outnumber the forbidden values plus N for each possible quotient,
some quotient has more than N distinct allowed progression values, with their divisor labels. -/
theorem exists_quotient_avoiding_primes {L N : ℕ} (P : Finset (ℕ × ℕ)) (F K : Finset ℕ)
    (hd : ∀ z ∈ P, 0 < z.1 ∧ z.1 ∣ L) (hk : ∀ z ∈ P, z.2.Coprime L) (hK : ∀ z ∈ P, z.2 ∈ K)
    (hcount : K.card * N + F.card < P.card) :
    ∃ k ∈ K, ∃ Q : Finset ℕ, N < Q.card ∧ ∀ p ∈ Q, p ∉ F ∧ ∃ d, (d, k) ∈ P ∧ p = k * d + 1 := by
  let S := P.filter (fun z ↦ z.2 * z.1 + 1 ∉ F)
  have hs := good_pairs_avoid_finite_primes P F hd hk
  change P.card ≤ S.card + F.card at hs
  have hn : K.card * N < S.card := by linarith only [hs, hcount]
  obtain ⟨k, hkK, h⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (fun z (hz : z ∈ S) ↦ hK z (Finset.mem_filter.mp hz).1) hn
  let U := S.filter (fun z ↦ z.2 = k)
  have hu : U ⊆ P := (Finset.filter_subset _ S).trans (Finset.filter_subset _ P)
  have hi := progression_prime_injOn hd hk
  refine ⟨k, hkK, U.image (fun z ↦ z.2 * z.1 + 1), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn (fun a ha b hb he ↦ hi (hu ha) (hu hb) he)]
    exact h
  · intro p hp
    obtain ⟨⟨d, j⟩, hz, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hj, rfl⟩ := Finset.mem_filter.mp hz
    exact ⟨(Finset.mem_filter.mp hj).2, d, (Finset.mem_filter.mp hj).1, rfl⟩

/-- All divisor and quotient pairs contributing a prime in the reduced class three
modulo four, with its own cutoff dX³ at each divisor d. -/
def shiftedPrimePairs (D : Finset ℕ) (L X : ℕ) : Finset (ℕ × ℕ) :=
  (D.sigma fun d ↦
        (positiveCoprimeParameters L (X ^ 3)).filter
          (fun k ↦ Nat.Prime (d * k + 1) ∧ d * k + 1 ≤ d * X ^ 3 ∧ (d * k + 1) % 4 = 3)).map
    (Equiv.sigmaEquivProd ℕ ℕ).toEmbedding

/-- A pair belongs exactly when its label, quotient, prime, cutoff and residue meet
the defining finite conditions. -/
theorem mem_shiftedPrimePairs {D : Finset ℕ} {L X d k : ℕ} :
    (d, k) ∈ shiftedPrimePairs D L X ↔
      d ∈ D ∧
        k ∈ positiveCoprimeParameters L (X ^ 3) ∧
        Nat.Prime (d * k + 1) ∧ d * k + 1 ≤ d * X ^ 3 ∧ (d * k + 1) % 4 = 3 := by
  change (Equiv.sigmaEquivProd ℕ ℕ).toEmbedding ⟨d, k⟩ ∈ _ ↔ _
  simp only [shiftedPrimePairs, Finset.mem_map', Finset.mem_sigma, Finset.mem_filter]

/-- Summing the uniform shifted sieve allowance over the chosen divisors counts
distinct pairs before forbidden values are removed. Theta is required only on D. -/
theorem shiftedPrimePairs_card_lower {L X : ℕ} (D : Finset ℕ) (hX : 2 ^ 56 ≤ X) (hL : 0 < L)
    (hLX : L ≤ X) (hL4 : L.Coprime 4) (hrec : (∑ r ∈ L.primeFactors, ((r : ℝ) - 1)⁻¹) ≤ 1 / 60)
    (hd : ∀ d ∈ D, 0 < d ∧ d ∣ L)
    (hθ :
      ∀ d ∈ D,
        ∀ hd4 : d.Coprime 4,
          ((d * X ^ 3 : ℕ) : ℝ) / (2 * ((d * 4).totient : ℝ)) ≤
            thetaInProgressionReal ((d * X ^ 3 : ℕ) : ℝ) (d * 4)
              (progressionCoprimeResidue d 4 3 hd4)) :
    D.card * ((1 / (4 * Real.log ((L * X ^ 3 : ℕ) : ℝ)) - 7 / (600 * Real.log X)) * (X : ℝ) ^ 3) ≤
      ((shiftedPrimePairs D L X).card : ℝ) := by
  let hdm (d : ℕ) (ho : d ∈ D) := hL4.coprime_dvd_left (hd d ho).2
  have hs :=
    Finset.sum_le_sum (s := D.attach)
      (fun d _ ↦
        le_sub_iff_add_le.mpr
          (proper_divisor_good_count hX hL (hd d d.property).1 (hd d d.property).2 hLX hL4 hrec
            (hdm d d.property) (hθ d d.property (hdm d d.property))))
  have h := hs.trans (sum_crt_net_le_coprime_count D (fun d ↦ d * X ^ 3) 4 3 L hdm (by decide))
  rw [← Nat.cast_sum,
    coprimeProgression_sum_positive_pairs D _ (X ^ 3) 4 3 L (fun d ho ↦ (hd d ho).1)
      (fun _ _ ↦ Nat.le_succ _)] at h
  simpa only [shiftedPrimePairs, Finset.card_map, Finset.card_sigma, Finset.sum_const,
    Finset.card_attach, nsmul_eq_mul, show 3 % 4 = 3 by decide] using h

/-- A divisor coprime to four producing a progression value three modulo four
forces its quotient to be two modulo four. -/
theorem quotient_two_of_progression {d k : ℕ} (hd : d.Coprime 4) (hp : (d * k + 1) % 4 = 3) :
    k % 4 = 2 := by
  have hc : (d % 4).Coprime 4 := by
    change Nat.gcd (d % 4) 4 = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact hd
  have table :
    ∀ a b : Fin 4, a.val.Coprime 4 → (a.val * b.val % 4 + 1 % 4) % 4 = 3 → b.val = 2 := by decide
  apply table ⟨d % 4, Nat.mod_lt d (by decide)⟩ ⟨k % 4, Nat.mod_lt k (by decide)⟩ hc
  simpa only [Nat.add_mod (d * k) 1, Nat.mul_mod d k] using hp

end PseudoPrime.AnalyticNumberTheory.AGP
