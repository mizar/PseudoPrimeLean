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
      field_simp [hℓ.ne']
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
    exists_exact_seed_modulus S 60 s M R (by decide) hs hM hMR hprime hprev hcount
  let L := S'.prod id
  have hL : 0 < L := Nat.pos_of_ne_zero hsq.ne_zero
  have hω : L.primeFactors.card = s := by rw [hfac, hcard]
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (hcard ▸ hs)
  have hrPrime := hprime r (hsub hr)
  have hrL := Nat.dvd_of_mem_primeFactors (hfac ▸ hr)
  have hrLarge : 4 < r := by
    have := hcut r hr; omega
  have hLtwo := (by decide : 2 < 4).trans (hrLarge.trans_le (Nat.le_of_dvd hL hrL))
  have hlamDvd := ArithmeticFunction.carmichael_dvd hrL
  rw [ArithmeticFunction.carmichael_of_prime hrPrime] at hlamDvd
  have hlamPos := Nat.pos_of_dvd_of_pos hlam hM
  have hlamThree := (show 3 ≤ r - 1 by omega).trans (Nat.le_of_dvd hlamPos hlamDvd)
  have hL4 : L.Coprime 4 := by
    by_contra hn
    obtain ⟨p, hp, hpL, hp4⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpL, hsq.ne_zero⟩
    rw [hfac] at hmem
    have hlarge := hcut p hmem
    have hsmall := Nat.le_of_dvd (by decide : 0 < 4) hp4
    omega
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
    omega
  · intro a ha b hb he
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    change a / 4 = b / 4 at he
    omega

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
    · rw [Nat.mul_mod] at hm
      have ho := Nat.odd_iff.mp hr
      have hres : r % 4 = 1 ∨ r % 4 = 3 := by omega
      rcases hres with h | h <;> rw [h] at hm <;> omega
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
    obtain ⟨t, ht⟩ := hD d hd
    rw [Nat.add_mod, Nat.mul_mod, hk']
    omega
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

end PseudoPrime.AnalyticNumberTheory.AGP
