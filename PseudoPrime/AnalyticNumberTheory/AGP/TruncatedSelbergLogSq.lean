/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.AnalyticNumberTheory.AGP.CoarseProgressionSieve

import Mathlib.Analysis.Complex.ExponentialBounds
public import PseudoPrime.AnalyticNumberTheory.AGP.TruncatedSelbergPrimorial
import PseudoPrime.NumberTheory.ExcludedPrimeCountLower
import PseudoPrime.NumberTheory.TotientCardBounds

/-! # Logarithmic-square error in the coprime primorial Selberg sieve -/

public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- For a squarefree input, map each divisor to its distinct prime set.
The product of the primes recovers the divisor, so summing all prime subsets
gives the required upper bound. -/
private theorem divisor_sum_le_prime_prod {k : ℕ} (hsq : Squarefree k) :
    (∑ d ∈ k.divisors, (d : ℝ)) ≤ ∏ p ∈ k.primeFactors, ((p : ℝ) + 1) := by
  have hsqD (d : ℕ) (hd : d ∈ k.divisors) : Squarefree d :=
    hsq.squarefree_of_dvd (Nat.mem_divisors.mp hd).1
  have hprod (d : ℕ) (hd : d ∈ k.divisors) : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
    rw [← Nat.cast_prod]
    exact congrArg (fun n : ℕ ↦ (n : ℝ)) (Nat.prod_primeFactors_of_squarefree (hsqD d hd))
  have heq : (∏ p ∈ k.primeFactors, ((p : ℝ) + 1)) = ∏ p ∈ k.primeFactors, (1 + (p : ℝ)) :=
    Finset.prod_congr rfl (fun p _ ↦ add_comm (p : ℝ) 1)
  rw [heq, Finset.prod_one_add]
  refine Finset.sum_le_sum_of_injOn Nat.primeFactors ?_ ?_ ?_ ?_
  · intro d hd e he hde
    rw [← Nat.prod_primeFactors_of_squarefree (hsqD d hd), ←
      Nat.prod_primeFactors_of_squarefree (hsqD e he), hde]
  · intro d hd
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.mem_divisors.mp hn).1 hsq.ne_zero)
  · exact fun d hd ↦ (hprod d hd).ge
  · exact fun S _ _ ↦ Finset.prod_nonneg fun p _ ↦ Nat.cast_nonneg p

/-- For a squarefree integer, factor the product of `p + 1` into the integer
itself and the product of `1 + 1/p` over its prime factors. -/
private theorem prime_prod_add_one {k : ℕ} (hsq : Squarefree k) :
    (∏ p ∈ k.primeFactors, ((p : ℝ) + 1)) = (k : ℝ) * ∏ p ∈ k.primeFactors, (1 + (p : ℝ)⁻¹) := by
  have hk : (∏ p ∈ k.primeFactors, (p : ℝ)) = (k : ℝ) := by
    rw [← Nat.cast_prod]
    exact congrArg (fun n : ℕ ↦ (n : ℝ)) (Nat.prod_primeFactors_of_squarefree hsq)
  rw [← hk, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [mul_add, mul_one, mul_inv_cancel₀ hp₀]

/-- For positive squarefree `k`, the Selberg inner divisor ratio is bounded
by the square of one plus its number of distinct prime factors. Keep the
divisor sum in product form and then apply the totient ratio bound. -/
theorem selberg_inner_le_card_sq {k : ℕ} (hk : 0 < k) (hsq : Squarefree k) :
    (∑ d ∈ k.divisors, (d : ℝ) / Nat.totient k) ≤ (1 + (k.primeFactors.card : ℝ)) ^ 2 := by
  have hphi : (0 : ℝ) < Nat.totient k := Nat.cast_pos.mpr (Nat.totient_pos.mpr hk)
  have hratio := NumberTheory.TotientProductBounds.div_totient_le_one_add_card hk
  have hmul (h : ∀ p ∈ k.primeFactors, 0 ≤ 1 + (p : ℝ)⁻¹) :
    0 ≤ ∏ p ∈ k.primeFactors, (1 + (p : ℝ)⁻¹) := Finset.prod_nonneg h
  rw [← Finset.sum_div]
  calc
    _ ≤ (∏ p ∈ k.primeFactors, ((p : ℝ) + 1)) / Nat.totient k :=
      div_le_div_of_nonneg_right (divisor_sum_le_prime_prod hsq) hphi.le
    _ = ((k : ℝ) / Nat.totient k) * ∏ p ∈ k.primeFactors, (1 + (p : ℝ)⁻¹) := by
      rw [prime_prod_add_one hsq, mul_div_assoc, div_eq_mul_inv (∏ p ∈ k.primeFactors, _) _]
      ring
    _ ≤ (1 + (k.primeFactors.card : ℝ)) ^ 2 := by
      rw [pow_two]
      exact
        mul_le_mul hratio
          ((NumberTheory.TotientProductBounds.primeFactor_prod_one_add_inv_le_totient hk).trans
            hratio)
          (hmul fun p _ ↦ add_nonneg zero_le_one (inv_nonneg.mpr (Nat.cast_nonneg p)))
          (add_nonneg zero_le_one (Nat.cast_nonneg _))

/-- For a positive normalizer `G`, the coprime primorial divisor mass is
at most `z (1 + log z / log 2)^2 / G`. Sum the squared factor-count bound
over the positive squarefree indices through `z`. -/
theorem selbergMass_coprime_le_log_sq (z Q : ℕ) (G : ℝ) (_hz : 1 ≤ z) (hG : 0 < G) :
    selbergTruncatedOptimalWeightDivisorMass
        ((NumberTheory.PrimeProducts.primeSetLECoprime z Q).prod id) z G ≤
      (z : ℝ) * (1 + Real.log z / Real.log 2) ^ 2 / G := by
  let D := (Finset.range (z + 1)).filter (fun k : ℕ ↦ 0 < k ∧ Squarefree k ∧ Nat.Coprime k Q)
  let C := (1 + Real.log z / Real.log 2) ^ 2
  have hcard : D.card ≤ z := by
    have hsub : D ⊆ Finset.Ioc 0 z := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkr, hkpos, _, _⟩
      exact Finset.mem_Ioc.mpr ⟨hkpos, Nat.le_of_lt_succ (Finset.mem_range.mp hkr)⟩
    simpa only [Nat.card_Ioc, Nat.sub_zero] using Finset.card_le_card hsub
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num only)
  have hC : 0 ≤ C / G := div_nonneg (sq_nonneg _) hG.le
  rw [selbergDivisorMass_coprime_primorial_eq_sum]
  change (∑ k ∈ D, (∑ d ∈ k.divisors, (d : ℝ)) / ((Nat.totient k : ℝ) * G)) ≤ (z : ℝ) * C / G
  calc
    _ ≤ ∑ k ∈ D, C / G := by
      apply Finset.sum_le_sum
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkr, hkpos, hsq, _⟩
      have hkz : (k : ℝ) ≤ z := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hkr)
      have hlog := Real.log_le_log (Nat.cast_pos.mpr hkpos) hkz
      have hkcard :=
        (NumberTheory.primeFactors_card_le_log_div_log_two hkpos).trans
          (div_le_div_of_nonneg_right hlog hlog₂.le)
      have hsq_le :=
        pow_le_pow_left₀ (add_nonneg zero_le_one (Nat.cast_nonneg k.primeFactors.card))
          (add_le_add le_rfl hkcard) 2
      rw [← div_div, Finset.sum_div]
      exact div_le_div_of_nonneg_right ((selberg_inner_le_card_sq hkpos hsq).trans hsq_le) hG.le
    _ = (D.card : ℝ) * (C / G) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (z : ℝ) * (C / G) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hC
    _ = (z : ℝ) * C / G := (mul_div_assoc _ _ _).symm

/-- With the Selberg totient normalizer, convert the logarithmic-square
mass bound into the explicit ratio involving `φ(Q) log(z+1)`. -/
theorem selbergMass_coprime_le_full_totient_log_sq (z Q : ℕ) (hQ : 0 < Q) (hz : 1 ≤ z) :
    selbergTruncatedOptimalWeightDivisorMass
        ((NumberTheory.PrimeProducts.primeSetLECoprime z Q).prod id) z
        (selbergTruncatedTotientSum ((NumberTheory.PrimeProducts.primeSetLECoprime z Q).prod id)
          z) ≤
      (Q : ℝ) * z * (1 + Real.log z / Real.log 2) ^ 2 /
        ((Nat.totient Q : ℝ) * Real.log ((z + 1 : ℕ) : ℝ)) := by
  let G := selbergTruncatedTotientSum ((NumberTheory.PrimeProducts.primeSetLECoprime z Q).prod id) z
  have hQR : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hphi : (0 : ℝ) < Nat.totient Q := Nat.cast_pos.mpr (Nat.totient_pos.mpr hQ)
  have hlog : 0 < Real.log ((z + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast Nat.lt_succ_of_le hz)
  have hl := selbergTotient_coprime_ge_log z Q hQ
  have hlpos : (0 : ℝ) < (Nat.totient Q : ℝ) / Q * Real.log ((z + 1 : ℕ) : ℝ) :=
    mul_pos (div_pos hphi hQR) hlog
  refine (selbergMass_coprime_le_log_sq z Q G hz (hlpos.trans_le hl)).trans ?_
  calc
    _ ≤
        (z : ℝ) * (1 + Real.log z / Real.log 2) ^ 2 /
          ((Nat.totient Q : ℝ) / Q * Real.log ((z + 1 : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg z) (sq_nonneg _)) hlpos hl
    _ = _ := by
      simp only [Nat.cast_add, Nat.cast_one] at hlog ⊢
      field_simp (discharger :=
        first
        | exact hQR.ne'
        | exact hphi.ne'
        | exact hlog.ne')

/-- For positive modulus and cutoff, the usual progression main term and
small-prime term come with the squared logarithmic-square Selberg error.
Feed the improved nonnegative mass bound into the existing sieve wrapper. -/
theorem progressionPrimes_le_full_totient_log_sq {Y Q a z : ℕ} (hQ : 0 < Q) (hz : 1 ≤ z) :
    (primeCountInProgression Y Q a : ℝ) ≤
      ((Finset.range (z + 1)).filter Nat.Prime).card +
        ((progressionBoundingSieve Y Q a
                ((NumberTheory.PrimeProducts.primeSetLECoprime z Q).prod id)
                (NumberTheory.PrimeProducts.primeProductLECoprime_data z Q).1).totalMass *
            ((Q : ℝ) / ((Nat.totient Q : ℝ) * Real.log ((z + 1 : ℕ) : ℝ))) +
          ((Q : ℝ) * z * (1 + Real.log z / Real.log 2) ^ 2 /
              ((Nat.totient Q : ℝ) * Real.log ((z + 1 : ℕ) : ℝ))) ^
            2) := by
  have hm := selbergMass_coprime_le_full_totient_log_sq z Q hQ hz
  let P := (NumberTheory.PrimeProducts.primeSetLECoprime z Q).prod id
  have hG : 0 ≤ selbergTruncatedTotientSum P z := by
    have h := selbergTotient_coprime_ge_log z Q hQ
    have hlog : 0 ≤ Real.log ((z + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.le_succ_of_le hz)
    exact
      (mul_nonneg (div_nonneg (Nat.cast_nonneg (Nat.totient Q)) (Nat.cast_nonneg Q)) hlog).trans h
  have hb : 0 ≤ selbergTruncatedOptimalWeightDivisorMass P z (selbergTruncatedTotientSum P z) := by
    dsimp only [P]
    rw [selbergDivisorMass_coprime_primorial_eq_sum]
    exact
      Finset.sum_nonneg fun k _ ↦
        div_nonneg (Finset.sum_nonneg fun d _ ↦ Nat.cast_nonneg d)
          (mul_nonneg (Nat.cast_nonneg _) hG)
  exact
    (progressionPrimes_le_full_totient_log_mass (Y := Y) (a := a) hQ hz).trans
      (add_le_add le_rfl (add_le_add le_rfl (pow_le_pow_left₀ hb hm 2)))

/-- With the Selberg totient normalizer, convert the logarithmic-square
mass bound into the explicit ratio involving `φ(Q) log(z+1)`. -/
theorem selbergMass_coprime_le_totient_log_sq (z Q : ℕ) (hQ : 0 < Q) (hz : 1 ≤ z) :
    selbergTruncatedOptimalWeightDivisorMass
        ((NumberTheory.PrimeProducts.primeSetLECoprime z Q).prod id) z
        (selbergTruncatedTotientSum ((NumberTheory.PrimeProducts.primeSetLECoprime z Q).prod id)
          z) ≤
      2 * (Q : ℝ) * z * (1 + Real.log z / Real.log 2) ^ 2 /
        ((Nat.totient Q : ℝ) * Real.log ((z + 1 : ℕ) : ℝ)) := by
  let G := selbergTruncatedTotientSum ((NumberTheory.PrimeProducts.primeSetLECoprime z Q).prod id) z
  have hQR : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hphi : (0 : ℝ) < Nat.totient Q := Nat.cast_pos.mpr (Nat.totient_pos.mpr hQ)
  have hlog : 0 < Real.log ((z + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast Nat.lt_succ_of_le hz)
  have hl := selbergTotient_coprime_ge_totient_log z Q hQ hz
  have hlpos : (0 : ℝ) < (Nat.totient Q : ℝ) / Q * (Real.log ((z + 1 : ℕ) : ℝ) / 2) :=
    mul_pos (div_pos hphi hQR) (div_pos hlog (by norm_num only))
  refine (selbergMass_coprime_le_log_sq z Q G hz (hlpos.trans_le hl)).trans ?_
  calc
    _ ≤
        (z : ℝ) * (1 + Real.log z / Real.log 2) ^ 2 /
          ((Nat.totient Q : ℝ) / Q * (Real.log ((z + 1 : ℕ) : ℝ) / 2)) :=
      div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg z) (sq_nonneg _)) hlpos hl
    _ = _ := by
      simp only [Nat.cast_add, Nat.cast_one] at hlog ⊢
      field_simp (discharger :=
        first
        | exact hQR.ne'
        | exact hphi.ne'
        | exact hlog.ne')

/-- For positive modulus and cutoff, the usual progression main term and
small-prime term come with the squared logarithmic-square Selberg error.
Feed the improved nonnegative mass bound into the existing sieve wrapper. -/
theorem progressionPrimes_le_totient_log_sq {Y Q a z : ℕ} (hQ : 0 < Q) (hz : 1 ≤ z) :
    (primeCountInProgression Y Q a : ℝ) ≤
      ((Finset.range (z + 1)).filter Nat.Prime).card +
        ((progressionBoundingSieve Y Q a
                ((NumberTheory.PrimeProducts.primeSetLECoprime z Q).prod id)
                (NumberTheory.PrimeProducts.primeProductLECoprime_data z Q).1).totalMass *
            (2 * (Q : ℝ) / ((Nat.totient Q : ℝ) * Real.log ((z + 1 : ℕ) : ℝ))) +
          (2 * (Q : ℝ) * z * (1 + Real.log z / Real.log 2) ^ 2 /
              ((Nat.totient Q : ℝ) * Real.log ((z + 1 : ℕ) : ℝ))) ^
            2) := by
  have hm := selbergMass_coprime_le_totient_log_sq z Q hQ hz
  let P := (NumberTheory.PrimeProducts.primeSetLECoprime z Q).prod id
  have hG : 0 ≤ selbergTruncatedTotientSum P z := by
    have h := selbergTotient_coprime_ge_totient_log z Q hQ hz
    have hlog : 0 ≤ Real.log ((z + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.le_succ_of_le hz)
    exact
      (mul_nonneg (div_nonneg (Nat.cast_nonneg (Nat.totient Q)) (Nat.cast_nonneg Q))
            (div_nonneg hlog (by norm_num only))).trans
        h
  have hb : 0 ≤ selbergTruncatedOptimalWeightDivisorMass P z (selbergTruncatedTotientSum P z) := by
    dsimp only [P]
    rw [selbergDivisorMass_coprime_primorial_eq_sum]
    exact
      Finset.sum_nonneg fun k _ ↦
        div_nonneg (Finset.sum_nonneg fun d _ ↦ Nat.cast_nonneg d)
          (mul_nonneg (Nat.cast_nonneg _) hG)
  exact
    (progressionPrimes_le_totient_log_mass (Y := Y) (a := a) hQ hz).trans
      (add_le_add le_rfl (add_le_add le_rfl (pow_le_pow_left₀ hb hm 2)))

/-- On nonnegative logarithmic scales, the squared factor-count envelope
is bounded by the previous cubic envelope. The comparison is strict on
positive scales, because their difference after replacing `log 2` by
`2/3` is `L² (L+3/4)`. -/
theorem selberg_log_sq_le_cube {L : ℝ} (hL : 0 ≤ L) :
    (1 + L / Real.log 2) ^ 2 ≤ (1 + L) ^ 3 ∧ (0 < L → (1 + L / Real.log 2) ^ 2 < (1 + L) ^ 3) := by
  have h₂ := Real.log_two_gt_d9
  have hc : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith only [h₂]
  have hlog : 0 < Real.log 2 := by linarith only [hc]
  have hb :=
    mul_le_mul_of_nonneg_left hc
      (show (0 : ℝ) ≤ 3 / 2 * L by exact mul_nonneg (by norm_num only) hL)
  have hs : L / Real.log 2 ≤ 3 / 2 * L := (div_le_iff₀ hlog).2 (by nlinarith only [hb])
  have hsq :=
    pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg hL hlog.le)) (add_le_add le_rfl hs) 2
  have hpos : 0 < L + 3 / 4 := by linarith only [hL]
  refine ⟨hsq.trans ?_, fun hp ↦ hsq.trans_lt ?_⟩
  · nlinarith only [mul_nonneg (sq_nonneg L) hpos.le]
  · nlinarith only [mul_pos (sq_pos_of_pos hp) hpos]

/-- The full coprime normalizer and the logarithmic-square weight bound
give an explicit finite progression estimate. The progression mass is
bounded by `Y/Q+2`, leaving only the small-prime count to be estimated. -/
theorem progressionPrimes_le_full_selberg {Y Q a z : ℕ} (hQ : 0 < Q) (hz : 1 ≤ z) :
    let ρ := (Q : ℝ) / Q.totient
    let ℓ := Real.log ((z + 1 : ℕ) : ℝ)
    (primeCountInProgression Y Q a : ℝ) ≤
      (Nat.primeCounting z : ℝ) +
        (ρ * ((Y : ℝ) / Q + 2) / ℓ + (ρ * z * (1 + Real.log z / Real.log 2) ^ 2 / ℓ) ^ 2) := by
  dsimp only
  have hs := progressionPrimes_le_full_totient_log_sq (Y := Y) (a := a) hQ hz
  have hm :=
    coarseProgressionSieveMassBound (Y := Y) (a := a)
      (NumberTheory.PrimeProducts.primeProductLECoprime_data z Q).1 hQ
  have hℓ : 0 < Real.log ((z + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast Nat.lt_succ_of_le hz)
  have hφ : (0 : ℝ) < Q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hQ)
  have hpos : 0 ≤ (Q : ℝ) / ((Q.totient : ℝ) * Real.log ((z + 1 : ℕ) : ℝ)) :=
    div_nonneg (Nat.cast_nonneg _) (mul_nonneg hφ.le hℓ.le)
  have hsmall : ((Finset.range (z + 1)).filter Nat.Prime).card = Nat.primeCounting z := by
    rw [← Nat.primesLE_eq_filter_range, Nat.primesLE_card_eq_primeCounting]
  rw [hsmall] at hs
  refine
    hs.trans
      ((add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right hm hpos) le_rfl)).trans_eq ?_)
  field_simp (discharger :=
    first
    | exact hφ.ne'
    | exact hℓ.ne'
    | exact (Nat.cast_pos.mpr hQ : (0 : ℝ) < Q).ne')

end PseudoPrime.AnalyticNumberTheory.AGP
