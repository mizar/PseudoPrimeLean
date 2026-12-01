/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.PrimorialSeedCount
public import PseudoPrime.AnalyticNumberTheory.AGP.UnconditionalNarrowThetaSupply

/-! # Finite seed and divisor margins from narrow theta supply -/

public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- Under narrow theta supply, the primorial margin (22.12) produces exactly s
large seed primes at scale X. Removing exceptional factors costs at most D in the
divisor-count exponent. Both the product and its totient are bounded by R^s. -/
theorem exact_seed_of_narrow_margin {J D Xθ z X s : ℕ} (hJ : 1 ≤ J)
    (hsupply : NarrowThetaSupply J D Xθ) (hz : 2 ≤ z) (hs : 0 < s) (hπ : D < Nat.primeCounting z)
    (hX : Xθ ≤ X) :
    let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
    let R := N * X ^ 3
    N ^ J ≤ X →
      ((s + Nat.primeCounting (60 * s) - 1 : ℕ) : ℝ) <
          ((2 ^ (Nat.primeCounting z - D) - 1 : ℕ) : ℝ) / (2 * Real.log R) →
        ∃ P : Finset ℕ,
          P.card = s ∧
            (∀ p ∈ P, p.Prime ∧ 60 * s < p ∧ p ≤ R) ∧
              let L := P.prod id
              Squarefree L ∧
                L.primeFactors = P ∧
                L ≤ R ^ s ∧
                L.totient ≤ R ^ s ∧
                ArithmeticFunction.carmichael L ≤ R ∧ (∑ p ∈ P, ((p : ℝ) - 1)⁻¹) ≤ 1 / 60 := by
  intro N R hNX hm
  have hN := NumberTheory.PrimeProducts.primeProductLE_pos z
  have hsq := (NumberTheory.PrimeProducts.primeProductLE_data z).1
  have htwo :=
    NumberTheory.PrimeProducts.primeProductLE_dvd_of_squarefree_le Nat.prime_two.squarefree hz
  have hXpos := (pow_pos hN J).trans_le hNX
  have hR : 1 < R := (Nat.le_of_dvd hN htwo).trans (Nat.le_mul_of_pos_right N (pow_pos hXpos 3))
  obtain ⟨E, hE, htheta⟩ :=
    primorial_seed_theta_of_modulus_supply N J D Xθ hN hsq hJ hsupply X hX hNX
  have hf := exceptionalFreePartForModulus_properties N E 1 hN.ne' hsq
  let A := (restrictedDivisors (exceptionalFreePartForModulus N E 1) N).filter (fun d ↦ 1 < d)
  have ha :=
    exceptional_free_nontrivial_card_lower N E D (Nat.primeCounting z - D) hN hsq hE
      (primorial_seed_source_count_of_prime_count_lower z D hπ).2
  have hc : 2 ^ (Nat.primeCounting z - D) - 1 ≤ A.card := Nat.sub_le_iff_le_add.mpr ha
  apply exact_seed_of_direct_theta hs A hN hXpos hR
  · intro d ho
    obtain ⟨hr, h₁⟩ := Finset.mem_filter.mp ho
    exact ⟨Nat.zero_lt_one.trans h₁, ((mem_restrictedDivisors hf.1.ne_zero).mp hr).1.trans hf.2.2.1⟩
  · intro d ho
    simpa only [Nat.mul_one] using htheta d ho
  · exact
      hm.trans_le
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc)
          (mul_nonneg (by norm_num only) (Real.log_pos (Nat.one_lt_cast.mpr hR)).le))

/-- At the second narrow-theta scale, retain the divisors of the exceptional-free
part of the seed, omitting L itself. The remaining proper labels satisfy the
modulus-four theta bound and lose at most one divisor beyond the exceptional loss. -/
theorem proper_divisors_of_narrow_supply {J D Xθ L Y s : ℕ} (hsupply : NarrowThetaSupply J D Xθ)
    (hY : Xθ ≤ Y) (hpow : (4 * L) ^ J ≤ Y) (hsq : Squarefree L) (hL4 : L.Coprime 4)
    (hs : L.primeFactors.card = s) :
    ∃ A : Finset ℕ,
      2 ^ (s - D) - 1 ≤ A.card ∧
        (∀ d ∈ A, 0 < d ∧ d ∣ L ∧ d < L) ∧
        ∀ d ∈ A,
          ∀ hd4 : d.Coprime 4,
            ((d * Y ^ 3 : ℕ) : ℝ) / (2 * ((d * 4).totient : ℝ)) ≤
              thetaInProgressionReal ((d * Y ^ 3 : ℕ) : ℝ) (d * 4)
                (progressionCoprimeResidue d 4 3 hd4) := by
  obtain ⟨E, hE, he, ht⟩ := hsupply Y hY
  let F := exceptionalFreePartForModulus L E 4
  have hf := exact_seed_exceptional_divisor_lower E 4 hsq hs
  have hL := Nat.pos_of_ne_zero hsq.ne_zero
  have hbase : 2 ^ (s - D) ≤ F.divisors.card :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_left hE s)).trans hf.2.2
  have hc : F.divisors.card - 1 ≤ (F.divisors.erase L).card := by
    by_cases h : L ∈ F.divisors
    · exact (Finset.card_erase_of_mem h).ge
    · rw [Finset.erase_eq_of_notMem h]
      exact Nat.sub_le _ _
  have hd {d : ℕ} (ho : d ∈ F.divisors.erase L) :=
    (Nat.mem_divisors.mp (Finset.mem_of_mem_erase ho)).1
  have hdiv {d : ℕ} (ho : d ∈ F.divisors.erase L) := (hd ho).trans hf.1
  refine ⟨F.divisors.erase L, (Nat.sub_le_sub_right hbase 1).trans hc, ?_, ?_⟩
  · intro d ho
    exact
      ⟨Nat.pos_of_dvd_of_pos (hdiv ho) hL, hdiv ho,
        lt_of_le_of_ne (Nat.le_of_dvd hL (hdiv ho)) (Finset.ne_of_mem_erase ho)⟩
  · intro d ho hd4
    have hp := Nat.pos_of_dvd_of_pos (hdiv ho) hL
    have hdm := Nat.mul_le_mul_right 4 (Nat.le_of_dvd hL (hdiv ho))
    rw [Nat.mul_comm L 4] at hdm
    exact
      ht 4 d _ (Or.inr rfl) hp hd4 (by omega) ((Nat.pow_le_pow_left hdm J).trans hpow)
        (progressionCoprimeResidue_spec d 4 3 hd4 (by decide)).2.2
        (exceptionalFreePartForModulus_divisors_avoid L E 4 hsq.ne_zero hsq (fun e hm ↦ (he e hm).1)
          (fun e hm ↦ (he e hm).2) hL4 d (hd ho))

/-- The two narrow-supply calls produce a seed and a compatible proper-divisor
family at the prescribed scales. The second exceptional set may depend on Y. -/
theorem seed_divisors_of_narrow_margins {J D Xθ z X Y s : ℕ} (hJ : 1 ≤ J)
    (hsupply : NarrowThetaSupply J D Xθ) (hz : 2 ≤ z) (hs : 0 < s) (hπ : D < Nat.primeCounting z)
    (hX : Xθ ≤ X) :
    let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
    let R := N * X ^ 3
    Xθ ≤ Y →
      (4 * R ^ s) ^ J ≤ Y →
      N ^ J ≤ X →
      ((s + Nat.primeCounting (60 * s) - 1 : ℕ) : ℝ) <
        ((2 ^ (Nat.primeCounting z - D) - 1 : ℕ) : ℝ) / (2 * Real.log R) →
      ∃ L : ℕ,
        2 < L ∧
          L.Coprime 4 ∧
          L.primeFactors.card = s ∧
          L ≤ R ^ s ∧
          L.totient ≤ R ^ s ∧
          3 ≤ ArithmeticFunction.carmichael L ∧
          ArithmeticFunction.carmichael L ≤ R ∧
          (∑ p ∈ L.primeFactors, ((p : ℝ) - 1)⁻¹) ≤ 1 / 60 ∧
          ∃ A : Finset ℕ,
            2 ^ (s - D) - 1 ≤ A.card ∧
              (∀ d ∈ A, 0 < d ∧ d ∣ L ∧ d < L) ∧
              ∀ d ∈ A,
                ∀ hd4 : d.Coprime 4,
                  ((d * Y ^ 3 : ℕ) : ℝ) / (2 * ((d * 4).totient : ℝ)) ≤
                    thetaInProgressionReal ((d * Y ^ 3 : ℕ) : ℝ) (d * 4)
                      (progressionCoprimeResidue d 4 3 hd4) := by
  intro N R hY hpow hNX hm
  obtain ⟨P, hc, hp, hsq, hf, hLR, hφ, hlam, hrec⟩ :=
    exact_seed_of_narrow_margin hJ hsupply hz hs hπ hX hNX hm
  let L := P.prod id
  have hL := Nat.pos_of_ne_zero hsq.ne_zero
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (hc ▸ hs)
  have hrL := Nat.dvd_of_mem_primeFactors (hf ▸ hr)
  have hrbig : 4 < r := by linarith only [(hp r hr).2.1, hs]
  have hLtwo := (by decide : 2 < 4).trans (hrbig.trans_le (Nat.le_of_dvd hL hrL))
  have hLd := ArithmeticFunction.carmichael_dvd hrL
  rw [ArithmeticFunction.carmichael_of_prime (hp r hr).1] at hLd
  have hLower :=
    (show 3 ≤ r - 1 by omega).trans
      (Nat.le_of_dvd
        (Nat.pos_of_dvd_of_pos (ArithmeticFunction.carmichael_dvd_totient _)
          (Nat.totient_pos.mpr hL))
        hLd)
  have hcop : L.Coprime 4 := by
    by_contra hn
    obtain ⟨q, hq, hqL, hq4⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hmem := Nat.mem_primeFactors.mpr ⟨hq, hqL, hsq.ne_zero⟩
    rw [hf] at hmem
    linarith only [(hp q hmem).2.1, hs, Nat.le_of_dvd (by decide : 0 < 4) hq4]
  have hcard : L.primeFactors.card = s := hf ▸ hc
  refine ⟨L, hLtwo, hcop, hcard, hLR, hφ, hLower, hlam, hf ▸ hrec, ?_⟩
  exact
    proper_divisors_of_narrow_supply hsupply hY
      ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hLR) J).trans hpow) hsq hcop hcard

end PseudoPrime.AnalyticNumberTheory.AGP
