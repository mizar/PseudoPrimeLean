/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.NumberTheory.TotientProductBounds

/-! # Totient ratios for AGP progression moduli -/

public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- A product of complements of weights in the unit interval is bounded below by
one minus their sum. The induction discards the nonnegative cross term. -/
private theorem one_sub_sum_le_prod {s : Finset ℕ} {f : ℕ → ℝ} (h₀ : ∀ p ∈ s, 0 ≤ f p)
    (h₁ : ∀ p ∈ s, f p ≤ 1) : 1 - (∑ p ∈ s, f p) ≤ ∏ p ∈ s, (1 - f p) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty, sub_zero, le_refl]
  | @insert p s hp ih =>
    have hps := Finset.mem_insert_self p s
    have hs₀ := fun q hq => h₀ q (Finset.mem_insert_of_mem hq)
    have hs₁ := fun q hq => h₁ q (Finset.mem_insert_of_mem hq)
    have hcross := mul_nonneg (h₀ p hps) (Finset.sum_nonneg hs₀)
    have hmul := mul_le_mul_of_nonneg_left (ih hs₀ hs₁) (sub_nonneg.mpr (h₁ p hps))
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    nlinarith only [hcross, hmul]

/-- For a positive seed, a positive divisor and a prime divisor of the seed,
the AGP modulus has totient ratio bounded by `2 / (1 - δ)` when the sum of
reciprocals of distinct seed primes is at most `δ < 1`. Remove the factor for
two from Euler's product and bound the remaining product by the reciprocal sum. -/
theorem progression_totient_ratio_le {L d r : ℕ} {δ : ℝ} (hL : 0 < L) (hd : 0 < d) (hdL : d ∣ L)
    (hr : r.Prime) (hrL : r ∣ L) (hsum : (∑ p ∈ L.primeFactors, (p : ℝ)⁻¹) ≤ δ) (hδ : δ < 1) :
    (d * r * 4 : ℕ) / (Nat.totient (d * r * 4) : ℝ) ≤ 2 / (1 - δ) := by
  let Q := d * r * 4
  let S := Q.primeFactors.erase 2
  have hQ : 0 < Q := Nat.mul_pos (Nat.mul_pos hd hr.pos) (by decide)
  have htwo : 2 ∈ Q.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_right (by decide : 2 ∣ 4) _, hQ.ne'⟩
  have hsub : S ⊆ L.primeFactors := by
    intro p hp
    obtain ⟨hp2, hpQ⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpp, hpdvd, _⟩ := Nat.mem_primeFactors.mp hpQ
    rcases hpp.dvd_mul.mp hpdvd with h | h
    · rcases hpp.dvd_mul.mp h with h | h
      · exact Nat.mem_primeFactors.mpr ⟨hpp, h.trans hdL, hL.ne'⟩
      · exact Nat.mem_primeFactors.mpr ⟨hpp, h.trans hrL, hL.ne'⟩
    · have h' : p ∣ 2 * 2 := h
      exact
        False.elim
          (hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp ((hpp.dvd_mul.mp h').elim id id)))
  have hn (p : ℕ) : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  have h₁ (p : ℕ) (hp : p ∈ S) : (p : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.mem_primeFactors.mp (hsub hp)).1.pos)
  have hs := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hn p)).trans hsum
  have hprod := one_sub_sum_le_prod (fun p _ => hn p) h₁
  have hsplit := Finset.mul_prod_erase Q.primeFactors (fun p : ℕ => 1 - (p : ℝ)⁻¹) htwo
  have hphi := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors Q)
  simp only [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv,
    Rat.cast_natCast] at hphi
  rw [← hsplit] at hphi
  norm_num only [Nat.cast_ofNat] at hphi
  have hQ₀ : 0 ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have hφ : 0 < (Nat.totient Q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hmul :=
    mul_le_mul_of_nonneg_left
      (show 1 - δ ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹) from (sub_le_sub_left hs 1).trans hprod) hQ₀
  change (Q : ℝ) / (Nat.totient Q : ℝ) ≤ _
  apply (div_le_div_iff₀ hφ (sub_pos.mpr hδ)).2
  change (Nat.totient Q : ℝ) = (Q : ℝ) * (1 / 2 * ∏ p ∈ S, (1 - (p : ℝ)⁻¹)) at hphi
  linarith only [hmul, hphi]

end PseudoPrime.AnalyticNumberTheory.AGP
