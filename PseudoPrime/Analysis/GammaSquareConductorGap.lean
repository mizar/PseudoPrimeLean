/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import PseudoPrime.Analysis.GammaConductorBudget

/-! # Divisibility and logarithmic gaps for square factors -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- If n=d*m^2 and d divides the primitive conductor f, a prime dividing n
but not f must divide m. Primality splits the product and removes the square
exponent. This places the omitted ambient primes in the square-part budget. -/
theorem gamma_square_only_prime_dvd_part {n d m f p : ℕ} (hn : n = d * m ^ 2) (hdf : d ∣ f)
    (hp : p.Prime) (hpn : p ∣ n) (hpf : ¬p ∣ f) : p ∣ m := by
  rw [hn] at hpn
  rcases hp.dvd_mul.mp hpn with hd | hm
  · exact False.elim (hpf (dvd_trans hd hdf))
  · exact hp.dvd_of_dvd_pow hm

/-- For n=d*m^2, positive d,m,f and f<=4d, twice the logarithmic weight
of any subset of square-part primes is at most log(4n)-log f. The square
factor gives twice log m, and monotonicity bounds log f by log(4d).
This is the arithmetic allowance for absorbing square-only local losses. -/
theorem gamma_square_part_log_gap_budget {n d m f : ℕ} (hn : n = d * m ^ 2) (hd : 0 < d)
    (hm : 0 < m) (hf : 0 < f) (hfd : f ≤ 4 * d) (S : Finset ℕ) (hS : S ⊆ m.primeFactors) :
    2 * (∑ p ∈ S, Real.log p) ≤ Real.log (4 * (n : ℝ)) - Real.log f := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hfR : (0 : ℝ) < f := by exact_mod_cast hf
  have hlog := Real.log_le_log hfR (by exact_mod_cast hfd : (f : ℝ) ≤ 4 * (d : ℝ))
  have hsum := gamma_conductor_subset_log_budget hm S hS
  have he : Real.log (4 * (n : ℝ)) = Real.log (4 * (d : ℝ)) + 2 * Real.log m := by
    rw [hn, Nat.cast_mul, Nat.cast_pow, ← mul_assoc,
      Real.log_mul (mul_ne_zero (by norm_num only : (4 : ℝ) ≠ 0) hdR.ne') (pow_ne_zero 2 hmR.ne'),
      Real.log_pow]
    norm_num only [Nat.cast_ofNat]
  linarith only [hlog, hsum, he]

/-- Primes dividing the ambient input but omitted by the primitive conductor
obey twice the logarithmic conductor-gap budget when n=d*m^2, d divides f
and f<=4d. Place those primes in the square part and apply the proved budget.
This discharges the arithmetic premise of the square-prime absorption step. -/
theorem gamma_square_only_prime_log_gap_budget {n d m f : ℕ} (hn : n = d * m ^ 2) (hd : 0 < d)
    (hm : 0 < m) (hf : 0 < f) (hdf : d ∣ f) (hfd : f ≤ 4 * d) (S : Finset ℕ)
    (hS : S ⊆ n.primeFactors) (homit : ∀ p ∈ S, ¬p ∣ f) :
    2 * (∑ p ∈ S, Real.log p) ≤ Real.log (4 * (n : ℝ)) - Real.log f := by
  have hpart : S ⊆ m.primeFactors := by
    intro p hp
    have hnprime := hS hp
    have hprime := Nat.prime_of_mem_primeFactors hnprime
    exact
      Nat.mem_primeFactors.mpr
        ⟨hprime,
          gamma_square_only_prime_dvd_part hn hdf hprime (Nat.dvd_of_mem_primeFactors hnprime)
            (homit p hp),
          hm.ne'⟩
  exact gamma_square_part_log_gap_budget hn hd hm hf hfd S hpart

/-- A character taking value minus one at a prime cannot have that prime
divide its modulus. Otherwise the character vanishes at the resulting nonunit.
This removes the omitted-prime premise from the actual square-loss interface. -/
theorem gamma_minus_one_prime_not_dvd_modulus {f p : ℕ} (χ : DirichletCharacter ℂ f) (hp : p.Prime)
    (hχ : χ p = -1) : ¬p ∣ f := by
  intro hpf
  have hnu : ¬IsUnit (p : ZMod f) := by
    simpa only [ZMod.isUnit_iff_coprime, Nat.Prime.coprime_iff_not_dvd hp, not_not] using hpf
  have hz := χ.map_nonunit hnu
  rw [hχ] at hz
  norm_num only at hz

end PseudoPrime.Analysis
