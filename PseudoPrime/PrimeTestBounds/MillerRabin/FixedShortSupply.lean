/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSmoothSigns
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLocalCases
import PseudoPrime.PrimeTestBounds.MillerRabin.LocalEvenWitness
import PseudoPrime.PrimeTest.MillerRabin.LocalFermatIndexSize

/-! # Excluding square divisors and large prime factors by smooth products -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At every modulus M from 8192 through n, some integer bound B at most
X supplies more than sqrt M / 2 positive products of primes at most B
through M/2. The square avoids rounding the real square root. -/
def SmoothSupply (n : ℕ) (X : ℝ) : Prop :=
  ∀ M : ℕ,
    8192 ≤ M →
      M ≤ n → ∃ B : ℕ, (B : ℝ) ≤ X ∧ M < (2 * (Nat.smoothNumbersUpTo (M / 2) (B + 1)).card) ^ 2

variable {n : ℕ} {X : ℝ}

/-- Every divisor in the range of the smooth count has a local Fermat
kernel of size greater than sqrt M. Multiply passing residues and use
both signs at the odd modulus M. -/
theorem SmoothSupply.kernel {M : ℕ} [NeZero M] (h : SmoothSupply n X) (hn : 1 < n) (ho : Odd n)
    (hM : 8192 ≤ M) (hd : M ∣ n)
    (ht : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (p : ZMod n)) :
    M < Nat.card (powMonoidHom (n - 1) : (ZMod M)ˣ →* (ZMod M)ˣ).ker ^ 2 := by
  obtain ⟨B, hb, hc⟩ := h M hM (Nat.le_of_dvd (Nat.zero_lt_of_lt hn) hd)
  let K := (powMonoidHom (n - 1) : (ZMod M)ˣ →* (ZMod M)ˣ).ker
  have hm :=
    neg_one_mem_of_local_pass hn ho hd K fun _ ha ↦
      PrimeTest.strongMR_local_divisorKernel hn ho hd ha
  have he :=
    smooth_twice_le_card (ho.of_dvd_nat hd) hm (B := B) fun p hp hl ↦
      PrimeTest.strongMR_local_divisorKernel hn ho hd (ht p hp ((Nat.cast_le.mpr hl).trans hb))
  exact hc.trans_le (Nat.pow_le_pow_left he 2)

private theorem square_kernel {p : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime) (hd : p ∣ n) :
    Nat.card (powMonoidHom (n - 1) : (ZMod (p ^ 2))ˣ →* (ZMod (p ^ 2))ˣ).ker ≤ p := by
  have he : ¬p ∣ n - 1 := by
    intro h
    have h1 := Nat.dvd_sub hd h
    rw [Nat.sub_sub_self hn.le] at h1
    exact hp.ne_one (Nat.dvd_one.mp h1)
  rw [NumberTheory.card_unitPowerKernel_prime_pow hp (ho.ne_two_of_dvd_nat hd) (by decide),
    show 2 - 1 = (1 : ℕ) from rfl, pow_one,
    Nat.Coprime.gcd_mul_left_cancel _ (hp.coprime_iff_not_dvd.mpr he)]
  exact (Nat.gcd_le_left _ (Nat.sub_pos_of_lt hp.one_lt)).trans (Nat.sub_le _ _)

/-- Under simultaneous passage and cutoff at least 96 every prime factor
exceeds 96. Its square lies in the range of the smooth count and would
give a local kernel larger than the prime itself, a contradiction. -/
theorem SmoothSupply.squarefree (h : SmoothSupply n X) (hn : 1 < n) (ho : Odd n) (hx : 96 ≤ X)
    (ht : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (p : ZMod n)) :
    Squarefree n := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hs
  rw [← pow_two] at hs
  have hd : p ∣ n := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hs
  have hl : 96 < p := by
    by_contra hle
    have hp96 : (p : ℝ) ≤ 96 := by exact_mod_cast le_of_not_gt hle
    exact PrimeTest.strongMillerRabinPass_not_of_prime_dvd hn ho hp hd (ht p hp (hp96.trans hx))
  let : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hm := (by decide : 8192 ≤ 96 ^ 2).trans (Nat.pow_le_pow_left hl.le 2)
  exact (not_lt_of_ge (Nat.pow_le_pow_left (square_kernel hn ho hp hd) 2)) (h.kernel hn ho hm hs ht)

private theorem large_level (hn : 1 < n) (hl : 24.5 ≤ Real.log n) : 8192 ^ 3 < n ^ 2 := by
  have he : Real.log ((2 : ℝ) ^ 39) < Real.log ((n : ℝ) ^ 2) := by
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9, hl]
  have hr :=
    (Real.log_lt_log_iff (by norm_num only)
          (pow_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)) 2)).mp
      he
  rw [show (8192 : ℕ) ^ 3 = 2 ^ 39 by decide]
  exact_mod_cast hr

private theorem prime_kernel {p m : ℕ} [Fact p.Prime] (hm : 1 < m) :
    Nat.card (powMonoidHom (p * m - 1) : (ZMod p)ˣ →* (ZMod p)ˣ).ker ≤ m := by
  have hp := (Fact.out : p.Prime)
  rw [IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime hp]
  exact (NumberTheory.gcd_predecessor_product_le_cofactor hp.pos hm).trans (Nat.sub_le _ _)

/-- A prime factor p at least n^(2/3) has cofactor at most sqrt p.
The local kernel has at most the cofactor's size, contradicting the
signed smooth count. This establishes the strict conductor budget. -/
theorem SmoothSupply.prime_cube (h : SmoothSupply n X) (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hl : 24.5 ≤ Real.log n)
    (ht : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (p : ZMod n)) (p : ℕ)
    (hp : p.Prime) (hd : p ∣ n) : p ^ 3 < n ^ 2 := by
  by_contra hle
  have hb := le_of_not_gt hle
  have hM : 8192 ≤ p := by
    by_contra hsmall
    exact
      (not_lt_of_ge (Nat.pow_le_pow_left (le_of_not_ge hsmall) 3)) ((large_level hn hl).trans_le hb)
  let : Fact p.Prime := ⟨hp⟩
  have hk := h.kernel hn ho hM hd ht
  obtain ⟨m, rfl⟩ := hd
  have hm0 := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hn)
  have hm : 1 < m :=
    lt_of_le_of_ne hm0
      (fun he ↦
        hc
          (by
            rw [← he, mul_one]; exact hp))
  rw [mul_pow, pow_succ p 2] at hb
  have hu := Nat.le_of_mul_le_mul_left hb (pow_pos hp.pos 2)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left (prime_kernel hm) 2).trans hu)) hk

end PseudoPrime.PrimeTestBounds.MillerRabin
