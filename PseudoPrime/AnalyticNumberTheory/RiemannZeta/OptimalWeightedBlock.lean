/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBetaMean

/-! # Selberg weighted exponential sums on one dyadic block -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- On a dyadic interval with upper endpoint at least z/(d*2^i)
every index satisfies the strict lower inequality needed to truncate
the Selberg numerator at 2^(i+1)-1. -/
private theorem weight_index_lt {z d i m : ℕ} {U : ℝ} (hd : 0 < d)
    (hu : (z : ℝ) ≤ (d : ℝ) * U * 2 ^ i) (hm : U / 2 < (m : ℝ)) :
    (z : ℝ) < (d : ℝ) * m * 2 ^ (i + 1) := by
  apply hu.trans_lt
  rw [pow_succ]
  have ht : U < (m : ℝ) * 2 := (div_lt_iff₀ two_pos).mp hm
  linarith only [mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left ht (Nat.cast_pos.mpr hd : (0 : ℝ) < d))
      (pow_pos (two_pos : (0 : ℝ) < 2) i)]

/-- At fixed gcd l, absorb l into the common divisor for the
second variable and apply the weight estimate at the reduced index. -/
private theorem weight_pair_le {z d k l n : ℕ} {V : ℝ} (hz : 1 ≤ z) (hd : 0 < d)
    (hv : (z : ℝ) ≤ (d : ℝ) * V * 2 ^ k) (hn : V / 2 < (n : ℝ)) (hl : l ∣ n) :
    |windowWeight z (d * n)| ≤ weightScale z (d * l) k * sieveBeta (n / l) := by
  have he : d * l * (n / l) = d * n := by rw [mul_assoc, Nat.mul_div_cancel' hl]
  have ht := weight_index_lt hd hv hn
  have hh : (z : ℝ) < (↑(d * l) : ℝ) * ↑(n / l) * 2 ^ (k + 1) := by
    rw [← Nat.cast_mul, he, Nat.cast_mul]
    exact ht
  rw [← he]
  exact weight_dyadic_le hz hh

/-- The uniform cost for a single gcd in (E7). The common index d
is gr after Möbius inversion. The cost does not depend on D. -/
@[expose]
noncomputable def gcdBlockCost (z d i k l : ℕ) (U V A : ℝ) : ℝ :=
  let R := ratioScale V A l
  2.1 * weightScale z d i * weightScale z (d * l) k * (V / (l : ℝ) ^ 2) *
    (3.61 * Real.sqrt U / R + 6.8 * U * R)

/-- The actual Selberg weights satisfy (E7) for any fixed gcd
slice. Additional factors on m and on (j,n) may be arbitrary
complex numbers of norm at most one. -/
theorem weighted_gcd_block {t : Finset (ℕ × ℕ)} {D V U A : ℝ} {z d i k l : ℕ} (hz : 1 ≤ z)
    (hd : 0 < d) (hD : 0 < D) (hv : 0 < V) (hl : 0 < l) (hp : ∀ p ∈ t, RatioPair D V l p)
    (hu : 0 < U) (ha : U ^ 3 ≤ A) (hi : (z : ℝ) ≤ (d : ℝ) * U * 2 ^ i)
    (hk : (z : ℝ) ≤ (d : ℝ) * V * 2 ^ k) (a : ℕ → ℂ) (B : ℕ × ℕ → ℂ)
    (h₁ : ∀ m ∈ sieveDyadic U, ‖a m‖ ≤ |windowWeight z (d * m)|)
    (h₂ : ∀ p ∈ t, ‖B p‖ ≤ |windowWeight z (d * p.2)|) :
    ‖∑ m ∈ sieveDyadic U, a m * ∑ p ∈ t, B p * sievePhase 1 (A * p.1 / ((m : ℝ) * p.2))‖ / D ≤
      gcdBlockCost z d i k l U V A := by
  refine
    sieve_block_of_mean hD hv hl hp hu ha a B (weight_scale_nonneg hz d i)
      (weight_scale_nonneg hz (d * l) k) sieveBeta sieve_beta_mean ?_ ?_
  · exact fun m h ↦
      (h₁ m h).trans (weight_dyadic_le hz (weight_index_lt hd hi ((sieve_dyadic_mem hu).mp h).1))
  · intro p h
    obtain ⟨_, hn, he⟩ := hp p h
    have ht := Nat.gcd_dvd_right p.1 p.2
    rw [he] at ht
    exact (h₂ p h).trans (weight_pair_le hz hd hk hn.1 ht)

/-- Sum over all gcd values up to V to obtain the bound for the
whole weighted block (E6), still independent of D. The frequency
pairs need only lie in the prescribed dyadic rectangle. -/
theorem weighted_frequency_block {t : Finset (ℕ × ℕ)} {D V U A : ℝ} {z d i k : ℕ} (hz : 1 ≤ z)
    (hd : 0 < d) (hD : 0 < D) (hv : 0 < V) (hp : ∀ p ∈ t, p.1 ∈ sieveDyadic D ∧ p.2 ∈ sieveDyadic V)
    (hu : 0 < U) (ha : U ^ 3 ≤ A) (hi : (z : ℝ) ≤ (d : ℝ) * U * 2 ^ i)
    (hk : (z : ℝ) ≤ (d : ℝ) * V * 2 ^ k) (a : ℕ → ℂ) (B : ℕ × ℕ → ℂ)
    (h₁ : ∀ m ∈ sieveDyadic U, ‖a m‖ ≤ |windowWeight z (d * m)|)
    (h₂ : ∀ p ∈ t, ‖B p‖ ≤ |windowWeight z (d * p.2)|) :
    ‖∑ m ∈ sieveDyadic U, a m * ∑ p ∈ t, B p * sievePhase 1 (A * p.1 / ((m : ℝ) * p.2))‖ / D ≤
      ∑ l ∈ Finset.Ioc 0 ⌊V⌋₊, gcdBlockCost z d i k l U V A := by
  let g := fun p : ℕ × ℕ ↦ p.1.gcd p.2
  have hg : ∀ p ∈ t, g p ∈ Finset.Ioc 0 ⌊V⌋₊ := by
    intro p h
    have hn := (sieve_dyadic_mem hv).mp (hp p h).2
    have ht := Nat.cast_pos.mp ((half_pos hv).trans hn.1)
    exact
      Finset.mem_Ioc.mpr
        ⟨Nat.gcd_pos_of_pos_right _ ht, (Nat.gcd_le_right _ ht).trans (Nat.le_floor hn.2)⟩
  let f := fun (m : ℕ) (p : ℕ × ℕ) ↦ B p * sievePhase 1 (A * p.1 / ((m : ℝ) * p.2))
  have he :
    (∑ m ∈ sieveDyadic U, a m * ∑ p ∈ t, f m p) =
      ∑ l ∈ Finset.Ioc 0 ⌊V⌋₊, ∑ m ∈ sieveDyadic U, a m * ∑ p ∈ t with g p = l, f m p := by
    rw [Finset.sum_comm (s := Finset.Ioc 0 ⌊V⌋₊)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hg]
  rw [he]
  apply (div_le_div_of_nonneg_right (norm_sum_le _ _) hD.le).trans
  rw [Finset.sum_div]
  refine
    Finset.sum_le_sum fun l h ↦
      weighted_gcd_block hz hd hD hv (Finset.mem_Ioc.mp h).1 ?_ hu ha hi hk a B h₁
        (fun p hh ↦ h₂ p (Finset.mem_filter.mp hh).1)
  intro p hh
  obtain ⟨ht, heq⟩ := Finset.mem_filter.mp hh
  exact ⟨(sieve_dyadic_mem hD).mp (hp p ht).1, (sieve_dyadic_mem hv).mp (hp p ht).2, heq⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
