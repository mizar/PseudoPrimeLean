/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.PrimeBases
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.NormNum

/-! # All proper prime powers in the direct FixedShort prefix -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Enumerate exponents 2 through 17 from the certified prime basis.
Discard entries beyond the direct prefix before summation. -/
private def powerList : List (ℕ × ℕ) :=
  AnalyticNumberTheory.JointChebyshev.basePrimes.toList.flatMap fun p ↦
    ((List.range 16).map fun k ↦ (k + 2, p)).filter (fun x ↦ decide (x.2 ^ x.1 < 179872))

/-- The proper powers through 179871, indexed by exponent and prime base.
Keeping the pair permits grouping repeated bases in the direct sum. -/
def directPowers : Finset (ℕ × ℕ) :=
  powerList.toFinset

private theorem power_iff (e p : ℕ) :
    (e, p) ∈ directPowers ↔ (p < 1001 ∧ p.Prime) ∧ (∃ k < 16, k + 2 = e) ∧ p ^ e < 179872 := by
  simp only [directPowers, List.mem_toFinset, powerList, List.mem_flatMap, List.mem_filter,
    List.mem_map, List.mem_range, Prod.mk.injEq, Array.mem_toList_iff, decide_eq_true_eq]
  rw [← AnalyticNumberTheory.JointChebyshev.baseHas_iff,
    AnalyticNumberTheory.JointChebyshev.baseHas, Array.contains_iff_mem]
  constructor
  · rintro ⟨q, hq, ⟨k, hk, he, rfl⟩, hu⟩
    exact ⟨hq, ⟨k, hk, he⟩, hu⟩
  · rintro ⟨hp, ⟨k, hk, he⟩, hu⟩
    exact ⟨p, hp, ⟨k, hk, he, rfl⟩, hu⟩

private theorem mem_direct_powers {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) (hb : p ^ e < 179872) :
    (e, p) ∈ directPowers := by
  have h₁ : e < 18 := by
    by_contra! h
    exact
      (by decide : ¬(2 ^ 18 < 179872))
        ((Nat.pow_le_pow_left hp.two_le 18).trans_lt ((Nat.pow_le_pow_right hp.pos h).trans_lt hb))
  have h₂ : p < 425 := by
    by_contra! h
    exact
      (by decide : ¬(425 ^ 2 < 179872))
        ((Nat.pow_le_pow_left h 2).trans_lt ((Nat.pow_le_pow_right hp.pos he).trans_lt hb))
  have hk : e - 2 < 16 := (Nat.sub_lt_iff_lt_add he).mpr h₁
  exact (power_iff e p).mpr ⟨⟨h₂.trans (by decide), hp⟩, ⟨e - 2, hk, Nat.sub_add_cancel he⟩, hb⟩

private theorem direct_power_spec {x : ℕ × ℕ} (hx : x ∈ directPowers) :
    2 ≤ x.1 ∧ x.2.Prime ∧ x.2 ^ x.1 < 179872 := by
  obtain ⟨⟨_, hp⟩, ⟨k, _, he⟩, hb⟩ := (power_iff x.1 x.2).mp hx
  exact ⟨he ▸ Nat.le_add_left 2 k, hp, hb⟩

/-- The proper-power table is injective under evaluation, since nontrivial
powers of primes identify both the prime and exponent. -/
theorem direct_power_inj {x y : ℕ × ℕ} (hx : x ∈ directPowers) (hy : y ∈ directPowers)
    (he : x.2 ^ x.1 = y.2 ^ y.1) : x = y := by
  obtain ⟨ex, px, _⟩ := direct_power_spec hx
  obtain ⟨ey, py, _⟩ := direct_power_spec hy
  obtain ⟨hp, hk⟩ :=
    px.pow_inj' py (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) ex))
      (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) ey)) he
  exact Prod.ext hk hp

/-- Every prime power in the direct prefix contributes exactly once.
Separate primes from proper powers and use uniqueness of prime bases
and positive exponents to reindex the second part, allowing signed weights. -/
theorem direct_power_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ∑ n ∈ Finset.range 179872 with IsPrimePow n, f n =
      (∑ p ∈ Finset.range 179872 with p.Prime, f p) + ∑ x ∈ directPowers, f (x.2 ^ x.1) := by
  generalize hs : Finset.range 179872 = s
  have hs' (n : ℕ) : n ∈ s ↔ n < 179872 := hs ▸ Finset.mem_range
  rw [← Finset.sum_filter_add_sum_filter_not _ Nat.Prime]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.isPrimePow⟩, h.2⟩⟩
  · symm
    refine
      Finset.sum_bij (fun x _ ↦ x.2 ^ x.1) ?_ (fun _ hx _ hy he ↦ direct_power_inj hx hy he) ?_
        (fun _ _ ↦ rfl)
    · intro x hx
      obtain ⟨he, hp, hb⟩ := direct_power_spec hx
      exact
        Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
              ⟨(hs' _).mpr hb,
                hp.isPrimePow.pow ((show 0 < x.1 from lt_of_lt_of_le (by decide : 0 < 2) he).ne')⟩,
            Nat.Prime.not_prime_pow he⟩
    · intro n hn
      obtain ⟨hn, hnp⟩ := Finset.mem_filter.mp hn
      obtain ⟨hb, hpow⟩ := Finset.mem_filter.mp hn
      obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
      have hne : e ≠ 1 := fun h ↦
        hnp
          (by
            rw [h, pow_one]; exact hp)
      exact ⟨(e, p), mem_direct_powers hp (lt_of_le_of_ne he (Ne.symm hne)) ((hs' _).mp hb), rfl⟩

/-- The checked list contains 132 distinct pairs. Its length gives
the number of proper powers by injectivity of evaluation. -/
theorem direct_power_count : directPowers.card = 132 := by
  have hn : powerList.Nodup := by decide +kernel
  rw [directPowers, List.toFinset_card_of_nodup hn]
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
