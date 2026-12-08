/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CompositeFactorPartition
public import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogPassData
public import PseudoPrime.PrimeTestBounds.MillerRabin.PrimePairLocalData
import PseudoPrime.NumberTheory.MarkedPrimeFactorLogMean
import PseudoPrime.NumberTheory.UnitPowerKernelProperness

/-! # Small local moduli for nonuniform squarefree triples -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A nonuniform squarefree triple fails either the uniform valuation test
or a predecessor divisibility condition at one prime factor. -/
theorem three_nonuniform_marked {n : ℕ} (hn : 1 < n) (ht : ThreeNonUKT n) :
    (∃ r ∈ n.primeFactors, ∃ s ∈ n.primeFactors, padicValNat 2 (s - 1) < padicValNat 2 (r - 1)) ∨
      ∃ r ∈ n.primeFactors, ¬r - 1 ∣ n - 1 := by
  by_contra h
  have hmem (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.ne_zero_of_lt hn⟩
  refine ht.2.2 ⟨ht.1, ht.2.1, ?_, ?_⟩
  · intro p hp hd
    by_contra hbad
    exact h (Or.inr ⟨p, hmem p hp hd, hbad⟩)
  · intro p q hp hq hpd hqd
    apply le_antisymm
    · exact Nat.le_of_not_gt (fun hv ↦ h (Or.inl ⟨p, hmem p hp hpd, q, hmem q hq hqd, hv⟩))
    · exact Nat.le_of_not_gt (fun hv ↦ h (Or.inl ⟨q, hmem q hq hqd, p, hmem p hp hpd, hv⟩))

/-- The larger predecessor valuation makes the local half-power kernel proper
and contains all the strong passing images at that factor. -/
private theorem marked_two_adic {n r s : ℕ} (hn : 1 < n) (ho : Odd n) (hr : r.Prime) (hs : s.Prime)
    (hrn : r ∣ n) (hsn : s ∣ n) (hv : padicValNat 2 (s - 1) < padicValNat 2 (r - 1)) :
    ProperPassSubgroup n r := by
  let : Fact r.Prime := ⟨hr⟩
  let : Fact s.Prime := ⟨hs⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  have hrOdd := hr.odd_of_ne_two (ho.ne_two_of_dvd_nat hrn)
  have hsOdd := hs.odd_of_ne_two (ho.ne_two_of_dvd_nat hsn)
  exact
    ⟨(powMonoidHom (r / 2) : (ZMod r)ˣ →* (ZMod r)ˣ).ker,
      PrimeTest.local_half_powerKernel_ne_top hrOdd, fun _ ha ↦
      PrimeTest.strongPass_mem_local_half_kernel_of_twoAdic_lt hn ho hrOdd hsOdd hrn hsn hv ha⟩

/-- A failing predecessor divisibility condition makes the ambient Fermat
kernel at the marked factor proper. -/
private theorem marked_non_korselt {n r : ℕ} (hn : 1 < n) (ho : Odd n) (hr : r.Prime) (hrn : r ∣ n)
    (hbad : ¬r - 1 ∣ n - 1) : ProperPassSubgroup n r := by
  let : Fact r.Prime := ⟨hr⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  exact
    ⟨(powMonoidHom (n - 1) : (ZMod r)ˣ →* (ZMod r)ˣ).ker,
      NumberTheory.local_prime_powerKernel_ne_top_of_not_dvd hbad, fun _ ha ↦
      PrimeTest.strongMR_local_primeKernel hn ho hrn ha⟩

/-- Choose the marked factor or a complementary pair by the weighted mean.
For a three-factor input the multiplier in that mean is four. -/
private theorem half_log_of_marked {n r : ℕ} (hn : 1 < n) (ho : Odd n)
    (hc : n.primeFactors.card = 3) (hr : r ∈ n.primeFactors) (hm : ProperPassSubgroup n r) :
    3 ∣ n ∨ HalfLogPassData n := by
  rcases NumberTheory.marked_prime_or_pair_log_mean (Nat.zero_lt_of_lt hn) hr hc.ge with hmean |
    ⟨p, q, hp, hq, _, hd, hmean⟩
  · rw [hc, Nat.cast_ofNat] at hmean
    exact
      Or.inr
        ⟨r, (Nat.prime_of_mem_primeFactors hr).pos, Nat.dvd_of_mem_primeFactors hr, by
          linarith only [hmean], hm⟩
  · rcases prime_pair_local_data hn ho hp hq hd with hthree | ⟨m, hpos, hdiv, hle, H, hH, hpass⟩
    · exact Or.inl hthree
    · rw [hc, Nat.cast_ofNat] at hmean
      have hlog := Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hle)
      exact Or.inr ⟨m, hpos, hdiv, by linarith only [hmean, hlog], H, hH, hpass⟩

/-- For an odd nonuniform squarefree triple, either three divides the input
or a proper passing subgroup is available below half its logarithm. -/
theorem three_nonuniform_half_log {n : ℕ} (hn : 1 < n) (ho : Odd n) (ht : ThreeNonUKT n) :
    3 ∣ n ∨ HalfLogPassData n := by
  rcases three_nonuniform_marked hn ht with ⟨r, hr, s, hs, hv⟩ | ⟨r, hr, hbad⟩
  · exact
      half_log_of_marked hn ho ht.2.1 hr
        (marked_two_adic hn ho (Nat.prime_of_mem_primeFactors hr) (Nat.prime_of_mem_primeFactors hs)
          (Nat.dvd_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hs) hv)
  · exact
      half_log_of_marked hn ho ht.2.1 hr
        (marked_non_korselt hn ho (Nat.prime_of_mem_primeFactors hr)
          (Nat.dvd_of_mem_primeFactors hr) hbad)

end PseudoPrime.PrimeTestBounds.MillerRabin
