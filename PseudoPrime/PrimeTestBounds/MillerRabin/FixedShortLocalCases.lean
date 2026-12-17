/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortCarmichael
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLargeIndex
import PseudoPrime.PrimeTestBounds.MillerRabin.FiniteIndexStructure

/-! # Choosing the local comparison from the prime power kernel index -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem non_korselt {p m b : ℕ} [Fact p.Prime] {X : ℝ} (hn : 1 < p * m) (ho : Odd (p * m))
    (hm : 1 < m) (hd : ¬p - 1 ∣ p * m - 1) (hs : p ^ 3 ≤ (p * m) ^ 2)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hb : 0 < b)
    (h1 : SingleMassAbove b (Real.log (p * m : ℕ)) X)
    (h2 : FamilyMassAbove b (Real.log (p * m : ℕ)) X) : HasRejectingPrime (p * m) X := by
  let K := (powMonoidHom (p * m - 1) : (ZMod p)ˣ →* (ZMod p)ˣ).ker
  have hp := (Fact.out : p.Prime)
  have hpass (a : ℕ) (ha : PrimeTest.StrongMillerRabinPass (p * m) (a : ZMod (p * m))) :=
    PrimeTest.strongMR_local_primeKernel hn ho (dvd_mul_right p m) ha
  rcases le_or_gt K.index b with hi | hi
  · have he := PrimeTest.primeFactor_sq_le_powerKernel_index (p := p) hm
    exact
      h1.small_level hn ho (dvd_mul_right p m) hg hb (he.trans (Nat.mul_le_mul_right _ hi)) K
        (NumberTheory.local_prime_powerKernel_ne_top_of_not_dvd hd) hpass
  · exact h2.local_witness hn ho hg hp (dvd_mul_right p m) hs hb K hi hpass

/-- For an odd squarefree composite with no prime factor above n^(2/3),
the two numerical comparisons handle every nonuniform case. If Korselt
fails, use the index at a failing prime. Otherwise invoke the index-one
classification. The uniform witness is separate for the two bands. -/
theorem fixedShort_local_cases {n b : ℕ} {X : ℝ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hs : Squarefree n) (hsize : ∀ p : ℕ, p.Prime → p ∣ n → p ^ 3 ≤ n ^ 2)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hb : 0 < b)
    (h1 : SingleMassAbove b (Real.log n) X) (h2 : FamilyMassAbove b (Real.log n) X)
    (hu : UniformKorseltTriple n → HasRejectingPrime n X) : HasRejectingPrime n X := by
  by_cases he : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬p - 1 ∣ n - 1
  · obtain ⟨p, hp, hpn, hd⟩ := he
    have hq := hsize p hp hpn
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨m, rfl⟩ := hpn
    have hm0 := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hn)
    have hm1 : m ≠ 1 := fun h ↦
      hc
        (by
          rw [h, mul_one]; exact hp)
    exact non_korselt hn ho (lt_of_le_of_ne hm0 hm1.symm) hd hq hg hb h1 h2
  have hk (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) : p - 1 ∣ n - 1 :=
    Classical.byContradiction fun h ↦ he ⟨p, hp, hpn, h⟩
  have hn2 : 2 < n := lt_of_le_of_ne (Nat.succ_le_iff.mpr hn) (fun h ↦ hc (h ▸ Nat.prime_two))
  exact
    fixedShort_carmichael hn ho hc (Nat.isCarmichael_iff_korselt.mpr ⟨hn2, hc, hs, hk⟩) hg hb h1 hu

end PseudoPrime.PrimeTestBounds.MillerRabin
