/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformKorseltFactors

/-! # Prime witnesses using the factors of a uniform Korselt triple -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Prove a proposition for an odd uniform Korselt triple by introducing its
three prime factors, their oddness, and the local instances for the factors. -/
public theorem uniform_with_factors {n : ℕ} {P : Prop} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n)
    (h :
      ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime]
        [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)],
        n = p * q * r → Odd p → Odd q → Odd r → P) :
    P := by
  obtain ⟨p, q, r, hp, hq, hr, _, _, hprod⟩ := uniformKorselt_ordered_factors hu
  have hpO := Odd.of_dvd_nat ho (show p ∣ n from ⟨q * r, hprod.trans (Nat.mul_assoc _ _ _)⟩)
  have hqO := Odd.of_dvd_nat ho (show q ∣ n from ⟨p * r, hprod.trans (by ac_rfl)⟩)
  have hrO := Odd.of_dvd_nat ho (show r ∣ n from ⟨p * q, hprod.trans (by ac_rfl)⟩)
  let : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt hn)⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let : Fact r.Prime := ⟨hr⟩
  let : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le (hpO.ne_two_of_dvd_nat dvd_rfl).symm⟩
  let : Fact (2 < q) := ⟨lt_of_le_of_ne hq.two_le (hqO.ne_two_of_dvd_nat dvd_rfl).symm⟩
  let : Fact (2 < r) := ⟨lt_of_le_of_ne hr.two_le (hrO.ne_two_of_dvd_nat dvd_rfl).symm⟩
  exact h hprod hpO hqO hrO

/-- Extract the three prime factors and their instances to prove existence
of a rejecting prime up to the given cutoff. -/
public theorem uniform_witness_from_factors {n : ℕ} {X : ℝ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n)
    (h :
      ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime]
        [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)],
        n = p * q * r → Odd p → Odd q → Odd r → HasRejectingPrime n X) :
    HasRejectingPrime n X :=
  uniform_with_factors hn ho hu h

end PseudoPrime.PrimeTestBounds.MillerRabin
