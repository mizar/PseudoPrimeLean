/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.NumberTheory.PrimeResidueCoverage

/-!
# Prime residue representatives below a positive input

An integer divisor gives a lower bound for the input. Comparing it with the
coverage cap yields a smaller prime in the input's residue class.
-/

namespace PseudoPrime.NumberTheory

/-- For a natural number `n` coprime to `m`, take a prime representative of its
unit class from the coverage certificate. The representative satisfies the same
integer cap `M` and the congruence in `Nat.ModEq` form. -/
public theorem BoundedPrimeResidueCoverage.exists_prime_modEq_le {m M n : ℕ}
    (h : BoundedPrimeResidueCoverage m M) (hc : n.Coprime m) :
    ∃ p : ℕ, p.Prime ∧ p ≡ n [MOD m] ∧ p ≤ M :=
  match h (ZMod.unitOfCoprime n hc) with
  | ⟨p, hp, he, hM⟩ =>
    ⟨p, hp, (ZMod.natCast_eq_natCast_iff p n m).mp (he.trans (ZMod.coe_unitOfCoprime n hc)), hM⟩

/-- A positive input `n` coprime to the covered modulus has a strictly smaller
prime representative if its divisor `D` exceeds the coverage cap. Divisibility
gives `D ≤ n`, which converts the uniform cap into a strict input bound. -/
public theorem BoundedPrimeResidueCoverage.exists_prime_lt_of_dvd {m M n D : ℕ}
    (h : BoundedPrimeResidueCoverage m M) (hc : n.Coprime m) (hn : 0 < n) (hd : D ∣ n)
    (hMD : M < D) : ∃ p : ℕ, p.Prime ∧ p ≡ n [MOD m] ∧ p < n :=
  match h.exists_prime_modEq_le hc with
  | ⟨p, hp, he, hM⟩ => ⟨p, hp, he, (hM.trans_lt hMD).trans_le (Nat.le_of_dvd hn hd)⟩

/-- A nonprime divisor `D` of a positive input gives a strict prime
representative bound even when coverage uses the cap `D` itself. The
representative is prime, so equality at `D` is excluded. -/
public theorem BoundedPrimeResidueCoverage.exists_prime_lt_of_nonprime_dvd {m M n D : ℕ}
    (h : BoundedPrimeResidueCoverage m M) (hc : n.Coprime m) (hn : 0 < n) (hd : D ∣ n) (hMD : M ≤ D)
    (hD : ¬D.Prime) : ∃ p : ℕ, p.Prime ∧ p ≡ n [MOD m] ∧ p < n :=
  match h.exists_prime_modEq_le hc with
  | ⟨p, hp, he, hM⟩ =>
    ⟨p, hp, he,
      (lt_of_le_of_ne (hM.trans hMD) fun hEq ↦ hD (hEq ▸ hp)).trans_le (Nat.le_of_dvd hn hd)⟩

/-- Coverage modulo `d ^ 2` gives a prime plus a positive multiple of that
square when the input is coprime to the modulus and its divisor exceeds the cap.
Apply the strict representative bound and convert the congruence to divisibility. -/
public theorem BoundedPrimeResidueCoverage.exists_prime_square_dvd_sub {d M n D : ℕ}
    (h : BoundedPrimeResidueCoverage (d ^ 2) M) (hc : n.Coprime (d ^ 2)) (hn : 0 < n) (hD : D ∣ n)
    (hMD : M < D) : ∃ p : ℕ, p.Prime ∧ 0 < n - p ∧ d ^ 2 ∣ n - p :=
  match h.exists_prime_lt_of_dvd hc hn hD hMD with
  | ⟨p, hp, hmod, hlt⟩ => ⟨p, hp, Nat.sub_pos_of_lt hlt, (Nat.modEq_iff_dvd' hlt.le).mp hmod⟩

end PseudoPrime.NumberTheory
