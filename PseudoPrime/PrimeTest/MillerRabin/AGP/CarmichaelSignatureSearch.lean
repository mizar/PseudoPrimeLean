/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.LeastPassingCarmichael
public import PseudoPrime.PrimeTest.MillerRabin.Construction

/-! # Equal two-adic signatures in passing Carmichael numbers -/

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- The local order valuations agree by the product criterion for the strong test. -/
private theorem localSignatureVal_eq {n a p q : ℕ} (hc : Nat.IsCarmichael n)
    (ha : PrimeTest.strongMillerRabinWithBase n a = true) (hp : p ∈ n.primeFactorsList)
    (hq : q ∈ n.primeFactorsList) :
    padicValNat 2 (orderOf (a : ZMod p)) = padicValNat 2 (orderOf (a : ZMod q)) := by
  have hprod := Nat.prod_primeFactorsList (Nat.ne_of_gt (Nat.zero_lt_of_lt hc.two_lt))
  have hprimes (r : ℕ) (hr : r ∈ n.primeFactorsList) : r.Prime :=
    Nat.prime_of_mem_primeFactorsList hr
  have hpair : n.primeFactorsList.Pairwise Nat.Coprime :=
    hc.squarefree.nodup_primeFactorsList.imp_of_mem fun hr ht hne ↦
      (Nat.coprime_primes (hprimes _ hr) (hprimes _ ht)).mpr hne
  have hodd (r : ℕ) (hr : r ∈ n.primeFactorsList) : Odd r :=
    Odd.of_dvd_nat hc.odd ((Nat.mem_primeFactorsList'.mp hr).2.1)
  have hgt : 1 < n := (by decide : 1 < 2).trans hc.two_lt
  have H :=
    (PrimeTest.strongMR_factors_iff_fermat_signature n.primeFactorsList hpair hprimes hodd
          (by simpa only [hprod] using hgt) (by simpa only [hprod] using hc.odd)).mp
      (by simpa only [hprod] using ha)
  obtain ⟨t, _, ht⟩ := H.2
  exact (ht p hp).trans (ht q hq).symm

/-- At any two prime divisors of a passing Carmichael number, the executable
two-adic signatures for that base agree. Passing makes the base a unit at each factor. -/
public theorem carmichael_localSignature_eq {n a p q : ℕ} (hc : Nat.IsCarmichael n)
    (ha : PrimeTest.strongMillerRabinWithBase n a = true) (hp : p ∈ n.primeFactorsList)
    (hq : q ∈ n.primeFactorsList) :
    PrimeTest.localOrderSignature p a = PrimeTest.localOrderSignature q a := by
  have hp' := Nat.mem_primeFactorsList'.mp hp
  have hq' := Nat.mem_primeFactorsList'.mp hq
  have : Fact p.Prime := ⟨hp'.1⟩
  have : Fact q.Prime := ⟨hq'.1⟩
  have hgt : 1 < n := (by decide : 1 < 2).trans hc.two_lt
  have hu :=
    PrimeTest.strongMillerRabinPass_isUnit hgt hc.odd
      (PrimeTest.strongMillerRabinWithBase_eq_true_iff_pass.mp ha)
  have hcop := (ZMod.isUnit_iff_coprime a n).mp hu
  have hnonzero {r : ℕ} (hr : r.Prime) (hd : r ∣ n) : (a : ZMod r) ≠ 0 := by
    intro h
    exact
      (hr.coprime_iff_not_dvd.mp (hcop.coprime_dvd_right hd).symm)
        ((ZMod.natCast_eq_zero_iff a r).mp h)
  rw [PrimeTest.localOrderSignature_eq (Odd.of_dvd_nat hc.odd hp'.2.1) (hnonzero hp'.1 hp'.2.1),
    PrimeTest.localOrderSignature_eq (Odd.of_dvd_nat hc.odd hq'.2.1) (hnonzero hq'.1 hq'.2.1),
    localSignatureVal_eq hc ha hp hq]

/-- Search only prefixes whose primes agree with the first prime's
two-adic order signatures at every requested base. -/
public def carmichaelSignatureBranch (bases : List ℕ) (B p : ℕ) : List ℕ :=
  let signature := fun q ↦ bases.map (PrimeTest.localOrderSignature q)
  carmichaelSearchFilteredBranch (fun q ↦ signature q = signature p) B p

/-- A passing member of the restricted first-prime branch remains in its
signature-filtered branch, since passing forces the signatures of all
of its prime factors to agree. -/
public theorem mem_carmichaelSignatureBranch {B p n : ℕ} (bases : List ℕ)
    (hp : p ∈ Nat.primesLE B.sqrt) (hB : 2 ≤ B) (hn : n ∈ carmichaelSearchRestrictedBranch B p)
    (hpass : ∀ b ∈ bases, PrimeTest.strongMillerRabinWithBase n b = true) :
    n ∈ carmichaelSignatureBranch bases B p := by
  have hpp := Nat.prime_of_mem_primesLE hp
  have hn' := (restrictedBranch_eq B hpp.pos) ▸ hn
  have hc := carmichael_of_mem_search ((mem_carmichaelSearch_iff_branch hB).mpr ⟨p, hp, hn'⟩)
  have hn0 := (Nat.zero_lt_of_lt hc.two_lt).ne'
  have hpD := (carmichael_branch_dvd_cube hpp.pos hn').1
  have hpF := Nat.mem_primeFactorsList'.mpr ⟨hpp, hpD, hn0⟩
  apply mem_carmichaelSearchFilteredBranch _ hpp hn
  intro q hqp hqD
  apply List.map_congr_left
  intro b hb
  exact
    carmichael_localSignature_eq hc (hpass b hb) (Nat.mem_primeFactorsList'.mpr ⟨hqp, hqD, hn0⟩) hpF

/-- Transfer a bound on passing members of the signature-filtered search
to the branch check used by the global least-passing theorem. -/
public theorem checkCarmichaelBranch_of_signature {W : Finset ℕ} {B p : ℕ} (bases : List ℕ)
    (hp : p ∈ Nat.primesLE B.sqrt) (hB : 2 ≤ B) (hbases : ∀ b ∈ bases, b ∈ W)
    (h :
      ∀ n ∈ carmichaelSignatureBranch bases B p,
        W.sort.all (PrimeTest.strongMillerRabinWithBase n) = true → B ≤ n) :
    checkCarmichaelBranch W B p = true := by
  refine checkCarmichaelBranch_of_pass (W := W) (n := B) (p := p) ?_
  intro n hn hpass
  have hall (b : ℕ) (hb : b ∈ bases) : PrimeTest.strongMillerRabinWithBase n b = true := by
    apply List.all_eq_true.mp hpass b
    rw [Finset.mem_sort]
    exact hbases b hb
  have hmem : n ∈ carmichaelSignatureBranch bases B p :=
    mem_carmichaelSignatureBranch bases hp hB hn hall
  exact h n hmem hpass

end PseudoPrime.PrimeTest.MillerRabin.AGP
