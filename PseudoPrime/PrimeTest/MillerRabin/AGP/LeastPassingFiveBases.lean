/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import all PseudoPrime.PrimeTest.MillerRabin.AGP.CarmichaelConstruction
public import PseudoPrime.PrimeTest.MillerRabin.AGP.CarmichaelMinimum
import PseudoPrime.PrimeTest.MillerRabin.AGP.FiniteBaseExamples
import all PseudoPrime.PrimeTest.MillerRabin.AGP.CarmichaelSignatureSearch
import all PseudoPrime.PrimeTest.MillerRabin.Construction
import all PseudoPrime.PrimeTest.MillerRabin.Defs
import PseudoPrime.PrimeTest.MillerRabin.AGP.CarmichaelBranch31
import PseudoPrime.PrimeTest.MillerRabin.AGP.CarmichaelBranch151
import PseudoPrime.PrimeTest.MillerRabin.AGP.CarmichaelMiddleBranches
import PseudoPrime.PrimeTest.MillerRabin.AGP.CarmichaelHighBranches

/-! # Exact five-base Carmichael minimum -/

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- Scan one residue class for final factors satisfying the arithmetic completion conditions. -/
def arithmeticCompletions (B A M last : ℕ) : List ℕ :=
  if A.Coprime M then
    let r := carmichaelInverseResidue A M
    let lower := last / M
    let upper := B / A / M
    (((List.range' lower (upper + 1 - lower)).map fun i ↦ r + M * i).filter fun s ↦
          last < s && A * s ≤ B && decide (s - 1 ∣ A - 1)).map
      (A * ·)
  else []

/-- Every admissible final factor contributes its product to the arithmetic scan. -/
theorem mem_arithmeticCompletions {B A M last s : ℕ} (hA : 0 < A) (hM : 0 < M) (hs : last < s)
    (hb : A * s ≤ B) (hm : M ∣ A * s - 1) (hd : s - 1 ∣ A - 1) :
    A * s ∈ arithmeticCompletions B A M last := by
  have hprod : 0 < A * s := Nat.mul_pos hA ((Nat.zero_le last).trans_lt hs)
  have hmod := (Nat.modEq_of_dvd' (Nat.succ_le_of_lt hprod) hm).symm
  have hcop := Nat.coprime_of_mul_modEq_one s hmod
  have hres := (carmichael_completion_euclid hM hcop hA ((Nat.zero_le last).trans_lt hs)).mp hm
  have he : s % M = carmichaelInverseResidue A M :=
    (show s % M = carmichaelInverseResidue A M % M from hres).trans
      (Nat.mod_eq_of_lt (carmichaelInverseResidue_lt A hM))
  have hsb : s ≤ B / A := (Nat.le_div_iff_mul_le hA).mpr (by rwa [mul_comm])
  have hlow : last / M ≤ s / M := Nat.div_le_div_right hs.le
  have hupp : s / M ≤ B / A / M := Nat.div_le_div_right hsb
  unfold arithmeticCompletions
  rw [ite_eq_left hcop]
  apply List.mem_map.mpr
  refine ⟨s, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨s / M, ?_, he ▸ Nat.mod_add_div s M⟩, ?_⟩, rfl⟩
  · rw [List.mem_range'_1, Nat.add_sub_of_le (hlow.trans (hupp.trans (Nat.le_succ _)))]
    exact ⟨hlow, Nat.lt_succ_of_le hupp⟩
  · simp only [decide_eq_true hs, decide_eq_true hb, decide_eq_true hd, Bool.and_self]

/-- Enumerate arithmetic completions of increasing prefixes in a given supply.
The state records the product, predecessor lcm, largest factor and factor count. -/
def arithmeticPrefixSearch (D : List ℕ) (B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, A, M, last, count => if 2 ≤ count then arithmeticCompletions B A M last else []
  | fuel + 1, A, M, last, count =>
    (if 2 ≤ count then arithmeticCompletions B A M last else []) ++
      (D.filter fun q ↦
            last < q && A * q ^ 2 ≤ B && decide ((A * q).Coprime (M.lcm (q - 1)))).flatMap
        fun q ↦ arithmeticPrefixSearch D B fuel (A * q) (M.lcm (q - 1)) q (count + 1)

/-- An ordinary completion occurs in the arithmetic scan for its prefix. -/
private theorem mem_arithmeticCompletions_of_mem {P : Finset ℕ} {B n last : ℕ} (hlast : last ∈ P)
    (hP : ∀ x ∈ P, 1 < x) (hm : n ∈ carmichaelCompletions P B) :
    n ∈ arithmeticCompletions B (∏ x ∈ P, x) (P.lcm fun x ↦ x - 1) last := by
  have hA : 0 < ∏ x ∈ P, x := Finset.prod_pos fun x hx ↦ zero_lt_one.trans (hP x hx)
  have hM : 0 < P.lcm (fun x ↦ x - 1) :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun x hx ↦ Nat.sub_ne_zero_of_lt (hP x hx))
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨hD, hb, hlcm, hgt, _⟩ := Finset.mem_filter.mp hd
  exact
    mem_arithmeticCompletions hA hM (hgt last hlast) hb hlcm
      (Nat.mem_divisors.mp (pairedDivisors_eq _ ▸ hD)).1

/-- The arithmetic recursion covers any recorded prefix whose additional factors
are in the supplied list. Apply the completion lemma when the prefix is reached. -/
theorem mem_arithmeticPrefixSearch {C P T : Finset ℕ} {D : List ℕ} {B fuel last n : ℕ}
    (ht : T ∈ carmichaelPrefixes C B fuel P last) (hcard : 2 ≤ T.card)
    (hm : n ∈ carmichaelCompletions T B) (hT : ∀ x ∈ T, 1 < x) (hlast : last ∈ P)
    (hmax : ∀ x ∈ P, x ≤ last) (hD : ∀ x ∈ T, x ∉ P → x ∈ D) :
    n ∈ arithmeticPrefixSearch D B fuel (∏ x ∈ P, x) (P.lcm fun x ↦ x - 1) last P.card := by
  induction fuel generalizing C P last with
  | zero =>
    have he := List.mem_singleton.mp ht
    subst T
    rw [arithmeticPrefixSearch, ite_eq_left hcard]
    exact mem_arithmeticCompletions_of_mem hlast hT hm
  | succ fuel ih =>
    rw [arithmeticPrefixSearch]
    rcases List.mem_cons.mp ht with he | h
    · subst T
      rw [ite_eq_left hcard]
      exact List.mem_append_left _ (mem_arithmeticCompletions_of_mem hlast hT hm)
    · obtain ⟨q, hq, hnext⟩ := List.mem_flatMap.mp h
      rw [Finset.mem_sort] at hq
      obtain ⟨hqF, hcop⟩ := Finset.mem_filter.mp hq
      obtain ⟨_, hlt, hsize⟩ := Finset.mem_filter.mp hqF
      have hqP : q ∉ P := fun h ↦ not_lt_of_ge (hmax q h) hlt
      have hqT :=
        (carmichael_prefix_lower (fun _ _ ↦ Nat.zero_le _) (Nat.zero_le q) hnext).1
          (Finset.mem_insert_self q P)
      have hqD := hD q hqT hqP
      have hM : (insert q P).lcm (fun x ↦ x - 1) = (P.lcm fun x ↦ x - 1).lcm (q - 1) := by
        rw [Finset.lcm_insert, lcm_eq_nat_lcm, Nat.lcm_comm]
      have hA : (∏ x ∈ insert q P, x) = (∏ x ∈ P, x) * q := by rw [Finset.prod_insert hqP, mul_comm]
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨q, List.mem_filter.mpr ⟨hqD, ?_⟩, ?_⟩
      · rw [hM] at hcop
        simp only [decide_eq_true hlt, decide_eq_true hsize, decide_eq_true hcop, Bool.and_self]
      · have hh :=
          ih hnext (Finset.mem_insert_self q P)
            (fun x hx ↦
              (Finset.mem_insert.mp hx).elim (fun he ↦ he ▸ le_rfl)
                (fun hp ↦ (hmax x hp).trans hlt.le))
            (fun x hx hn ↦ hD x hx (fun hxP ↦ hn (Finset.mem_insert_of_mem hxP)))
        rwa [hA, hM, Finset.card_insert_of_notMem hqP] at hh

/-- A larger odd factor in the bounded interval belongs to its step-two enumeration. -/
private theorem memOddRangeAbove {a b x : ℕ} (hax : a < x) (hxb : x ≤ b) (ha : a % 2 = 1)
    (hx : x % 2 = 1) : x ∈ List.range' (a + 2) ((b - a) / 2) 2 := by
  have hmod : a ≡ x [MOD 2] := ha.trans hx.symm
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hax.le).mp hmod
  have hpos : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, mul_zero] at hk
    exact Nat.sub_ne_zero_of_lt hax hk
  have hkb : k ≤ (b - a) / 2 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr
      (by
        rw [mul_comm, ← hk]
        exact Nat.sub_le_sub_right hxb a)
  apply List.mem_range'.mpr
  refine ⟨k - 1, (Nat.sub_lt hpos (by decide)).trans_le hkb, ?_⟩
  calc
    x = a + 2 * k := by rw [← hk, Nat.add_sub_of_le hax.le]
    _ = a + 2 + 2 * (k - 1) := by
      rw [Nat.add_assoc, add_comm 2, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]

/-- Small odd trial divisors used before computing signatures. -/
private def trialFactors : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

/-- Reject a candidate if a listed number is a proper divisor. -/
private def survivesTrial (q : ℕ) : Bool :=
  trialFactors.all fun d ↦ q == d || !(q % d == 0)

/-- Prime candidates pass every trial divisor check. -/
private theorem survivesTrial_of_prime {q : ℕ} (hq : q.Prime) : survivesTrial q = true := by
  apply List.all_eq_true.mpr
  intro d hd
  by_cases he : q = d
  · rw [he, beq_self_eq_true, Bool.true_or]
  · have hne : d ≠ 1 :=
      of_decide_eq_true
        (List.all_eq_true.mp (by decide : trialFactors.all (fun d ↦ decide (d ≠ 1)) = true) d hd)
    have hn : q % d ≠ 0 := fun h ↦
      (hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h)).elim hne (fun hd ↦ he hd.symm)
    rw [Bool.eq_false_iff.mpr (fun h ↦ hn (beq_iff_eq.mp h)), Bool.not_false, Bool.or_true]

/-- Retain odd factors surviving trial division and matching the first-factor signature. -/
private def signatureSupplyRange (bases : List ℕ) (p start len : ℕ) : List ℕ :=
  let sig := bases.map fun b ↦ (b, PrimeTest.localOrderSignature p b)
  (List.range' start len 2).filter fun q ↦
    survivesTrial q && sig.all (fun (b, t) ↦ PrimeTest.localOrderSignature q b == t)

/-- Search each odd factor up to the square-root bound after the first factor is fixed. -/
private def signatureSupply (bases : List ℕ) (B p : ℕ) : List ℕ :=
  signatureSupplyRange bases p (p + 2) (((B / p).sqrt - p) / 2)

/-- Concatenate the supplies of adjacent intervals of odd factors. -/
private theorem signatureSupplyRange_append (bases : List ℕ) (p start m n : ℕ) :
    signatureSupplyRange bases p start (m + n) =
      signatureSupplyRange bases p start m ++ signatureSupplyRange bases p (start + 2 * m) n := by
  simp only [signatureSupplyRange, ← List.range'_append, List.filter_append]

/-- Enumerate products whose prefixes use the arithmetic signature supply. -/
private def arithmeticSignatureBranch (bases : List ℕ) (B p : ℕ) : List ℕ :=
  arithmeticPrefixSearch (signatureSupply bases B p) B (B.log2 - 1) p (p - 1) p 1

/-- Every member of the signature-filtered branch occurs in the arithmetic enumeration. -/
private theorem mem_arithmeticSignatureBranch {B p n : ℕ} (bases : List ℕ) (hpp : p.Prime)
    (hc : Nat.IsCarmichael n) (hpOdd : Odd p) (hn : n ∈ carmichaelSignatureBranch bases B p) :
    n ∈ arithmeticSignatureBranch bases B p := by
  let signature := fun q ↦ bases.map (PrimeTest.localOrderSignature q)
  let C := (Nat.primesLE (B / p).sqrt).filter fun q ↦ signature q = signature p
  obtain ⟨P, hP, hm⟩ := List.mem_flatMap.mp hn
  obtain ⟨ht, hcard⟩ := List.mem_filter.mp hP
  change P ∈ carmichaelPrefixes C B (B.log2 - 1) {p} p at ht
  rw [Finset.mem_sort, adaptiveCompletions_eq] at hm
  have hinit : ∀ x ∈ ({p} : Finset ℕ), p ≤ x := fun _ hx ↦ (Finset.mem_singleton.mp hx).ge
  obtain ⟨_, hmin⟩ := carmichael_prefix_lower hinit (le_refl p) ht
  have hcover := carmichael_prefixes_subset ht
  have hPgt (q : ℕ) (hq : q ∈ P) : 1 < q := by
    rcases Finset.mem_union.mp (hcover hq) with h | h
    · exact (Finset.mem_singleton.mp h).symm ▸ hpp.one_lt
    · exact (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp h).1).one_lt
  have hD (q : ℕ) (hq : q ∈ P) (hne : q ∉ ({p} : Finset ℕ)) : q ∈ signatureSupply bases B p := by
    have hqC := (Finset.mem_union.mp (hcover hq)).resolve_left hne
    obtain ⟨hqPrime, hsig⟩ := Finset.mem_filter.mp hqC
    have hlt : p < q := lt_of_le_of_ne (hmin q hq) (Finset.notMem_singleton.mp hne).symm
    have hqD : q ∣ n := by
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hm
      exact (Finset.dvd_prod_of_mem (fun a ↦ a) hq).trans (dvd_mul_right _ _)
    apply List.mem_filter.mpr
    refine
      ⟨memOddRangeAbove hlt (Nat.mem_primesLE.mp hqPrime).1 (Nat.odd_iff.mp hpOdd)
          (Nat.odd_iff.mp (Odd.of_dvd_nat hc.odd hqD)),
        ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨survivesTrial_of_prime (Nat.prime_of_mem_primesLE hqPrime), List.all_eq_true.mpr ?_⟩
    intro z hz
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
    exact beq_iff_eq.mpr ((List.map_inj_left.mp hsig) b hb)
  have harith :=
    mem_arithmeticPrefixSearch ht (of_decide_eq_true hcard) hm hPgt (Finset.mem_singleton_self p)
      (fun _ h ↦ (Finset.mem_singleton.mp h).le) hD
  simpa only [arithmeticSignatureBranch, Finset.prod_singleton, Finset.lcm_singleton, normalize_eq,
    Finset.card_singleton] using harith

/-- An empty passing-candidate list for the arithmetic signature search closes
the original first-prime branch for all five bases. -/
private theorem check_carmichael_arithmetic_branch {p : ℕ}
    (hp : p ∈ Nat.primesLE (Nat.sqrt 3215031751)) (ho : Odd p)
    (hcheck :
      ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 p).filter fun n ↦
          [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
        []) :
    checkCarmichaelBranch {6, 10, 15, 47, 83} 3215031751 p = true := by
  apply checkCarmichaelBranch_of_pass
  intro n hn hpass
  have hpp := Nat.prime_of_mem_primesLE hp
  have hn' := (restrictedBranch_eq _ hpp.pos) ▸ hn
  have hc :=
    carmichael_of_mem_search ((mem_carmichaelSearch_iff_branch (by decide)).mpr ⟨p, hp, hn'⟩)
  have hlist (b : ℕ) (hb : b ∈ ([6, 10, 15, 47, 83] : List ℕ)) :
    PrimeTest.strongMillerRabinWithBase n b = true := by
    apply List.all_eq_true.mp hpass b
    rw [Finset.mem_sort]
    simpa only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton] using hb
  have hsig := mem_carmichaelSignatureBranch [6, 10, 15, 47, 83] hp (by decide) hn hlist
  have ha := mem_arithmeticSignatureBranch [6, 10, 15, 47, 83] hpp hc ho hsig
  have hx :
    n ∈
      (arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 p).filter
        (fun m ↦ [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase m)) :=
    List.mem_filter.mpr ⟨ha, List.all_eq_true.mpr hlist⟩
  rw [hcheck] at hx
  exact (List.not_mem_nil hx).elim

/-- The small first primes whose branches are certified by the arithmetic search below. -/
private def lowFirstFactors : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 103, 107, 109,
    113, 127, 131, 137, 139, 149, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
    229, 233]

/-- The trial-divisor scan yields exactly the small first primes still requiring checks. -/
private theorem lowFirstFactors_eq :
    ((List.range 239).filter fun p ↦
        2 < p && p % 2 == 1 && survivesTrial p && [6, 10, 15, 47, 83].all (fun b ↦ !(b % p == 0)) &&
          !(p == 31 || p == 151)) =
      lowFirstFactors := by
  decide +kernel

/-- An eligible small first prime other than 31 and 151 occurs in the scan. -/
private theorem mem_lowFirstFactors {p : ℕ} (hp : p.Prime) (hpB : p < 239)
    (havoid : ∀ b ∈ ([6, 10, 15, 47, 83] : List ℕ), ¬p ∣ b) (h31 : p ≠ 31) (h151 : p ≠ 151) :
    p ∈ lowFirstFactors := by
  have hp2 : p ≠ 2 := fun he ↦
    havoid 6 List.mem_cons_self
      (by
        rw [he]; decide)
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have hex : [6, 10, 15, 47, 83].all (fun b ↦ !(b % p == 0)) = true := by
    apply List.all_eq_true.mpr
    intro b hb
    simp only [Bool.not_eq_true_eq_eq_false, beq_eq_false_iff_ne]
    exact fun h ↦ havoid b hb (Nat.dvd_of_mod_eq_zero h)
  rw [← lowFirstFactors_eq]
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr hpB, ?_⟩
  simp only [decide_eq_true (lt_of_le_of_ne hp.two_le hp2.symm), beq_iff_eq.mpr hodd,
    survivesTrial_of_prime hp, hex, beq_eq_false_iff_ne.mpr h31, beq_eq_false_iff_ne.mpr h151,
    Bool.false_or, Bool.not_false, Bool.and_self]

/-- Combine the verified branch ranges with certificates for the remaining small first primes. -/
private theorem leastPassingCarmichael_of_low_certificates
    (harith :
      ∀ p ∈ lowFirstFactors,
        ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 p).filter fun n ↦
            [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
          []) :
    leastPassingCarmichael {6, 10, 15, 47, 83} (by decide) = 3215031751 := by
  apply leastPassing_eq_of_pruned_checks _ _ six_ten_fifteen_witness.1
  · intro b hb
    apply PrimeTest.strongMillerRabinWithBase_eq_true_iff_pass.mp
    apply
      List.all_eq_true.mp
        (by decide +kernel :
          [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase 3215031751) = true)
    simpa only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton] using hb
  · intro p hp _ havoid
    by_cases hhigh : 1201 ≤ p
    · exact check_carmichael_high_branch hhigh hp
    by_cases hmid : 239 ≤ p
    · exact check_carmichael_middle_branch hmid (lt_of_not_ge hhigh) hp
    by_cases h31 : p = 31
    · subst p
      exact check_carmichael_branch_31
    by_cases h151 : p = 151
    · subst p
      exact check_carmichael_branch_151
    have hpp := Nat.prime_of_mem_primesLE hp
    have havoids (b : ℕ) (hb : b ∈ ([6, 10, 15, 47, 83] : List ℕ)) : ¬p ∣ b :=
      havoid b
        (by
          simpa only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
            Finset.mem_singleton] using hb)
    have hn2 : p ≠ 2 := fun he ↦
      havoids 6 List.mem_cons_self
        (by
          rw [he]; decide)
    exact
      check_carmichael_arithmetic_branch hp (hpp.odd_of_ne_two hn2)
        (harith p (mem_lowFirstFactors hpp (lt_of_not_ge hmid) havoids h31 h151))

/-- The signature supply for first factor 7 on this interval. -/
private theorem supply7_0 :
    signatureSupplyRange [6, 10, 15, 47, 83] 7 9 1000 = [59, 131, 659, 1019, 1447, 1663, 1811] := by
  decide +kernel

/-- The signature supply for first factor 7 on this interval. -/
private theorem supply7_1 :
    signatureSupplyRange [6, 10, 15, 47, 83] 7 2009 1000 =
      [2143, 2411, 3011, 3343, 3371, 3727] := by
  decide +kernel

/-- The signature supply for first factor 7 on this interval. -/
private theorem supply7_2 :
    signatureSupplyRange [6, 10, 15, 47, 83] 7 4009 1000 =
      [4211, 4327, 5171, 5407, 5503, 5527, 5647, 5743] := by
  decide +kernel

/-- The signature supply for first factor 7 on this interval. -/
private theorem supply7_3 :
    signatureSupplyRange [6, 10, 15, 47, 83] 7 6009 1000 = [6823, 6899, 7207, 7451] := by
  decide +kernel

/-- The signature supply for first factor 7 on this interval. -/
private theorem supply7_4 :
    signatureSupplyRange [6, 10, 15, 47, 83] 7 8009 1000 = [8167, 8863, 9371, 9463, 9967] := by
  decide +kernel

/-- The signature supply for first factor 7 on this interval. -/
private theorem supply7_5 :
    signatureSupplyRange [6, 10, 15, 47, 83] 7 10009 1000 =
      [10499, 10687, 10859, 10979, 11171, 11383, 11411, 11939] := by
  decide +kernel

/-- The signature supply for first factor 7 on this interval. -/
private theorem supply7_6 :
    signatureSupplyRange [6, 10, 15, 47, 83] 7 12009 1000 = [12487, 12491, 13619, 13807] := by
  decide +kernel

/-- The signature supply for first factor 7 on this interval. -/
private theorem supply7_7 :
    signatureSupplyRange [6, 10, 15, 47, 83] 7 14009 1000 = [14407, 14503, 15299, 15607] := by
  decide +kernel

/-- The signature supply for first factor 7 on this interval. -/
private theorem supply7_8 :
    signatureSupplyRange [6, 10, 15, 47, 83] 7 16009 1000 =
      [16063, 16139, 16451, 16927, 17167, 17291, 17939] := by
  decide +kernel

/-- The signature supply for first factor 7 on this interval. -/
private theorem supply7_9 :
    signatureSupplyRange [6, 10, 15, 47, 83] 7 18009 1000 =
      [18127, 18131, 18539, 19183, 19259, 19423, 19447, 19979] := by
  decide +kernel

/-- The signature supply for first factor 7 on this interval. -/
private theorem supply7_10 :
    signatureSupplyRange [6, 10, 15, 47, 83] 7 20009 712 = [20047, 20939, 21011] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 7. -/
private theorem supply7_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 7 =
      [59, 131, 659, 1019, 1447, 1663, 1811, 2143, 2411, 3011, 3343, 3371, 3727, 4211, 4327, 5171,
        5407, 5503, 5527, 5647, 5743, 6823, 6899, 7207, 7451, 8167, 8863, 9371, 9463, 9967, 10499,
        10687, 10859, 10979, 11171, 11383, 11411, 11939, 12487, 12491, 13619, 13807, 14407, 14503,
        15299, 15607, 16063, 16139, 16451, 16927, 17167, 17291, 17939, 18127, 18131, 18539, 19183,
        19259, 19423, 19447, 19979, 20047, 20939, 21011] := by
  unfold signatureSupply
  rw [show (((3215031751 / 7 : ℕ).sqrt - 7) / 2) = 10712 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 7 9 1000 9712, supply7_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 7 2009 1000 8712, supply7_1]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 7 4009 1000 7712, supply7_2]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 7 6009 1000 6712, supply7_3]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 7 8009 1000 5712, supply7_4]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 7 10009 1000 4712, supply7_5]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 7 12009 1000 3712, supply7_6]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 7 14009 1000 2712, supply7_7]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 7 16009 1000 1712, supply7_8]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 7 18009 1000 712, supply7_9]
  rw [supply7_10]
  rfl

/-- No arithmetic completion in the branch at 7 passes these five bases. -/
private theorem check7 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 7).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply7_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 11 on this interval. -/
private theorem supply11_0 :
    signatureSupplyRange [6, 10, 15, 47, 83] 11 13 1000 =
      [127, 419, 463, 607, 727, 1091, 1423, 1451, 1543, 1571, 1783, 1979] := by
  decide +kernel

/-- The signature supply for first factor 11 on this interval. -/
private theorem supply11_1 :
    signatureSupplyRange [6, 10, 15, 47, 83] 11 2013 1000 =
      [2383, 2531, 2767, 2887, 3607, 3659, 3779, 3847, 3851] := by
  decide +kernel

/-- The signature supply for first factor 11 on this interval. -/
private theorem supply11_2 :
    signatureSupplyRange [6, 10, 15, 47, 83] 11 4013 1000 =
      [4259, 4447, 5099, 5167, 5651, 6007] := by
  decide +kernel

/-- The signature supply for first factor 11 on this interval. -/
private theorem supply11_3 :
    signatureSupplyRange [6, 10, 15, 47, 83] 11 6013 1000 =
      [6367, 6491, 6703, 6967, 7331, 7499, 7687] := by
  decide +kernel

/-- The signature supply for first factor 11 on this interval. -/
private theorem supply11_4 :
    signatureSupplyRange [6, 10, 15, 47, 83] 11 8013 1000 =
      [8171, 8287, 8527, 8819, 9059, 9419, 9491, 9539] := by
  decide +kernel

/-- The signature supply for first factor 11 on this interval. -/
private theorem supply11_5 :
    signatureSupplyRange [6, 10, 15, 47, 83] 11 10013 1000 =
      [10091, 10303, 10567, 10903, 11503, 11743, 11863, 12011] := by
  decide +kernel

/-- The signature supply for first factor 11 on this interval. -/
private theorem supply11_6 :
    signatureSupplyRange [6, 10, 15, 47, 83] 11 12013 1000 =
      [12343, 12611, 12703, 12823, 13183, 13331, 13567, 13687, 13859, 13931] := by
  decide +kernel

/-- The signature supply for first factor 11 on this interval. -/
private theorem supply11_7 :
    signatureSupplyRange [6, 10, 15, 47, 83] 11 14013 1000 =
      [14143, 14887, 15131, 15727, 15731] := by
  decide +kernel

/-- The signature supply for first factor 11 on this interval. -/
private theorem supply11_8 :
    signatureSupplyRange [6, 10, 15, 47, 83] 11 16013 542 = [16087, 16183] := by decide +kernel

/-- The complete arithmetic signature supply for the branch at 11. -/
private theorem supply11_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 11 =
      [127, 419, 463, 607, 727, 1091, 1423, 1451, 1543, 1571, 1783, 1979, 2383, 2531, 2767, 2887,
        3607, 3659, 3779, 3847, 3851, 4259, 4447, 5099, 5167, 5651, 6007, 6367, 6491, 6703, 6967,
        7331, 7499, 7687, 8171, 8287, 8527, 8819, 9059, 9419, 9491, 9539, 10091, 10303, 10567,
        10903, 11503, 11743, 11863, 12011, 12343, 12611, 12703, 12823, 13183, 13331, 13567, 13687,
        13859, 13931, 14143, 14887, 15131, 15727, 15731, 16087, 16183] := by
  unfold signatureSupply
  rw [show (((3215031751 / 11 : ℕ).sqrt - 11) / 2) = 8542 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 11 13 1000 7542, supply11_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 11 2013 1000 6542, supply11_1]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 11 4013 1000 5542, supply11_2]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 11 6013 1000 4542, supply11_3]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 11 8013 1000 3542, supply11_4]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 11 10013 1000 2542, supply11_5]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 11 12013 1000 1542, supply11_6]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 11 14013 1000 542, supply11_7]
  rw [supply11_8]
  rfl

/-- No arithmetic completion in the branch at 11 passes these five bases. -/
private theorem check11 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 11).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply11_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 13 on this interval. -/
private theorem supply13_0 : signatureSupplyRange [6, 10, 15, 47, 83] 13 15 1000 = [877, 1453] := by
  decide +kernel

/-- The signature supply for first factor 13 on this interval. -/
private theorem supply13_1 : signatureSupplyRange [6, 10, 15, 47, 83] 13 2015 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 13 on this interval. -/
private theorem supply13_2 :
    signatureSupplyRange [6, 10, 15, 47, 83] 13 4015 1000 = [4597, 4813, 5557] := by decide +kernel

/-- The signature supply for first factor 13 on this interval. -/
private theorem supply13_3 :
    signatureSupplyRange [6, 10, 15, 47, 83] 13 6015 1000 = [6397, 6637, 7369] := by decide +kernel

/-- The signature supply for first factor 13 on this interval. -/
private theorem supply13_4 : signatureSupplyRange [6, 10, 15, 47, 83] 13 8015 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 13 on this interval. -/
private theorem supply13_5 :
    signatureSupplyRange [6, 10, 15, 47, 83] 13 10015 1000 = [10477, 10597] := by decide +kernel

/-- The signature supply for first factor 13 on this interval. -/
private theorem supply13_6 :
    signatureSupplyRange [6, 10, 15, 47, 83] 13 12015 1000 = [12157, 12757] := by decide +kernel

/-- The signature supply for first factor 13 on this interval. -/
private theorem supply13_7 : signatureSupplyRange [6, 10, 15, 47, 83] 13 14015 856 = [15493] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 13. -/
private theorem supply13_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 13 =
      [877, 1453, 4597, 4813, 5557, 6397, 6637, 7369, 10477, 10597, 12157, 12757, 15493] := by
  unfold signatureSupply
  rw [show (((3215031751 / 13 : ℕ).sqrt - 13) / 2) = 7856 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 13 15 1000 6856, supply13_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 13 2015 1000 5856, supply13_1]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 13 4015 1000 4856, supply13_2]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 13 6015 1000 3856, supply13_3]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 13 8015 1000 2856, supply13_4]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 13 10015 1000 1856, supply13_5]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 13 12015 1000 856, supply13_6]
  rw [supply13_7]
  rfl

/-- No arithmetic completion in the branch at 13 passes these five bases. -/
private theorem check13 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 13).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply13_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 17 on this interval. -/
private theorem supply17_0 : signatureSupplyRange [6, 10, 15, 47, 83] 17 19 1000 = [977] := by
  decide +kernel

/-- The signature supply for first factor 17 on this interval. -/
private theorem supply17_1 : signatureSupplyRange [6, 10, 15, 47, 83] 17 2019 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 17 on this interval. -/
private theorem supply17_2 : signatureSupplyRange [6, 10, 15, 47, 83] 17 4019 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 17 on this interval. -/
private theorem supply17_3 : signatureSupplyRange [6, 10, 15, 47, 83] 17 6019 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 17 on this interval. -/
private theorem supply17_4 : signatureSupplyRange [6, 10, 15, 47, 83] 17 8019 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 17 on this interval. -/
private theorem supply17_5 : signatureSupplyRange [6, 10, 15, 47, 83] 17 10019 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 17 on this interval. -/
private theorem supply17_6 : signatureSupplyRange [6, 10, 15, 47, 83] 17 12019 867 = [] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 17. -/
private theorem supply17_eq : signatureSupply [6, 10, 15, 47, 83] 3215031751 17 = [977] := by
  unfold signatureSupply
  rw [show (((3215031751 / 17 : ℕ).sqrt - 17) / 2) = 6867 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 17 19 1000 5867, supply17_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 17 2019 1000 4867, supply17_1]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 17 4019 1000 3867, supply17_2]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 17 6019 1000 2867, supply17_3]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 17 8019 1000 1867, supply17_4]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 17 10019 1000 867, supply17_5]
  rw [supply17_6]
  rfl

/-- No arithmetic completion in the branch at 17 passes these five bases. -/
private theorem check17 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 17).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply17_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 19 on this interval. -/
private theorem supply19_0 :
    signatureSupplyRange [6, 10, 15, 47, 83] 19 21 1000 =
      [139, 211, 503, 743, 887, 1103, 1291, 1487] := by
  decide +kernel

/-- The signature supply for first factor 19 on this interval. -/
private theorem supply19_1 :
    signatureSupplyRange [6, 10, 15, 47, 83] 19 2021 1000 = [2543, 2927, 2971, 3023, 3571] := by
  decide +kernel

/-- The signature supply for first factor 19 on this interval. -/
private theorem supply19_2 :
    signatureSupplyRange [6, 10, 15, 47, 83] 19 4021 1000 =
      [4099, 4127, 5059, 5087, 5303, 5659, 5779, 5807, 5927] := by
  decide +kernel

/-- The signature supply for first factor 19 on this interval. -/
private theorem supply19_3 :
    signatureSupplyRange [6, 10, 15, 47, 83] 19 6021 1000 =
      [6047, 6571, 6619, 7127, 7459, 7607, 7727] := by
  decide +kernel

/-- The signature supply for first factor 19 on this interval. -/
private theorem supply19_4 :
    signatureSupplyRange [6, 10, 15, 47, 83] 19 8021 1000 = [8059, 9619, 9767, 10007] := by
  decide +kernel

/-- The signature supply for first factor 19 on this interval. -/
private theorem supply19_5 :
    signatureSupplyRange [6, 10, 15, 47, 83] 19 10021 1000 =
      [10099, 10103, 10463, 10939, 11447, 11779, 11783, 11971] := by
  decide +kernel

/-- The signature supply for first factor 19 on this interval. -/
private theorem supply19_6 :
    signatureSupplyRange [6, 10, 15, 47, 83] 19 12021 494 = [12263, 12983] := by decide +kernel

/-- The complete arithmetic signature supply for the branch at 19. -/
private theorem supply19_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 19 =
      [139, 211, 503, 743, 887, 1103, 1291, 1487, 2543, 2927, 2971, 3023, 3571, 4099, 4127, 5059,
        5087, 5303, 5659, 5779, 5807, 5927, 6047, 6571, 6619, 7127, 7459, 7607, 7727, 8059, 9619,
        9767, 10007, 10099, 10103, 10463, 10939, 11447, 11779, 11783, 11971, 12263, 12983] := by
  unfold signatureSupply
  rw [show (((3215031751 / 19 : ℕ).sqrt - 19) / 2) = 6494 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 19 21 1000 5494, supply19_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 19 2021 1000 4494, supply19_1]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 19 4021 1000 3494, supply19_2]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 19 6021 1000 2494, supply19_3]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 19 8021 1000 1494, supply19_4]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 19 10021 1000 494, supply19_5]
  rw [supply19_6]
  rfl

/-- No arithmetic completion in the branch at 19 passes these five bases. -/
private theorem check19 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 19).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply19_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 23 on this interval. -/
private theorem supply23_0 :
    signatureSupplyRange [6, 10, 15, 47, 83] 23 25 1000 = [167, 499, 691, 859, 983, 1171] := by
  decide +kernel

/-- The signature supply for first factor 23 on this interval. -/
private theorem supply23_1 :
    signatureSupplyRange [6, 10, 15, 47, 83] 23 2025 1000 =
      [2087, 2207, 2423, 2663, 2731, 2851, 3019, 3331, 3407, 3739, 3931] := by
  decide +kernel

/-- The signature supply for first factor 23 on this interval. -/
private theorem supply23_2 :
    signatureSupplyRange [6, 10, 15, 47, 83] 23 4025 1000 = [4339, 4463, 4651, 5011, 5851] := by
  decide +kernel

/-- The signature supply for first factor 23 on this interval. -/
private theorem supply23_3 :
    signatureSupplyRange [6, 10, 15, 47, 83] 23 6025 1000 = [6143, 7699] := by decide +kernel

/-- The signature supply for first factor 23 on this interval. -/
private theorem supply23_4 :
    signatureSupplyRange [6, 10, 15, 47, 83] 23 8025 1000 =
      [8423, 8663, 8783, 8971, 9091, 9623, 9739, 9811] := by
  decide +kernel

/-- The signature supply for first factor 23 on this interval. -/
private theorem supply23_5 :
    signatureSupplyRange [6, 10, 15, 47, 83] 23 10025 900 =
      [10651, 11131, 11299, 11491, 11807] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 23. -/
private theorem supply23_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 23 =
      [167, 499, 691, 859, 983, 1171, 2087, 2207, 2423, 2663, 2731, 2851, 3019, 3331, 3407, 3739,
        3931, 4339, 4463, 4651, 5011, 5851, 6143, 7699, 8423, 8663, 8783, 8971, 9091, 9623, 9739,
        9811, 10651, 11131, 11299, 11491, 11807] := by
  unfold signatureSupply
  rw [show (((3215031751 / 23 : ℕ).sqrt - 23) / 2) = 5900 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 23 25 1000 4900, supply23_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 23 2025 1000 3900, supply23_1]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 23 4025 1000 2900, supply23_2]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 23 6025 1000 1900, supply23_3]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 23 8025 1000 900, supply23_4]
  rw [supply23_5]
  rfl

/-- No arithmetic completion in the branch at 23 passes these five bases. -/
private theorem check23 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 23).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply23_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 29 on this interval. -/
private theorem supply29_0 : signatureSupplyRange [6, 10, 15, 47, 83] 29 31 1000 = [701] := by
  decide +kernel

/-- The signature supply for first factor 29 on this interval. -/
private theorem supply29_1 : signatureSupplyRange [6, 10, 15, 47, 83] 29 2031 1000 = [2549] := by
  decide +kernel

/-- The signature supply for first factor 29 on this interval. -/
private theorem supply29_2 : signatureSupplyRange [6, 10, 15, 47, 83] 29 4031 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 29 on this interval. -/
private theorem supply29_3 : signatureSupplyRange [6, 10, 15, 47, 83] 29 6031 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 29 on this interval. -/
private theorem supply29_4 : signatureSupplyRange [6, 10, 15, 47, 83] 29 8031 1000 = [8741] := by
  decide +kernel

/-- The signature supply for first factor 29 on this interval. -/
private theorem supply29_5 : signatureSupplyRange [6, 10, 15, 47, 83] 29 10031 250 = [] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 29. -/
private theorem supply29_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 29 = [701, 2549, 8741] := by
  unfold signatureSupply
  rw [show (((3215031751 / 29 : ℕ).sqrt - 29) / 2) = 5250 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 29 31 1000 4250, supply29_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 29 2031 1000 3250, supply29_1]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 29 4031 1000 2250, supply29_2]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 29 6031 1000 1250, supply29_3]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 29 8031 1000 250, supply29_4]
  rw [supply29_5]
  rfl

/-- No arithmetic completion in the branch at 29 passes these five bases. -/
private theorem check29 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 29).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply29_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 37 on this interval. -/
private theorem supply37_0 : signatureSupplyRange [6, 10, 15, 47, 83] 37 39 1000 = [853, 1693] := by
  decide +kernel

/-- The signature supply for first factor 37 on this interval. -/
private theorem supply37_1 : signatureSupplyRange [6, 10, 15, 47, 83] 37 2039 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 37 on this interval. -/
private theorem supply37_2 : signatureSupplyRange [6, 10, 15, 47, 83] 37 4039 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 37 on this interval. -/
private theorem supply37_3 : signatureSupplyRange [6, 10, 15, 47, 83] 37 6039 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 37 on this interval. -/
private theorem supply37_4 : signatureSupplyRange [6, 10, 15, 47, 83] 37 8039 642 = [9013] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 37. -/
private theorem supply37_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 37 = [853, 1693, 9013] := by
  unfold signatureSupply
  rw [show (((3215031751 / 37 : ℕ).sqrt - 37) / 2) = 4642 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 37 39 1000 3642, supply37_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 37 2039 1000 2642, supply37_1]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 37 4039 1000 1642, supply37_2]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 37 6039 1000 642, supply37_3]
  rw [supply37_4]
  rfl

/-- No arithmetic completion in the branch at 37 passes these five bases. -/
private theorem check37 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 37).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply37_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 41 on this interval. -/
private theorem supply41_0 : signatureSupplyRange [6, 10, 15, 47, 83] 41 43 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 41 on this interval. -/
private theorem supply41_1 : signatureSupplyRange [6, 10, 15, 47, 83] 41 2043 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 41 on this interval. -/
private theorem supply41_2 : signatureSupplyRange [6, 10, 15, 47, 83] 41 4043 1000 = [4649] := by
  decide +kernel

/-- The signature supply for first factor 41 on this interval. -/
private theorem supply41_3 : signatureSupplyRange [6, 10, 15, 47, 83] 41 6043 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 41 on this interval. -/
private theorem supply41_4 : signatureSupplyRange [6, 10, 15, 47, 83] 41 8043 407 = [] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 41. -/
private theorem supply41_eq : signatureSupply [6, 10, 15, 47, 83] 3215031751 41 = [4649] := by
  unfold signatureSupply
  rw [show (((3215031751 / 41 : ℕ).sqrt - 41) / 2) = 4407 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 41 43 1000 3407, supply41_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 41 2043 1000 2407, supply41_1]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 41 4043 1000 1407, supply41_2]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 41 6043 1000 407, supply41_3]
  rw [supply41_4]
  rfl

/-- No arithmetic completion in the branch at 41 passes these five bases. -/
private theorem check41 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 41).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply41_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 43 on this interval. -/
private theorem supply43_0 :
    signatureSupplyRange [6, 10, 15, 47, 83] 43 45 1000 =
      [67, 163, 311, 599, 1031, 1151, 1483, 1627, 1871] := by
  decide +kernel

/-- The signature supply for first factor 43 on this interval. -/
private theorem supply43_1 :
    signatureSupplyRange [6, 10, 15, 47, 83] 43 2045 1000 = [2083, 2203, 2467, 3359, 3671] := by
  decide +kernel

/-- The signature supply for first factor 43 on this interval. -/
private theorem supply43_2 :
    signatureSupplyRange [6, 10, 15, 47, 83] 43 4045 1000 =
      [4363, 4871, 4919, 5279, 5351, 5471, 5683] := by
  decide +kernel

/-- The signature supply for first factor 43 on this interval. -/
private theorem supply43_3 :
    signatureSupplyRange [6, 10, 15, 47, 83] 43 6045 1000 =
      [6599, 6719, 6907, 7079, 7243, 7559, 7919] := by
  decide +kernel

/-- The signature supply for first factor 43 on this interval. -/
private theorem supply43_4 : signatureSupplyRange [6, 10, 15, 47, 83] 43 8045 301 = [8443] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 43. -/
private theorem supply43_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 43 =
      [67, 163, 311, 599, 1031, 1151, 1483, 1627, 1871, 2083, 2203, 2467, 3359, 3671, 4363, 4871,
        4919, 5279, 5351, 5471, 5683, 6599, 6719, 6907, 7079, 7243, 7559, 7919, 8443] := by
  unfold signatureSupply
  rw [show (((3215031751 / 43 : ℕ).sqrt - 43) / 2) = 4301 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 43 45 1000 3301, supply43_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 43 2045 1000 2301, supply43_1]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 43 4045 1000 1301, supply43_2]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 43 6045 1000 301, supply43_3]
  rw [supply43_4]
  rfl

/-- No arithmetic completion in the branch at 43 passes these five bases. -/
private theorem check43 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 43).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply43_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 53 on this interval. -/
private theorem supply53_0 : signatureSupplyRange [6, 10, 15, 47, 83] 53 55 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 53 on this interval. -/
private theorem supply53_1 : signatureSupplyRange [6, 10, 15, 47, 83] 53 2055 1000 = [3797] := by
  decide +kernel

/-- The signature supply for first factor 53 on this interval. -/
private theorem supply53_2 : signatureSupplyRange [6, 10, 15, 47, 83] 53 4055 1000 = [4373] := by
  decide +kernel

/-- The signature supply for first factor 53 on this interval. -/
private theorem supply53_3 : signatureSupplyRange [6, 10, 15, 47, 83] 53 6055 867 = [] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 53. -/
private theorem supply53_eq : signatureSupply [6, 10, 15, 47, 83] 3215031751 53 = [3797, 4373] := by
  unfold signatureSupply
  rw [show (((3215031751 / 53 : ℕ).sqrt - 53) / 2) = 3867 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 53 55 1000 2867, supply53_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 53 2055 1000 1867, supply53_1]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 53 4055 1000 867, supply53_2]
  rw [supply53_3]
  rfl

/-- No arithmetic completion in the branch at 53 passes these five bases. -/
private theorem check53 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 53).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply53_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 59 on this interval. -/
private theorem supply59_0 :
    signatureSupplyRange [6, 10, 15, 47, 83] 59 61 1000 = [131, 659, 1019, 1447, 1663, 1811] := by
  decide +kernel

/-- The signature supply for first factor 59 on this interval. -/
private theorem supply59_1 :
    signatureSupplyRange [6, 10, 15, 47, 83] 59 2061 1000 =
      [2143, 2411, 3011, 3343, 3371, 3727] := by
  decide +kernel

/-- The signature supply for first factor 59 on this interval. -/
private theorem supply59_2 :
    signatureSupplyRange [6, 10, 15, 47, 83] 59 4061 1000 =
      [4211, 4327, 5171, 5407, 5503, 5527, 5647, 5743] := by
  decide +kernel

/-- The signature supply for first factor 59 on this interval. -/
private theorem supply59_3 :
    signatureSupplyRange [6, 10, 15, 47, 83] 59 6061 661 = [6823, 6899, 7207] := by decide +kernel

/-- The complete arithmetic signature supply for the branch at 59. -/
private theorem supply59_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 59 =
      [131, 659, 1019, 1447, 1663, 1811, 2143, 2411, 3011, 3343, 3371, 3727, 4211, 4327, 5171, 5407,
        5503, 5527, 5647, 5743, 6823, 6899, 7207] := by
  unfold signatureSupply
  rw [show (((3215031751 / 59 : ℕ).sqrt - 59) / 2) = 3661 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 59 61 1000 2661, supply59_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 59 2061 1000 1661, supply59_1]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 59 4061 1000 661, supply59_2]
  rw [supply59_3]
  rfl

/-- No arithmetic completion in the branch at 59 passes these five bases. -/
private theorem check59 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 59).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply59_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 61 on this interval. -/
private theorem supply61_0 : signatureSupplyRange [6, 10, 15, 47, 83] 61 63 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 61 on this interval. -/
private theorem supply61_1 : signatureSupplyRange [6, 10, 15, 47, 83] 61 2063 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 61 on this interval. -/
private theorem supply61_2 : signatureSupplyRange [6, 10, 15, 47, 83] 61 4063 1000 = [4909] := by
  decide +kernel

/-- The signature supply for first factor 61 on this interval. -/
private theorem supply61_3 : signatureSupplyRange [6, 10, 15, 47, 83] 61 6063 599 = [] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 61. -/
private theorem supply61_eq : signatureSupply [6, 10, 15, 47, 83] 3215031751 61 = [4909] := by
  unfold signatureSupply
  rw [show (((3215031751 / 61 : ℕ).sqrt - 61) / 2) = 3599 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 61 63 1000 2599, supply61_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 61 2063 1000 1599, supply61_1]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 61 4063 1000 599, supply61_2]
  rw [supply61_3]
  rfl

/-- No arithmetic completion in the branch at 61 passes these five bases. -/
private theorem check61 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 61).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply61_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 67 on this interval. -/
private theorem supply67_0 :
    signatureSupplyRange [6, 10, 15, 47, 83] 67 69 1000 =
      [163, 311, 599, 1031, 1151, 1483, 1627, 1871] := by
  decide +kernel

/-- The signature supply for first factor 67 on this interval. -/
private theorem supply67_1 :
    signatureSupplyRange [6, 10, 15, 47, 83] 67 2069 1000 = [2083, 2203, 2467, 3359, 3671] := by
  decide +kernel

/-- The signature supply for first factor 67 on this interval. -/
private theorem supply67_2 :
    signatureSupplyRange [6, 10, 15, 47, 83] 67 4069 1000 =
      [4363, 4871, 4919, 5279, 5351, 5471, 5683] := by
  decide +kernel

/-- The signature supply for first factor 67 on this interval. -/
private theorem supply67_3 :
    signatureSupplyRange [6, 10, 15, 47, 83] 67 6069 430 = [6599, 6719, 6907] := by decide +kernel

/-- The complete arithmetic signature supply for the branch at 67. -/
private theorem supply67_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 67 =
      [163, 311, 599, 1031, 1151, 1483, 1627, 1871, 2083, 2203, 2467, 3359, 3671, 4363, 4871, 4919,
        5279, 5351, 5471, 5683, 6599, 6719, 6907] := by
  unfold signatureSupply
  rw [show (((3215031751 / 67 : ℕ).sqrt - 67) / 2) = 3430 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 67 69 1000 2430, supply67_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 67 2069 1000 1430, supply67_1]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 67 4069 1000 430, supply67_2]
  rw [supply67_3]
  rfl

/-- No arithmetic completion in the branch at 67 passes these five bases. -/
private theorem check67 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 67).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply67_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 71 on this interval. -/
private theorem supply71_0 :
    signatureSupplyRange [6, 10, 15, 47, 83] 71 73 1000 =
      [239, 283, 307, 643, 719, 883, 1319, 2039] := by
  decide +kernel

/-- The signature supply for first factor 71 on this interval. -/
private theorem supply71_1 :
    signatureSupplyRange [6, 10, 15, 47, 83] 71 2073 1000 =
      [2591, 2711, 2879, 3067, 3643, 3719, 3907, 4003, 4027] := by
  decide +kernel

/-- The signature supply for first factor 71 on this interval. -/
private theorem supply71_2 :
    signatureSupplyRange [6, 10, 15, 47, 83] 71 4073 1000 =
      [4751, 5231, 5347, 5563, 5711, 6043, 6067] := by
  decide +kernel

/-- The signature supply for first factor 71 on this interval. -/
private theorem supply71_3 : signatureSupplyRange [6, 10, 15, 47, 83] 71 6073 329 = [6547] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 71. -/
private theorem supply71_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 71 =
      [239, 283, 307, 643, 719, 883, 1319, 2039, 2591, 2711, 2879, 3067, 3643, 3719, 3907, 4003,
        4027, 4751, 5231, 5347, 5563, 5711, 6043, 6067, 6547] := by
  unfold signatureSupply
  rw [show (((3215031751 / 71 : ℕ).sqrt - 71) / 2) = 3329 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 71 73 1000 2329, supply71_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 71 2073 1000 1329, supply71_1]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 71 4073 1000 329, supply71_2]
  rw [supply71_3]
  rfl

/-- No arithmetic completion in the branch at 71 passes these five bases. -/
private theorem check71 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 71).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply71_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 73 on this interval. -/
private theorem supply73_0 : signatureSupplyRange [6, 10, 15, 47, 83] 73 75 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 73 on this interval. -/
private theorem supply73_1 : signatureSupplyRange [6, 10, 15, 47, 83] 73 2075 1000 = [2137] := by
  decide +kernel

/-- The signature supply for first factor 73 on this interval. -/
private theorem supply73_2 : signatureSupplyRange [6, 10, 15, 47, 83] 73 4075 1000 = [6073] := by
  decide +kernel

/-- The signature supply for first factor 73 on this interval. -/
private theorem supply73_3 : signatureSupplyRange [6, 10, 15, 47, 83] 73 6075 281 = [] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 73. -/
private theorem supply73_eq : signatureSupply [6, 10, 15, 47, 83] 3215031751 73 = [2137, 6073] := by
  unfold signatureSupply
  rw [show (((3215031751 / 73 : ℕ).sqrt - 73) / 2) = 3281 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 73 75 1000 2281, supply73_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 73 2075 1000 1281, supply73_1]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 73 4075 1000 281, supply73_2]
  rw [supply73_3]
  rfl

/-- No arithmetic completion in the branch at 73 passes these five bases. -/
private theorem check73 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 73).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply73_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 79 on this interval. -/
private theorem supply79_0 :
    signatureSupplyRange [6, 10, 15, 47, 83] 79 81 1000 =
      [271, 347, 439, 683, 827, 947, 1399, 1471, 1951, 2027] := by
  decide +kernel

/-- The signature supply for first factor 79 on this interval. -/
private theorem supply79_1 :
    signatureSupplyRange [6, 10, 15, 47, 83] 79 2081 1000 =
      [2243, 2791, 2963, 3079, 3271, 3391, 3559, 3631, 3919] := by
  decide +kernel

/-- The signature supply for first factor 79 on this interval. -/
private theorem supply79_2 :
    signatureSupplyRange [6, 10, 15, 47, 83] 79 4081 1000 = [4283, 4951, 4999, 6079] := by
  decide +kernel

/-- The signature supply for first factor 79 on this interval. -/
private theorem supply79_3 :
    signatureSupplyRange [6, 10, 15, 47, 83] 79 6081 150 = [6199, 6323] := by decide +kernel

/-- The complete arithmetic signature supply for the branch at 79. -/
private theorem supply79_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 79 =
      [271, 347, 439, 683, 827, 947, 1399, 1471, 1951, 2027, 2243, 2791, 2963, 3079, 3271, 3391,
        3559, 3631, 3919, 4283, 4951, 4999, 6079, 6199, 6323] := by
  unfold signatureSupply
  rw [show (((3215031751 / 79 : ℕ).sqrt - 79) / 2) = 3150 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 79 81 1000 2150, supply79_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 79 2081 1000 1150, supply79_1]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 79 4081 1000 150, supply79_2]
  rw [supply79_3]
  rfl

/-- No arithmetic completion in the branch at 79 passes these five bases. -/
private theorem check79 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 79).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply79_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 89 on this interval. -/
private theorem supply89_0 : signatureSupplyRange [6, 10, 15, 47, 83] 89 91 1000 = [761] := by
  decide +kernel

/-- The signature supply for first factor 89 on this interval. -/
private theorem supply89_1 : signatureSupplyRange [6, 10, 15, 47, 83] 89 2091 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 89 on this interval. -/
private theorem supply89_2 : signatureSupplyRange [6, 10, 15, 47, 83] 89 4091 960 = [] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 89. -/
private theorem supply89_eq : signatureSupply [6, 10, 15, 47, 83] 3215031751 89 = [761] := by
  unfold signatureSupply
  rw [show (((3215031751 / 89 : ℕ).sqrt - 89) / 2) = 2960 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 89 91 1000 1960, supply89_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 89 2091 1000 960, supply89_1]
  rw [supply89_2]
  rfl

/-- No arithmetic completion in the branch at 89 passes these five bases. -/
private theorem check89 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 89).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply89_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 97 on this interval. -/
private theorem supply97_0 : signatureSupplyRange [6, 10, 15, 47, 83] 97 99 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 97 on this interval. -/
private theorem supply97_1 : signatureSupplyRange [6, 10, 15, 47, 83] 97 2099 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 97 on this interval. -/
private theorem supply97_2 : signatureSupplyRange [6, 10, 15, 47, 83] 97 4099 830 = [] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 97. -/
private theorem supply97_eq : signatureSupply [6, 10, 15, 47, 83] 3215031751 97 = [] := by
  unfold signatureSupply
  rw [show (((3215031751 / 97 : ℕ).sqrt - 97) / 2) = 2830 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 97 99 1000 1830, supply97_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 97 2099 1000 830, supply97_1]
  rw [supply97_2]
  rfl

/-- No arithmetic completion in the branch at 97 passes these five bases. -/
private theorem check97 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 97).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply97_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 101 on this interval. -/
private theorem supply101_0 : signatureSupplyRange [6, 10, 15, 47, 83] 101 103 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 101 on this interval. -/
private theorem supply101_1 : signatureSupplyRange [6, 10, 15, 47, 83] 101 2103 1000 = [2789] := by
  decide +kernel

/-- The signature supply for first factor 101 on this interval. -/
private theorem supply101_2 : signatureSupplyRange [6, 10, 15, 47, 83] 101 4103 770 = [] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 101. -/
private theorem supply101_eq : signatureSupply [6, 10, 15, 47, 83] 3215031751 101 = [2789] := by
  unfold signatureSupply
  rw [show (((3215031751 / 101 : ℕ).sqrt - 101) / 2) = 2770 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 101 103 1000 1770, supply101_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 101 2103 1000 770, supply101_1]
  rw [supply101_2]
  rfl

/-- No arithmetic completion in the branch at 101 passes these five bases. -/
private theorem check101 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 101).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply101_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 103 on this interval. -/
private theorem supply103_0 :
    signatureSupplyRange [6, 10, 15, 47, 83] 103 105 1000 =
      [251, 487, 491, 823, 967, 1087, 1259, 1303, 1499, 1567, 1619, 1931] := by
  decide +kernel

/-- The signature supply for first factor 103 on this interval. -/
private theorem supply103_1 :
    signatureSupplyRange [6, 10, 15, 47, 83] 103 2105 1000 =
      [2339, 2503, 2939, 3251, 3299, 3463, 3539, 3823, 3943, 4019, 4091] := by
  decide +kernel

/-- The signature supply for first factor 103 on this interval. -/
private theorem supply103_2 :
    signatureSupplyRange [6, 10, 15, 47, 83] 103 4105 741 = [4139, 4567, 4783, 5531] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 103. -/
private theorem supply103_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 103 =
      [251, 487, 491, 823, 967, 1087, 1259, 1303, 1499, 1567, 1619, 1931, 2339, 2503, 2939, 3251,
        3299, 3463, 3539, 3823, 3943, 4019, 4091, 4139, 4567, 4783, 5531] := by
  unfold signatureSupply
  rw [show (((3215031751 / 103 : ℕ).sqrt - 103) / 2) = 2741 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 103 105 1000 1741, supply103_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 103 2105 1000 741, supply103_1]
  rw [supply103_2]
  rfl

/-- No arithmetic completion in the branch at 103 passes these five bases. -/
private theorem check103 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 103).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply103_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 107 on this interval. -/
private theorem supply107_0 :
    signatureSupplyRange [6, 10, 15, 47, 83] 107 109 1000 =
      [467, 587, 631, 919, 1039, 1279, 1307, 1831, 1879] := by
  decide +kernel

/-- The signature supply for first factor 107 on this interval. -/
private theorem supply107_1 :
    signatureSupplyRange [6, 10, 15, 47, 83] 107 2109 1000 = [2671, 3319, 3923, 3947] := by
  decide +kernel

/-- The signature supply for first factor 107 on this interval. -/
private theorem supply107_2 :
    signatureSupplyRange [6, 10, 15, 47, 83] 107 4109 687 = [4639, 4787, 5119] := by decide +kernel

/-- The complete arithmetic signature supply for the branch at 107. -/
private theorem supply107_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 107 =
      [467, 587, 631, 919, 1039, 1279, 1307, 1831, 1879, 2671, 3319, 3923, 3947, 4639, 4787,
        5119] := by
  unfold signatureSupply
  rw [show (((3215031751 / 107 : ℕ).sqrt - 107) / 2) = 2687 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 107 109 1000 1687, supply107_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 107 2109 1000 687, supply107_1]
  rw [supply107_2]
  rfl

/-- No arithmetic completion in the branch at 107 passes these five bases. -/
private theorem check107 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 107).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply107_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 109 on this interval. -/
private theorem supply109_0 : signatureSupplyRange [6, 10, 15, 47, 83] 109 111 1000 = [349] := by
  decide +kernel

/-- The signature supply for first factor 109 on this interval. -/
private theorem supply109_1 :
    signatureSupplyRange [6, 10, 15, 47, 83] 109 2111 1000 = [2389, 4021] := by decide +kernel

/-- The signature supply for first factor 109 on this interval. -/
private theorem supply109_2 : signatureSupplyRange [6, 10, 15, 47, 83] 109 4111 660 = [] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 109. -/
private theorem supply109_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 109 = [349, 2389, 4021] := by
  unfold signatureSupply
  rw [show (((3215031751 / 109 : ℕ).sqrt - 109) / 2) = 2660 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 109 111 1000 1660, supply109_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 109 2111 1000 660, supply109_1]
  rw [supply109_2]
  rfl

/-- No arithmetic completion in the branch at 109 passes these five bases. -/
private theorem check109 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 109).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply109_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 113 on this interval. -/
private theorem supply113_0 : signatureSupplyRange [6, 10, 15, 47, 83] 113 115 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 113 on this interval. -/
private theorem supply113_1 : signatureSupplyRange [6, 10, 15, 47, 83] 113 2115 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 113 on this interval. -/
private theorem supply113_2 : signatureSupplyRange [6, 10, 15, 47, 83] 113 4115 610 = [] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 113. -/
private theorem supply113_eq : signatureSupply [6, 10, 15, 47, 83] 3215031751 113 = [] := by
  unfold signatureSupply
  rw [show (((3215031751 / 113 : ℕ).sqrt - 113) / 2) = 2610 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 113 115 1000 1610, supply113_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 113 2115 1000 610, supply113_1]
  rw [supply113_2]
  rfl

/-- No arithmetic completion in the branch at 113 passes these five bases. -/
private theorem check113 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 113).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply113_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 127 on this interval. -/
private theorem supply127_0 :
    signatureSupplyRange [6, 10, 15, 47, 83] 127 129 1000 =
      [419, 463, 607, 727, 1091, 1423, 1451, 1543, 1571, 1783, 1979] := by
  decide +kernel

/-- The signature supply for first factor 127 on this interval. -/
private theorem supply127_1 :
    signatureSupplyRange [6, 10, 15, 47, 83] 127 2129 1000 =
      [2383, 2531, 2767, 2887, 3607, 3659, 3779, 3847, 3851] := by
  decide +kernel

/-- The signature supply for first factor 127 on this interval. -/
private theorem supply127_2 :
    signatureSupplyRange [6, 10, 15, 47, 83] 127 4129 452 = [4259, 4447] := by decide +kernel

/-- The complete arithmetic signature supply for the branch at 127. -/
private theorem supply127_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 127 =
      [419, 463, 607, 727, 1091, 1423, 1451, 1543, 1571, 1783, 1979, 2383, 2531, 2767, 2887, 3607,
        3659, 3779, 3847, 3851, 4259, 4447] := by
  unfold signatureSupply
  rw [show (((3215031751 / 127 : ℕ).sqrt - 127) / 2) = 2452 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 127 129 1000 1452, supply127_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 127 2129 1000 452, supply127_1]
  rw [supply127_2]
  rfl

/-- No arithmetic completion in the branch at 127 passes these five bases. -/
private theorem check127 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 127).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply127_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 131 on this interval. -/
private theorem supply131_0 :
    signatureSupplyRange [6, 10, 15, 47, 83] 131 133 1000 = [659, 1019, 1447, 1663, 1811] := by
  decide +kernel

/-- The signature supply for first factor 131 on this interval. -/
private theorem supply131_1 :
    signatureSupplyRange [6, 10, 15, 47, 83] 131 2133 1000 =
      [2143, 2411, 3011, 3343, 3371, 3727] := by
  decide +kernel

/-- The signature supply for first factor 131 on this interval. -/
private theorem supply131_2 :
    signatureSupplyRange [6, 10, 15, 47, 83] 131 4133 411 = [4211, 4327] := by decide +kernel

/-- The complete arithmetic signature supply for the branch at 131. -/
private theorem supply131_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 131 =
      [659, 1019, 1447, 1663, 1811, 2143, 2411, 3011, 3343, 3371, 3727, 4211, 4327] := by
  unfold signatureSupply
  rw [show (((3215031751 / 131 : ℕ).sqrt - 131) / 2) = 2411 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 131 133 1000 1411, supply131_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 131 2133 1000 411, supply131_1]
  rw [supply131_2]
  rfl

/-- No arithmetic completion in the branch at 131 passes these five bases. -/
private theorem check131 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 131).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply131_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 137 on this interval. -/
private theorem supply137_0 : signatureSupplyRange [6, 10, 15, 47, 83] 137 139 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 137 on this interval. -/
private theorem supply137_1 : signatureSupplyRange [6, 10, 15, 47, 83] 137 2139 1000 = [4073] := by
  decide +kernel

/-- The signature supply for first factor 137 on this interval. -/
private theorem supply137_2 : signatureSupplyRange [6, 10, 15, 47, 83] 137 4139 353 = [4457] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 137. -/
private theorem supply137_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 137 = [4073, 4457] := by
  unfold signatureSupply
  rw [show (((3215031751 / 137 : ℕ).sqrt - 137) / 2) = 2353 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 137 139 1000 1353, supply137_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 137 2139 1000 353, supply137_1]
  rw [supply137_2]
  rfl

/-- No arithmetic completion in the branch at 137 passes these five bases. -/
private theorem check137 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 137).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply137_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 139 on this interval. -/
private theorem supply139_0 :
    signatureSupplyRange [6, 10, 15, 47, 83] 139 141 1000 =
      [211, 503, 743, 887, 1103, 1291, 1487] := by
  decide +kernel

/-- The signature supply for first factor 139 on this interval. -/
private theorem supply139_1 :
    signatureSupplyRange [6, 10, 15, 47, 83] 139 2141 1000 =
      [2543, 2927, 2971, 3023, 3571, 4099, 4127] := by
  decide +kernel

/-- The signature supply for first factor 139 on this interval. -/
private theorem supply139_2 : signatureSupplyRange [6, 10, 15, 47, 83] 139 4141 335 = [] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 139. -/
private theorem supply139_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 139 =
      [211, 503, 743, 887, 1103, 1291, 1487, 2543, 2927, 2971, 3023, 3571, 4099, 4127] := by
  unfold signatureSupply
  rw [show (((3215031751 / 139 : ℕ).sqrt - 139) / 2) = 2335 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 139 141 1000 1335, supply139_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 139 2141 1000 335, supply139_1]
  rw [supply139_2]
  rfl

/-- No arithmetic completion in the branch at 139 passes these five bases. -/
private theorem check139 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 139).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply139_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 149 on this interval. -/
private theorem supply149_0 :
    signatureSupplyRange [6, 10, 15, 47, 83] 149 151 1000 = [1181, 1301] := by decide +kernel

/-- The signature supply for first factor 149 on this interval. -/
private theorem supply149_1 : signatureSupplyRange [6, 10, 15, 47, 83] 149 2151 1000 = [3221] := by
  decide +kernel

/-- The signature supply for first factor 149 on this interval. -/
private theorem supply149_2 : signatureSupplyRange [6, 10, 15, 47, 83] 149 4151 248 = [] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 149. -/
private theorem supply149_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 149 = [1181, 1301, 3221] := by
  unfold signatureSupply
  rw [show (((3215031751 / 149 : ℕ).sqrt - 149) / 2) = 2248 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 149 151 1000 1248, supply149_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 149 2151 1000 248, supply149_1]
  rw [supply149_2]
  rfl

/-- No arithmetic completion in the branch at 149 passes these five bases. -/
private theorem check149 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 149).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply149_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 157 on this interval. -/
private theorem supply157_0 : signatureSupplyRange [6, 10, 15, 47, 83] 157 159 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 157 on this interval. -/
private theorem supply157_1 : signatureSupplyRange [6, 10, 15, 47, 83] 157 2159 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 157 on this interval. -/
private theorem supply157_2 : signatureSupplyRange [6, 10, 15, 47, 83] 157 4159 184 = [] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 157. -/
private theorem supply157_eq : signatureSupply [6, 10, 15, 47, 83] 3215031751 157 = [] := by
  unfold signatureSupply
  rw [show (((3215031751 / 157 : ℕ).sqrt - 157) / 2) = 2184 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 157 159 1000 1184, supply157_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 157 2159 1000 184, supply157_1]
  rw [supply157_2]
  rfl

/-- No arithmetic completion in the branch at 157 passes these five bases. -/
private theorem check157 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 157).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply157_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 163 on this interval. -/
private theorem supply163_0 :
    signatureSupplyRange [6, 10, 15, 47, 83] 163 165 1000 =
      [311, 599, 1031, 1151, 1483, 1627, 1871, 2083] := by
  decide +kernel

/-- The signature supply for first factor 163 on this interval. -/
private theorem supply163_1 :
    signatureSupplyRange [6, 10, 15, 47, 83] 163 2165 1000 = [2203, 2467, 3359, 3671] := by
  decide +kernel

/-- The signature supply for first factor 163 on this interval. -/
private theorem supply163_2 : signatureSupplyRange [6, 10, 15, 47, 83] 163 4165 139 = [4363] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 163. -/
private theorem supply163_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 163 =
      [311, 599, 1031, 1151, 1483, 1627, 1871, 2083, 2203, 2467, 3359, 3671, 4363] := by
  unfold signatureSupply
  rw [show (((3215031751 / 163 : ℕ).sqrt - 163) / 2) = 2139 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 163 165 1000 1139, supply163_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 163 2165 1000 139, supply163_1]
  rw [supply163_2]
  rfl

/-- No arithmetic completion in the branch at 163 passes these five bases. -/
private theorem check163 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 163).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply163_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 167 on this interval. -/
private theorem supply167_0 :
    signatureSupplyRange [6, 10, 15, 47, 83] 167 169 1000 = [499, 691, 859, 983, 1171, 2087] := by
  decide +kernel

/-- The signature supply for first factor 167 on this interval. -/
private theorem supply167_1 :
    signatureSupplyRange [6, 10, 15, 47, 83] 167 2169 1000 =
      [2207, 2423, 2663, 2731, 2851, 3019, 3331, 3407, 3739, 3931] := by
  decide +kernel

/-- The signature supply for first factor 167 on this interval. -/
private theorem supply167_2 : signatureSupplyRange [6, 10, 15, 47, 83] 167 4169 110 = [4339] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 167. -/
private theorem supply167_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 167 =
      [499, 691, 859, 983, 1171, 2087, 2207, 2423, 2663, 2731, 2851, 3019, 3331, 3407, 3739, 3931,
        4339] := by
  unfold signatureSupply
  rw [show (((3215031751 / 167 : ℕ).sqrt - 167) / 2) = 2110 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 167 169 1000 1110, supply167_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 167 2169 1000 110, supply167_1]
  rw [supply167_2]
  rfl

/-- No arithmetic completion in the branch at 167 passes these five bases. -/
private theorem check167 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 167).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply167_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 173 on this interval. -/
private theorem supply173_0 : signatureSupplyRange [6, 10, 15, 47, 83] 173 175 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 173 on this interval. -/
private theorem supply173_1 : signatureSupplyRange [6, 10, 15, 47, 83] 173 2175 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 173 on this interval. -/
private theorem supply173_2 : signatureSupplyRange [6, 10, 15, 47, 83] 173 4175 68 = [] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 173. -/
private theorem supply173_eq : signatureSupply [6, 10, 15, 47, 83] 3215031751 173 = [] := by
  unfold signatureSupply
  rw [show (((3215031751 / 173 : ℕ).sqrt - 173) / 2) = 2068 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 173 175 1000 1068, supply173_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 173 2175 1000 68, supply173_1]
  rw [supply173_2]
  rfl

/-- No arithmetic completion in the branch at 173 passes these five bases. -/
private theorem check173 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 173).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply173_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 179 on this interval. -/
private theorem supply179_0 :
    signatureSupplyRange [6, 10, 15, 47, 83] 179 181 1000 = [223, 367, 971, 1063, 1327, 2099] := by
  decide +kernel

/-- The signature supply for first factor 179 on this interval. -/
private theorem supply179_1 :
    signatureSupplyRange [6, 10, 15, 47, 83] 179 2181 1000 =
      [2287, 2459, 2579, 2647, 2699, 2819, 3491, 3583, 3967] := by
  decide +kernel

/-- The signature supply for first factor 179 on this interval. -/
private theorem supply179_2 : signatureSupplyRange [6, 10, 15, 47, 83] 179 4181 29 = [] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 179. -/
private theorem supply179_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 179 =
      [223, 367, 971, 1063, 1327, 2099, 2287, 2459, 2579, 2647, 2699, 2819, 3491, 3583, 3967] := by
  unfold signatureSupply
  rw [show (((3215031751 / 179 : ℕ).sqrt - 179) / 2) = 2029 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 179 181 1000 1029, supply179_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 179 2181 1000 29, supply179_1]
  rw [supply179_2]
  rfl

/-- No arithmetic completion in the branch at 179 passes these five bases. -/
private theorem check179 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 179).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply179_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 181 on this interval. -/
private theorem supply181_0 :
    signatureSupplyRange [6, 10, 15, 47, 83] 181 183 1000 = [829, 1549] := by decide +kernel

/-- The signature supply for first factor 181 on this interval. -/
private theorem supply181_1 : signatureSupplyRange [6, 10, 15, 47, 83] 181 2183 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 181 on this interval. -/
private theorem supply181_2 : signatureSupplyRange [6, 10, 15, 47, 83] 181 4183 16 = [] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 181. -/
private theorem supply181_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 181 = [829, 1549] := by
  unfold signatureSupply
  rw [show (((3215031751 / 181 : ℕ).sqrt - 181) / 2) = 2016 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 181 183 1000 1016, supply181_0]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 181 2183 1000 16, supply181_1]
  rw [supply181_2]
  rfl

/-- No arithmetic completion in the branch at 181 passes these five bases. -/
private theorem check181 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 181).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply181_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 191 on this interval. -/
private theorem supply191_0 :
    signatureSupplyRange [6, 10, 15, 47, 83] 191 193 1000 =
      [431, 479, 523, 907, 911, 1123, 1511, 1559, 1747, 1867] := by
  decide +kernel

/-- The signature supply for first factor 191 on this interval. -/
private theorem supply191_1 :
    signatureSupplyRange [6, 10, 15, 47, 83] 191 2193 955 =
      [2351, 2399, 2683, 2707, 3119, 3163, 3191, 3307, 4079] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 191. -/
private theorem supply191_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 191 =
      [431, 479, 523, 907, 911, 1123, 1511, 1559, 1747, 1867, 2351, 2399, 2683, 2707, 3119, 3163,
        3191, 3307, 4079] := by
  unfold signatureSupply
  rw [show (((3215031751 / 191 : ℕ).sqrt - 191) / 2) = 1955 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 191 193 1000 955, supply191_0]
  rw [supply191_1]
  rfl

/-- No arithmetic completion in the branch at 191 passes these five bases. -/
private theorem check191 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 191).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply191_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 193 on this interval. -/
private theorem supply193_0 : signatureSupplyRange [6, 10, 15, 47, 83] 193 195 1000 = [2113] := by
  decide +kernel

/-- The signature supply for first factor 193 on this interval. -/
private theorem supply193_1 : signatureSupplyRange [6, 10, 15, 47, 83] 193 2195 944 = [] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 193. -/
private theorem supply193_eq : signatureSupply [6, 10, 15, 47, 83] 3215031751 193 = [2113] := by
  unfold signatureSupply
  rw [show (((3215031751 / 193 : ℕ).sqrt - 193) / 2) = 1944 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 193 195 1000 944, supply193_0]
  rw [supply193_1]
  rfl

/-- No arithmetic completion in the branch at 193 passes these five bases. -/
private theorem check193 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 193).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply193_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 197 on this interval. -/
private theorem supply197_0 : signatureSupplyRange [6, 10, 15, 47, 83] 197 199 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 197 on this interval. -/
private theorem supply197_1 : signatureSupplyRange [6, 10, 15, 47, 83] 197 2199 921 = [] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 197. -/
private theorem supply197_eq : signatureSupply [6, 10, 15, 47, 83] 3215031751 197 = [] := by
  unfold signatureSupply
  rw [show (((3215031751 / 197 : ℕ).sqrt - 197) / 2) = 1921 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 197 199 1000 921, supply197_0]
  rw [supply197_1]
  rfl

/-- No arithmetic completion in the branch at 197 passes these five bases. -/
private theorem check197 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 197).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply197_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 199 on this interval. -/
private theorem supply199_0 :
    signatureSupplyRange [6, 10, 15, 47, 83] 199 201 1000 =
      [227, 443, 563, 751, 1163, 1523, 1667, 1759, 2003] := by
  decide +kernel

/-- The signature supply for first factor 199 on this interval. -/
private theorem supply199_1 :
    signatureSupplyRange [6, 10, 15, 47, 83] 199 2201 910 =
      [2239, 2267, 2551, 2719, 2843, 3323, 3347, 3511, 3803] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 199. -/
private theorem supply199_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 199 =
      [227, 443, 563, 751, 1163, 1523, 1667, 1759, 2003, 2239, 2267, 2551, 2719, 2843, 3323, 3347,
        3511, 3803] := by
  unfold signatureSupply
  rw [show (((3215031751 / 199 : ℕ).sqrt - 199) / 2) = 1910 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 199 201 1000 910, supply199_0]
  rw [supply199_1]
  rfl

/-- No arithmetic completion in the branch at 199 passes these five bases. -/
private theorem check199 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 199).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply199_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 211 on this interval. -/
private theorem supply211_0 :
    signatureSupplyRange [6, 10, 15, 47, 83] 211 213 1000 = [503, 743, 887, 1103, 1291, 1487] := by
  decide +kernel

/-- The signature supply for first factor 211 on this interval. -/
private theorem supply211_1 :
    signatureSupplyRange [6, 10, 15, 47, 83] 211 2213 846 = [2543, 2927, 2971, 3023, 3571] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 211. -/
private theorem supply211_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 211 =
      [503, 743, 887, 1103, 1291, 1487, 2543, 2927, 2971, 3023, 3571] := by
  unfold signatureSupply
  rw [show (((3215031751 / 211 : ℕ).sqrt - 211) / 2) = 1846 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 211 213 1000 846, supply211_0]
  rw [supply211_1]
  rfl

/-- No arithmetic completion in the branch at 211 passes these five bases. -/
private theorem check211 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 211).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply211_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 223 on this interval. -/
private theorem supply223_0 :
    signatureSupplyRange [6, 10, 15, 47, 83] 223 225 1000 = [367, 971, 1063, 1327, 2099] := by
  decide +kernel

/-- The signature supply for first factor 223 on this interval. -/
private theorem supply223_1 :
    signatureSupplyRange [6, 10, 15, 47, 83] 223 2225 786 =
      [2287, 2459, 2579, 2647, 2699, 2819, 3491, 3583] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 223. -/
private theorem supply223_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 223 =
      [367, 971, 1063, 1327, 2099, 2287, 2459, 2579, 2647, 2699, 2819, 3491, 3583] := by
  unfold signatureSupply
  rw [show (((3215031751 / 223 : ℕ).sqrt - 223) / 2) = 1786 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 223 225 1000 786, supply223_0]
  rw [supply223_1]
  rfl

/-- No arithmetic completion in the branch at 223 passes these five bases. -/
private theorem check223 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 223).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply223_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 227 on this interval. -/
private theorem supply227_0 :
    signatureSupplyRange [6, 10, 15, 47, 83] 227 229 1000 =
      [443, 563, 751, 1163, 1523, 1667, 1759, 2003] := by
  decide +kernel

/-- The signature supply for first factor 227 on this interval. -/
private theorem supply227_1 :
    signatureSupplyRange [6, 10, 15, 47, 83] 227 2229 768 =
      [2239, 2267, 2551, 2719, 2843, 3323, 3347, 3511] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 227. -/
private theorem supply227_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 227 =
      [443, 563, 751, 1163, 1523, 1667, 1759, 2003, 2239, 2267, 2551, 2719, 2843, 3323, 3347,
        3511] := by
  unfold signatureSupply
  rw [show (((3215031751 / 227 : ℕ).sqrt - 227) / 2) = 1768 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 227 229 1000 768, supply227_0]
  rw [supply227_1]
  rfl

/-- No arithmetic completion in the branch at 227 passes these five bases. -/
private theorem check227 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 227).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply227_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 229 on this interval. -/
private theorem supply229_0 : signatureSupplyRange [6, 10, 15, 47, 83] 229 231 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 229 on this interval. -/
private theorem supply229_1 :
    signatureSupplyRange [6, 10, 15, 47, 83] 229 2231 758 = [2341, 3301] := by decide +kernel

/-- The complete arithmetic signature supply for the branch at 229. -/
private theorem supply229_eq :
    signatureSupply [6, 10, 15, 47, 83] 3215031751 229 = [2341, 3301] := by
  unfold signatureSupply
  rw [show (((3215031751 / 229 : ℕ).sqrt - 229) / 2) = 1758 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 229 231 1000 758, supply229_0]
  rw [supply229_1]
  rfl

/-- No arithmetic completion in the branch at 229 passes these five bases. -/
private theorem check229 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 229).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply229_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- The signature supply for first factor 233 on this interval. -/
private theorem supply233_0 : signatureSupplyRange [6, 10, 15, 47, 83] 233 235 1000 = [] := by
  decide +kernel

/-- The signature supply for first factor 233 on this interval. -/
private theorem supply233_1 : signatureSupplyRange [6, 10, 15, 47, 83] 233 2235 740 = [2297] := by
  decide +kernel

/-- The complete arithmetic signature supply for the branch at 233. -/
private theorem supply233_eq : signatureSupply [6, 10, 15, 47, 83] 3215031751 233 = [2297] := by
  unfold signatureSupply
  rw [show (((3215031751 / 233 : ℕ).sqrt - 233) / 2) = 1740 from by decide +kernel]
  rw [signatureSupplyRange_append [6, 10, 15, 47, 83] 233 235 1000 740, supply233_0]
  rw [supply233_1]
  rfl

/-- No arithmetic completion in the branch at 233 passes these five bases. -/
private theorem check233 :
    ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 233).filter fun n ↦
        [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)) =
      [] := by
  unfold arithmeticSignatureBranch
  rw [supply233_eq, show Nat.log2 3215031751 - 1 = 30 from by decide +kernel]
  decide +kernel

/-- All small first-prime branches other than the separately verified ones
have no passing arithmetic completion. -/
private theorem low_checks :
    lowFirstFactors.all
        (fun p ↦
          ((arithmeticSignatureBranch [6, 10, 15, 47, 83] 3215031751 p).filter fun n ↦
              [6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n)).isEmpty) =
      true := by
  apply List.all_eq_true.mpr
  intro p hp
  simp only [lowFirstFactors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.isEmpty_iff.mpr check7
  · exact List.isEmpty_iff.mpr check11
  · exact List.isEmpty_iff.mpr check13
  · exact List.isEmpty_iff.mpr check17
  · exact List.isEmpty_iff.mpr check19
  · exact List.isEmpty_iff.mpr check23
  · exact List.isEmpty_iff.mpr check29
  · exact List.isEmpty_iff.mpr check37
  · exact List.isEmpty_iff.mpr check41
  · exact List.isEmpty_iff.mpr check43
  · exact List.isEmpty_iff.mpr check53
  · exact List.isEmpty_iff.mpr check59
  · exact List.isEmpty_iff.mpr check61
  · exact List.isEmpty_iff.mpr check67
  · exact List.isEmpty_iff.mpr check71
  · exact List.isEmpty_iff.mpr check73
  · exact List.isEmpty_iff.mpr check79
  · exact List.isEmpty_iff.mpr check89
  · exact List.isEmpty_iff.mpr check97
  · exact List.isEmpty_iff.mpr check101
  · exact List.isEmpty_iff.mpr check103
  · exact List.isEmpty_iff.mpr check107
  · exact List.isEmpty_iff.mpr check109
  · exact List.isEmpty_iff.mpr check113
  · exact List.isEmpty_iff.mpr check127
  · exact List.isEmpty_iff.mpr check131
  · exact List.isEmpty_iff.mpr check137
  · exact List.isEmpty_iff.mpr check139
  · exact List.isEmpty_iff.mpr check149
  · exact List.isEmpty_iff.mpr check157
  · exact List.isEmpty_iff.mpr check163
  · exact List.isEmpty_iff.mpr check167
  · exact List.isEmpty_iff.mpr check173
  · exact List.isEmpty_iff.mpr check179
  · exact List.isEmpty_iff.mpr check181
  · exact List.isEmpty_iff.mpr check191
  · exact List.isEmpty_iff.mpr check193
  · exact List.isEmpty_iff.mpr check197
  · exact List.isEmpty_iff.mpr check199
  · exact List.isEmpty_iff.mpr check211
  · exact List.isEmpty_iff.mpr check223
  · exact List.isEmpty_iff.mpr check227
  · exact List.isEmpty_iff.mpr check229
  · exact List.isEmpty_iff.mpr check233

/-- The least Carmichael number passing strong Miller–Rabin at bases
6, 10, 15, 47 and 83 is 3215031751. The proof combines the verified bounded
branch checks with the explicit passing product. -/
public theorem leastPassingCarmichael_eq_3215031751 :
    leastPassingCarmichael {6, 10, 15, 47, 83} (by decide) = 3215031751 :=
  leastPassingCarmichael_of_low_certificates fun p hp ↦
    List.isEmpty_iff.mp (List.all_eq_true.mp low_checks p hp)

/-- The product of 181, 541 and 3061 is a Carmichael number. Its prime
factor list and the Korselt divisibilities are checked in the kernel. -/
private theorem carmichael_299736181 : Nat.IsCarmichael 299736181 := by
  apply Nat.isCarmichael_iff_korselt_primeFactorsList.mpr
  rw [show Nat.primeFactorsList 299736181 = [181, 541, 3061] by decide +kernel]
  norm_num only [List.mem_cons, List.not_mem_nil, List.nodup_cons, List.nodup_nil, forall_eq_or_imp,
    forall_eq, or_false, not_false_eq_true, and_true]

/-- Every base in the four-base set is a strong probable-prime base
for the explicit Carmichael number 299736181. -/
private theorem passes_299736181 :
    ∀ b ∈ ({6, 10, 15, 83} : Finset ℕ),
      PrimeTest.StrongMillerRabinPass 299736181 (b : ZMod 299736181) := by
  intro b hb
  exact
    PrimeTest.strongMillerRabinWithBase_eq_true_iff_pass.mp
      ((by decide +kernel :
          ∀ a ∈ ({6, 10, 15, 83} : Finset ℕ),
            PrimeTest.strongMillerRabinWithBase 299736181 a = true)
        b hb)

/-- A smaller Carmichael witness passes 6, 10, 15 and 83. The finite
strong Miller–Rabin checks and the Korselt certificate prove the upper bound. -/
public theorem leastPassingCarmichael_le_299736181 :
    leastPassingCarmichael {6, 10, 15, 83} (by decide) ≤ 299736181 := by
  exact leastPassing_le_of_pass _ _ carmichael_299736181 passes_299736181

/-- The smaller witness that passes 6, 10, 15 and 83 is rejected at 47. -/
public theorem rejects_299736181_base47 :
    ¬PrimeTest.StrongMillerRabinPass 299736181 (47 : ZMod 299736181) := by
  intro h
  have hc : PrimeTest.strongMillerRabinWithBase 299736181 47 = false := by decide +kernel
  exact
    Bool.false_ne_true (hc.symm.trans (PrimeTest.strongMillerRabinWithBase_eq_true_iff_pass.mpr h))

/-- Omitting base 47 strictly decreases the five-base Carmichael minimum
for these bases. The explicit smaller witness passes all four retained bases. -/
public theorem leastPassingCarmichael_drop47_lt :
    leastPassingCarmichael {6, 10, 15, 83} (by decide) <
      leastPassingCarmichael {6, 10, 15, 47, 83} (by decide) := by
  rw [leastPassingCarmichael_eq_3215031751]
  exact leastPassingCarmichael_le_299736181.trans_lt (by decide)

end PseudoPrime.PrimeTest.MillerRabin.AGP
