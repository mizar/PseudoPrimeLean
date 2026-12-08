/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.LeastPassingCarmichael
import all PseudoPrime.PrimeTest.MillerRabin.AGP.CarmichaelSignatureSearch
import all PseudoPrime.PrimeTest.MillerRabin.AGP.CarmichaelConstruction
import all PseudoPrime.PrimeTest.MillerRabin.Construction
import all PseudoPrime.PrimeTest.MillerRabin.Defs

/-! # Certificate for the first-prime branch at 31 -/

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- List the odd factors in an interval whose signatures match those at 31. -/
private def supply31 (start length : ℕ) : List ℕ :=
  let bases := [6, 10, 15, 47, 83]
  let sig := bases.map (PrimeTest.localOrderSignature 31)
  (List.range' start length).filter fun q ↦
    q % 2 == 1 && (bases.map (PrimeTest.localOrderSignature q) == sig)

/-- The signature scan for second factors in [32, 1032). -/
private theorem sig31_32 : supply31 32 1000 = [151, 199, 227, 443, 563, 751] := by decide +kernel

/-- The signature scan for second factors in [1032, 2032). -/
private theorem sig31_1032 : supply31 1032 1000 = [1163, 1523, 1667, 1759, 2003] := by
  decide +kernel

/-- The signature scan for second factors in [2032, 3032). -/
private theorem sig31_2032 : supply31 2032 1000 = [2239, 2267, 2551, 2719, 2843] := by
  decide +kernel

/-- The signature scan for second factors in [3032, 4032). -/
private theorem sig31_3032 : supply31 3032 1000 = [3323, 3347, 3511, 3803] := by decide +kernel

/-- The signature scan for second factors in [4032, 5032). -/
private theorem sig31_4032 : supply31 4032 1000 = [4111, 4159, 4523, 4547] := by decide +kernel

/-- The signature scan for second factors in [5032, 6032). -/
private theorem sig31_5032 : supply31 5032 1000 = [5387, 5431, 5791, 5839, 5843] := by
  decide +kernel

/-- The signature scan for second factors in [6032, 7032). -/
private theorem sig31_6032 : supply31 6032 1000 = [6151, 6203] := by decide +kernel

/-- The signature scan for second factors in [7032, 8032). -/
private theorem sig31_7032 : supply31 7032 1000 = [7159, 7187, 7307, 7643, 7879] := by
  decide +kernel

/-- The signature scan for second factors in [8032, 9032). -/
private theorem sig31_8032 : supply31 8032 1000 = [8311, 8363, 8627, 8867] := by decide +kernel

/-- The signature scan for second factors in [9032, 10032). -/
private theorem sig31_9032 : supply31 9032 1000 = [9151, 9319, 9391, 9631, 9679] := by
  decide +kernel

/-- The signature scan for second factors in [10032, 10184). -/
private theorem sig31_10032 : supply31 10032 152 = [10163] := by decide +kernel

/-- Adjacent first-factor intervals concatenate their signature supplies. -/
private theorem supply31_append (start m n : ℕ) :
    supply31 start (m + n) = supply31 start m ++ supply31 (start + m) n := by
  simp only [supply31, ← List.range'_append_1, List.filter_append]

/-- The complete signature supply above 31 and below the square-root bound. -/
private theorem supply31_eq :
    supply31 32 10152 =
      [151, 199, 227, 443, 563, 751, 1163, 1523, 1667, 1759, 2003, 2239, 2267, 2551, 2719, 2843,
        3323, 3347, 3511, 3803, 4111, 4159, 4523, 4547, 5387, 5431, 5791, 5839, 5843, 6151, 6203,
        7159, 7187, 7307, 7643, 7879, 8311, 8363, 8627, 8867, 9151, 9319, 9391, 9631, 9679,
        10163] := by
  rw [supply31_append 32 1000 9152, sig31_32]
  rw [supply31_append 1032 1000 8152, sig31_1032]
  rw [supply31_append 2032 1000 7152, sig31_2032]
  rw [supply31_append 3032 1000 6152, sig31_3032]
  rw [supply31_append 4032 1000 5152, sig31_4032]
  rw [supply31_append 5032 1000 4152, sig31_5032]
  rw [supply31_append 6032 1000 3152, sig31_6032]
  rw [supply31_append 7032 1000 2152, sig31_7032]
  rw [supply31_append 8032 1000 1152, sig31_8032]
  rw [supply31_append 9032 1000 152, sig31_9032]
  rw [sig31_10032]
  rfl

/-- The verified candidate list used by the arithmetic completion scan. -/
private def candidates31 : List ℕ :=
  [151, 199, 227, 443, 563, 751, 1163, 1523, 1667, 1759, 2003, 2239, 2267, 2551, 2719, 2843, 3323,
    3347, 3511, 3803, 4111, 4159, 4523, 4547, 5387, 5431, 5791, 5839, 5843, 6151, 6203, 7159, 7187,
    7307, 7643, 7879, 8311, 8363, 8627, 8867, 9151, 9319, 9391, 9631, 9679, 10163]

/-- Scan final factors in the residue class forced by the prefix product and lcm. -/
private def complete31 (A M last : ℕ) : List ℕ :=
  if A.Coprime M then
    let r := carmichaelInverseResidue A M
    let lower := last / M
    let upper := 3215031751 / A / M
    (((List.range' lower (upper + 1 - lower)).map fun i ↦ r + M * i).filter fun s ↦
          last < s && A * s ≤ 3215031751 && decide (s - 1 ∣ A - 1)).map
      (A * ·)
  else []

/-- Enumerate arithmetic completions with a two-factor prefix. -/
private def three31 : List ℕ :=
  candidates31.flatMap fun q ↦ complete31 (31 * q) ((30 : ℕ).lcm (q - 1)) q

/-- Enumerate arithmetic completions with a three-factor prefix. -/
private def four31 : List ℕ :=
  candidates31.flatMap fun q ↦
    (candidates31.filter fun r ↦ q < r && 31 * q * r ^ 2 ≤ 3215031751).flatMap fun r ↦
      complete31 (31 * q * r) (((30 : ℕ).lcm (q - 1)).lcm (r - 1)) r

/-- A final factor satisfying the bound and Korselt conditions occurs in the scan. -/
private theorem mem_complete31 {A M last s : ℕ} (hA : 0 < A) (hM : 0 < M) (hs : last < s)
    (hb : A * s ≤ 3215031751) (hm : M ∣ A * s - 1) (hd : s - 1 ∣ A - 1) :
    A * s ∈ complete31 A M last := by
  have hprod : 0 < A * s := Nat.mul_pos hA ((Nat.zero_le last).trans_lt hs)
  have hmod := (Nat.modEq_of_dvd' (Nat.succ_le_of_lt hprod) hm).symm
  have hcop := Nat.coprime_of_mul_modEq_one s hmod
  have hres := (carmichael_completion_euclid hM hcop hA ((Nat.zero_le last).trans_lt hs)).mp hm
  have he : s % M = carmichaelInverseResidue A M :=
    (show s % M = carmichaelInverseResidue A M % M from hres).trans
      (Nat.mod_eq_of_lt (carmichaelInverseResidue_lt A hM))
  have hsb : s ≤ 3215031751 / A := (Nat.le_div_iff_mul_le hA).mpr (by rwa [mul_comm])
  have hlow : last / M ≤ s / M := Nat.div_le_div_right hs.le
  have hupp : s / M ≤ 3215031751 / A / M := Nat.div_le_div_right hsb
  unfold complete31
  rw [ite_eq_left hcop]
  apply List.mem_map.mpr
  refine ⟨s, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨s / M, ?_, he ▸ Nat.mod_add_div s M⟩, ?_⟩, rfl⟩
  · rw [List.mem_range'_1, Nat.add_sub_of_le (hlow.trans (hupp.trans (Nat.le_succ _)))]
    exact ⟨hlow, Nat.lt_succ_of_le hupp⟩
  · simp only [decide_eq_true hs, decide_eq_true hb, decide_eq_true hd, Bool.and_self]

/-- The three-factor scan leaves a single product. -/
private theorem three31_eq : three31 = [5481451] := by decide +kernel

/-- The four-factor scan leaves no products. -/
private theorem four31_eq : four31 = [] := by decide +kernel

/-- Base six rejects the remaining product. -/
private theorem rejects31 : PrimeTest.strongMillerRabinWithBase 5481451 6 = false := by
  decide +kernel

/-- The range and signature tests place the factor in the verified supply. -/
private theorem mem_candidates31 {q : ℕ} (hq : 31 < q) (hb : q ≤ 10183) (ho : q % 2 = 1)
    (hsig :
      [6, 10, 15, 47, 83].map (PrimeTest.localOrderSignature q) =
        [6, 10, 15, 47, 83].map (PrimeTest.localOrderSignature 31)) :
    q ∈ candidates31 := by
  have h : q ∈ supply31 32 10152 := by
    apply List.mem_filter.mpr
    exact
      ⟨List.mem_range'_1.mpr ⟨hq, Nat.lt_succ_of_le hb⟩, by
        rw [beq_iff_eq.mpr ho, beq_iff_eq.mpr hsig, Bool.and_self]⟩
  rw [supply31_eq] at h
  exact h

/-- Every listed later factor is at least 151. -/
private theorem candidates31_ge {q : ℕ} (hq : q ∈ candidates31) : 151 ≤ q :=
  of_decide_eq_true
    (List.all_eq_true.mp (by decide : candidates31.all (fun q ↦ decide (151 ≤ q)) = true) q hq)

/-- The product bound leaves only two or three prefix factors; both cases feed the scans. -/
private theorem completes31_of_prefix {P : Finset ℕ} {n : ℕ} (hp : 31 ∈ P) (hcard : 2 ≤ P.card)
    (hm : n ∈ carmichaelCompletions P 3215031751) (hkeep : ∀ q ∈ P.erase 31, q ∈ candidates31) :
    n ∈ three31 ∨ n ∈ four31 := by
  let R := P.erase 31
  have hP : insert 31 R = P := Finset.insert_erase hp
  have hRcard : R.card = P.card - 1 := Finset.card_erase_of_mem hp
  have hRpos : 0 < R.card := hRcard ▸ Nat.sub_pos_of_lt hcard
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hRpos
  have haP := Finset.mem_of_mem_erase ha
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨hD, hb, hlcm, hgt, hprime⟩ := Finset.mem_filter.mp hd
  have hdiv := (Nat.mem_divisors.mp (pairedDivisors_eq _ ▸ hD)).1
  have hcap : R.card < 3 := by
    apply lt_of_not_ge
    intro h
    have hprod : 151 ^ 3 ≤ ∏ q ∈ R, q :=
      calc
        151 ^ 3 ≤ 151 ^ R.card := pow_le_pow_right₀ (by decide) h
        _ = ∏ q ∈ R, 151 := (Finset.prod_const _).symm
        _ ≤ _ := Finset.prod_le_prod fun q hq ↦ candidates31_ge (hkeep q hq)
    have he : (∏ q ∈ R, q) * 31 = ∏ q ∈ P, q := Finset.prod_erase_mul _ _ hp
    have hbound : (151 ^ 3 * 31) * 151 ≤ 3215031751 :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right 31 hprod)
            ((candidates31_ge (hkeep a ha)).trans (hgt a haP).le)).trans
        (he ▸ hb)
    exact (by decide : ¬(((151 : ℕ) ^ 3 * 31) * 151 ≤ 3215031751)) hbound
  have hshape : R.card = 1 ∨ R.card = 2 :=
    (show ∀ k : Fin 3, 0 < k.val → k.val = 1 ∨ k.val = 2 by decide) ⟨_, hcap⟩ hRpos
  rcases hshape with h1 | h2
  · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1
    have hqR : q ∈ R := hq ▸ Finset.mem_singleton_self q
    have hqP := Finset.mem_of_mem_erase hqR
    have hqne := (Finset.mem_erase.mp hqR).1
    have hpq : P = {31, q} := by rw [← hP, hq]
    have hprod : (∏ x ∈ P, x) = 31 * q := by
      rw [hpq, Finset.prod_insert (by simpa only [Finset.mem_singleton] using hqne.symm),
        Finset.prod_singleton]
    have hmod : P.lcm (fun x ↦ x - 1) = (30 : ℕ).lcm (q - 1) := by
      rw [hpq, Finset.lcm_insert, Finset.lcm_singleton, normalize_eq, lcm_eq_nat_lcm]
    rw [hprod] at hb hdiv ⊢
    rw [hprod, hmod] at hlcm
    refine Or.inl (List.mem_flatMap.mpr ⟨q, hkeep q hqR, ?_⟩)
    exact
      mem_complete31
        (Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) (candidates31_ge (hkeep q hqR))))
        (Nat.lcm_pos (by decide)
          (Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide) (candidates31_ge (hkeep q hqR)))))
        (hgt q hqP) hb hlcm hdiv
  · obtain ⟨q, r, hne, hqr⟩ := Finset.card_eq_two.mp h2
    have step (q r : ℕ) (hlt : q < r) (he : R = {q, r}) : (∏ a ∈ P, a) * (d + 1) ∈ four31 := by
      have hqR : q ∈ R := he ▸ Finset.mem_insert_self q _
      have hrR : r ∈ R := he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r)
      have hqne := (Finset.mem_erase.mp hqR).1
      have hrne := (Finset.mem_erase.mp hrR).1
      have hqrR : P = {31, q, r} := by rw [← hP, he]
      have hprod : (∏ x ∈ P, x) = 31 * q * r := by
        rw [hqrR,
          Finset.prod_insert
            (by
              simp only [Finset.mem_insert, Finset.mem_singleton, hqne.symm, hrne.symm, or_self,
                not_false_eq_true]),
          Finset.prod_insert (by simpa only [Finset.mem_singleton] using hlt.ne),
          Finset.prod_singleton, mul_assoc]
      have hmod : P.lcm (fun x ↦ x - 1) = ((30 : ℕ).lcm (q - 1)).lcm (r - 1) := by
        simp only [hqrR, Finset.lcm_insert, Finset.lcm_singleton, normalize_eq, lcm_eq_nat_lcm]
        exact (Nat.lcm_assoc _ _ _).symm
      have hb' : 31 * q * r * (d + 1) ≤ 3215031751 := hprod ▸ hb
      have hrlt := hgt r (Finset.mem_of_mem_erase hrR)
      have hrB : 31 * q * r ^ 2 ≤ 3215031751 := by
        rw [pow_two, ← mul_assoc]
        exact (Nat.mul_le_mul_left (31 * q * r) hrlt.le).trans hb'
      have hqpos := lt_of_lt_of_le (by decide : 0 < 151) (candidates31_ge (hkeep q hqR))
      have hrpos := hqpos.trans hlt
      have hM : 0 < ((30 : ℕ).lcm (q - 1)).lcm (r - 1) :=
        Nat.lcm_pos
          (Nat.lcm_pos (by decide)
            (Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide) (candidates31_ge (hkeep q hqR)))))
          (Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide) (candidates31_ge (hkeep r hrR))))
      rw [hprod]
      apply List.mem_flatMap.mpr
      refine
        ⟨q, hkeep q hqR,
          List.mem_flatMap.mpr
            ⟨r, List.mem_filter.mpr ⟨hkeep r hrR, ?_⟩,
              mem_complete31 (Nat.mul_pos (Nat.mul_pos (by decide) hqpos) hrpos) hM hrlt hb'
                (by rwa [← hprod, ← hmod]) (by rwa [← hprod])⟩⟩
      simp only [decide_eq_true hlt, decide_eq_true hrB, Bool.and_self]
    exact
      Or.inr
        ((lt_or_gt_of_ne hne).elim (fun h ↦ step q r h hqr)
          (fun h ↦ step r q h (hqr.trans (Finset.pair_comm _ _))))

/-- Every signature-filtered completion in the branch fails the base-six test. -/
private theorem passing31_rejected {n : ℕ} (hc : Nat.IsCarmichael n)
    (hn : n ∈ carmichaelSignatureBranch [6, 10, 15, 47, 83] 3215031751 31)
    (ha : PrimeTest.strongMillerRabinWithBase n 6 = true) : False := by
  let signature := fun q ↦ [6, 10, 15, 47, 83].map (PrimeTest.localOrderSignature q)
  let C := (Nat.primesLE (3215031751 / 31).sqrt).filter fun q ↦ signature q = signature 31
  obtain ⟨P, hP, hm⟩ := List.mem_flatMap.mp hn
  obtain ⟨ht, hcard⟩ := List.mem_filter.mp hP
  change P ∈ carmichaelPrefixes C 3215031751 (Nat.log2 3215031751 - 1) {31} 31 at ht
  rw [Finset.mem_sort, adaptiveCompletions_eq] at hm
  have hinit : ∀ x ∈ ({31} : Finset ℕ), 31 ≤ x := fun _ hx ↦ (Finset.mem_singleton.mp hx).ge
  obtain ⟨hsub, hmin⟩ := carmichael_prefix_lower hinit (le_refl 31) ht
  have hp := hsub (Finset.mem_singleton_self 31)
  have hkeep (q : ℕ) (hq : q ∈ P.erase 31) : q ∈ candidates31 := by
    obtain ⟨hne, hqP⟩ := Finset.mem_erase.mp hq
    have hlt : 31 < q := lt_of_le_of_ne (hmin q hqP) hne.symm
    have hqC : q ∈ C :=
      (Finset.mem_union.mp (carmichael_prefixes_subset ht hqP)).resolve_left
        (fun h ↦ hne (Finset.mem_singleton.mp h))
    obtain ⟨hqPrime, hsig⟩ := Finset.mem_filter.mp hqC
    have hqB := (Nat.mem_primesLE.mp hqPrime).1
    have hsqrt : Nat.sqrt (3215031751 / 31) = 10183 := by decide +kernel
    rw [hsqrt] at hqB
    have hqD : q ∣ n := by
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hm
      exact (Finset.dvd_prod_of_mem (fun a ↦ a) hqP).trans (dvd_mul_right _ _)
    exact mem_candidates31 hlt hqB (Nat.odd_iff.mp (Odd.of_dvd_nat hc.odd hqD)) hsig
  have he := completes31_of_prefix hp (of_decide_eq_true hcard) hm hkeep
  rw [three31_eq, four31_eq] at he
  obtain h | h := he
  · rw [List.mem_singleton] at h
    rw [h, rejects31] at ha
    exact Bool.noConfusion ha
  · exact List.not_mem_nil h

/-- The bounded first-prime branch at 31 has no Carmichael number passing all five bases. -/
public theorem check_carmichael_branch_31 :
    checkCarmichaelBranch {6, 10, 15, 47, 83} 3215031751 31 = true := by
  have hp : 31 ∈ Nat.primesLE (Nat.sqrt 3215031751) :=
    Nat.mem_primesLE.mpr ⟨Nat.le_sqrt'.mpr (by decide), by decide⟩
  apply checkCarmichaelBranch_of_pass
  intro n hn hpass
  have hn' := (restrictedBranch_eq _ (by decide : 0 < 31)) ▸ hn
  have hc :=
    carmichael_of_mem_search ((mem_carmichaelSearch_iff_branch (by decide)).mpr ⟨31, hp, hn'⟩)
  have hlist (b : ℕ) (hb : b ∈ ([6, 10, 15, 47, 83] : List ℕ)) :
    PrimeTest.strongMillerRabinWithBase n b = true := by
    apply List.all_eq_true.mp hpass b
    rw [Finset.mem_sort]
    simpa only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton] using hb
  have hs := mem_carmichaelSignatureBranch [6, 10, 15, 47, 83] hp (by decide) hn hlist
  exact (passing31_rejected hc hs (hlist 6 List.mem_cons_self)).elim

end PseudoPrime.PrimeTest.MillerRabin.AGP
