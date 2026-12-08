/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.LeastPassingCarmichael

/-! # Certificate for the bounded branch with least prime factor 151 -/

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- Scan the quotient of the final factor predecessor in the three-factor case. -/
private def thirdCandidates (q : ℕ) : List (ℕ × ℕ) :=
  if q % 2 == 1 then
    (List.range' 1 150).filterMap fun k ↦
      let A := 151 * q
      let s := (A - 1) / k + 1
      let n := A * s
      if
          (A - 1) % k == 0 && q < s && s % 2 == 1 && n ≤ 3215031751 && (n - 1) % 150 == 0 &&
            (n - 1) % (q - 1) == 0 then
        some (q, s)
      else none
  else []

/-- Every ordered three-factor Carmichael number within the bound yields a listed pair. -/
private theorem thirdCandidates_complete {q s : ℕ} (hq : 151 < q) (hqs : q < s) (hqp : q.Prime)
    (hsp : s.Prime) (hb : 151 * q * s ≤ 3215031751) (hc : Nat.IsCarmichael (151 * q * s)) :
    (q, s) ∈ (List.range' 152 4463).flatMap thirdCandidates := by
  have hqbound : q < 4615 := by
    apply lt_of_not_ge
    intro h
    exact
      (by decide : ¬(151 * 4615 * 4615 ≤ (3215031751 : ℕ)))
        ((Nat.mul_le_mul (Nat.mul_le_mul_left 151 h) (h.trans hqs.le)).trans hb)
  have hpD : 151 ∣ 151 * q * s := (dvd_mul_right 151 q).trans (dvd_mul_right _ s)
  have hqD : q ∣ 151 * q * s := (dvd_mul_left q 151).trans (dvd_mul_right _ s)
  have hsD : s ∣ 151 * q * s := dvd_mul_left s (151 * q)
  have hqo := Nat.odd_iff.mp (Odd.of_dvd_nat hc.odd hqD)
  have hso := Nat.odd_iff.mp (Odd.of_dvd_nat hc.odd hsD)
  have hp := hc.prime_sub_one_dvd (by decide : Nat.Prime 151) hpD
  have hqd := hc.prime_sub_one_dvd hqp hqD
  obtain ⟨k, hk⟩ := carmichael_last_prime_dvd hc hsp
  have hkpos : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, mul_zero] at hk
    exact
      (Nat.sub_ne_zero_of_lt ((by decide : 1 < 151 * 152).trans_le (Nat.mul_le_mul_left _ hq))) hk
  have hkmax : k < 151 := by
    apply lt_of_not_ge
    intro h
    have hprod : 151 * q ≤ (s - 1) * k := by
      rw [mul_comm 151 q]
      exact Nat.mul_le_mul (Nat.le_sub_one_of_lt hqs) h
    rw [← hk] at hprod
    exact (Nat.not_le_of_lt (Nat.sub_lt (Nat.mul_pos (by decide) hqp.pos) (by decide))) hprod
  have hs : (151 * q - 1) / k + 1 = s := by
    rw [hk, Nat.mul_div_cancel _ hkpos, Nat.sub_add_cancel hsp.one_lt.le]
  apply List.mem_flatMap.mpr
  refine ⟨q, List.mem_range'_1.mpr ⟨hq, hqbound⟩, ?_⟩
  unfold thirdCandidates
  rw [ite_eq_left (beq_iff_eq.mpr hqo)]
  apply List.mem_filterMap.mpr
  refine ⟨k, List.mem_range'_1.mpr ⟨hkpos, hkmax⟩, ?_⟩
  dsimp only
  have hmod := Nat.mod_eq_zero_of_dvd (show k ∣ 151 * q - 1 from hk ▸ dvd_mul_left k (s - 1))
  simp only [hs, hmod, hqs, hso, hb, Nat.mod_eq_zero_of_dvd hp, Nat.mod_eq_zero_of_dvd hqd,
    beq_self_eq_true, decide_true, Bool.and_self, ite_true]

/-- The bounded arithmetic scan yields exactly these candidate pairs. -/
private theorem thirdCandidates_eq :
    (List.range' 152 4463).flatMap thirdCandidates =
      [(211, 541), (301, 45451), (301, 15151), (301, 451), (311, 11741), (331, 3571), (341, 2711),
        (451, 34051), (481, 8071), (601, 18151), (601, 751), (701, 1451), (751, 28351),
        (751, 12601), (751, 8101), (751, 2101), (751, 1351), (1151, 2201), (1351, 10201),
        (2101, 7051), (3151, 3901)] := by
  decide +kernel

/-- Trial divisors used to reject composite entries in the candidate list. -/
private def trialDivisors : List ℕ :=
  [7, 11, 13, 17, 23, 31, 47, 59, 101, 109]

/-- Return true when a listed divisor is a proper divisor of the input. -/
private def hasTrialDivisor (m : ℕ) : Bool :=
  trialDivisors.any fun d ↦ d < m && m % d == 0

/-- A prime has no proper divisor from the trial list. -/
private theorem hasTrialDivisor_false {m : ℕ} (hm : m.Prime) : hasTrialDivisor m = false := by
  cases he : hasTrialDivisor m
  · rfl
  · obtain ⟨d, hd, ht⟩ := List.any_eq_true.mp he
    have hne : d ≠ 1 :=
      of_decide_eq_true
        (List.all_eq_true.mp (by decide : trialDivisors.all (fun x ↦ decide (x ≠ 1)) = true) d hd)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    exact ((hm.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero ht.2)).elim hne ht.1.ne).elim

/-- Check whether a pair reaches the bound, has a composite factor, or fails a base. -/
private def checkThirdPair (pair : ℕ × ℕ) : Bool :=
  let (q, s) := pair
  let n := 151 * q * s
  decide (3215031751 ≤ n) || hasTrialDivisor q || hasTrialDivisor s ||
    !([6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase n))

/-- Every listed pair satisfies at least one condition of the certificate. -/
private theorem checkThirdPairs :
    ((List.range' 152 4463).flatMap thirdCandidates).all checkThirdPair = true := by
  rw [thirdCandidates_eq]
  decide +kernel

/-- A passing three-factor Carmichael number starting at 151 reaches the bound. -/
private theorem threeFactor151 {q s : ℕ} (hq : 151 < q) (hqs : q < s) (hqp : q.Prime)
    (hsp : s.Prime) (hb : 151 * q * s ≤ 3215031751) (hc : Nat.IsCarmichael (151 * q * s))
    (hpass :
      ∀ b ∈ ([6, 10, 15, 47, 83] : List ℕ),
        PrimeTest.strongMillerRabinWithBase (151 * q * s) b = true) :
    151 * q * s = 3215031751 := by
  have h :=
    List.all_eq_true.mp checkThirdPairs (q, s) (thirdCandidates_complete hq hqs hqp hsp hb hc)
  simp only [checkThirdPair, hasTrialDivisor_false hqp, hasTrialDivisor_false hsp,
    List.all_eq_true.mpr hpass, Bool.not_true, Bool.or_false] at h
  exact Nat.le_antisymm hb (of_decide_eq_true h)

/-- Scan fourth factors using the size bound and Korselt divisibility. -/
private def fourthCandidates (q r : ℕ) : List ℕ :=
  let A := 151 * q * r
  (List.range' (r + 1) (3215031751 / A - r)).filter fun s ↦
    s % 2 == 1 && (A * s - 1) % 150 == 0 && (A * s - 1) % (q - 1) == 0 &&
      (A * s - 1) % (r - 1) == 0 &&
      (A - 1) % (s - 1) == 0

/-- Combine the third and fourth factor candidates for a fixed second factor. -/
private def fourFactorCandidates (q : ℕ) : List (ℕ × ℕ) :=
  if q % 2 == 1 then
    ((List.range' (q + 1) ((3215031751 / (151 * q)).sqrt - q)).filter (fun r ↦ r % 2 == 1)).flatMap
      fun r ↦ (fourthCandidates q r).map (r, ·)
  else []

/-- The size and divisibility conditions put the ordered pair in the scan. -/
private theorem mem_fourFactorCandidates {q r s : ℕ} (hqr : q < r) (hrs : r < s)
    (hb : 151 * q * r * s ≤ 3215031751) (hq : 0 < q) (hqo : q % 2 = 1) (hro : r % 2 = 1)
    (hso : s % 2 = 1) (hp : 150 ∣ 151 * q * r * s - 1) (hdq : q - 1 ∣ 151 * q * r * s - 1)
    (hdr : r - 1 ∣ 151 * q * r * s - 1) (hds : s - 1 ∣ 151 * q * r - 1) :
    (r, s) ∈ fourFactorCandidates q := by
  have hA : 0 < 151 * q := Nat.mul_pos (by decide) hq
  have hr : r ≤ (3215031751 / (151 * q)).sqrt := by
    apply Nat.le_sqrt'.mpr
    apply (Nat.le_div_iff_mul_le hA).mpr
    rw [mul_comm, pow_two, ← mul_assoc]
    exact (Nat.mul_le_mul_left (151 * q * r) hrs.le).trans hb
  have hs : s ≤ 3215031751 / (151 * q * r) :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos hA (hq.trans hqr))).mpr (by rwa [mul_comm])
  have hrange {a b x : ℕ} (hax : a < x) (hxb : x ≤ b) : x ∈ List.range' (a + 1) (b - a) := by
    rw [List.mem_range'_1]
    exact
      ⟨Nat.succ_le_of_lt hax, by
        rw [Nat.add_right_comm, Nat.add_sub_of_le (hax.le.trans hxb)]
        exact Nat.lt_succ_of_le hxb⟩
  unfold fourFactorCandidates
  rw [ite_eq_left (beq_iff_eq.mpr hqo)]
  apply List.mem_flatMap.mpr
  refine ⟨r, List.mem_filter.mpr ⟨hrange hqr hr, beq_iff_eq.mpr hro⟩, ?_⟩
  apply List.mem_map.mpr
  refine ⟨s, List.mem_filter.mpr ⟨hrange hrs hs, ?_⟩, rfl⟩
  simp only [beq_iff_eq, Bool.and_eq_true, hso, Nat.mod_eq_zero_of_dvd hp,
    Nat.mod_eq_zero_of_dvd hdq, Nat.mod_eq_zero_of_dvd hdr, Nat.mod_eq_zero_of_dvd hds, and_self]

/-- The four-factor scan leaves one arithmetic candidate. -/
private theorem fourFactorCandidates_eq :
    (List.range' 152 126).flatMap (fun q ↦ (fourFactorCandidates q).map (q, ·)) =
      [(181, 271, 301)] := by
  decide +kernel

/-- The only arithmetic candidate has a composite fourth factor. -/
private theorem fourFactorsImpossible {q r s : ℕ} (hq : 151 < q) (hqr : q < r) (hrs : r < s)
    (hb : 151 * q * r * s ≤ 3215031751) (hsPrime : s.Prime) (hqo : q % 2 = 1) (hro : r % 2 = 1)
    (hso : s % 2 = 1) (hp : 150 ∣ 151 * q * r * s - 1) (hdq : q - 1 ∣ 151 * q * r * s - 1)
    (hdr : r - 1 ∣ 151 * q * r * s - 1) (hds : s - 1 ∣ 151 * q * r - 1) : False := by
  have hqmax : q < 278 := by
    apply lt_of_not_ge
    intro h
    have hbound : 151 * 278 * 278 * 278 ≤ 151 * q * r * s :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 151 h) (h.trans hqr.le))
        (h.trans (hqr.trans hrs).le)
    exact (by decide : ¬(151 * 278 * 278 * 278 ≤ (3215031751 : ℕ))) (hbound.trans hb)
  have hm :
    (q, r, s) ∈ (List.range' 152 126).flatMap (fun q ↦ (fourFactorCandidates q).map (q, ·)) :=
    List.mem_flatMap.mpr
      ⟨q, List.mem_range'_1.mpr ⟨hq, hqmax⟩,
        List.mem_map.mpr
          ⟨(r, s),
            mem_fourFactorCandidates hqr hrs hb ((by decide : 0 < 151).trans hq) hqo hro hso hp hdq
              hdr hds,
            rfl⟩⟩
  rw [fourFactorCandidates_eq, List.mem_singleton] at hm
  have he : s = 301 := congrArg (fun a : ℕ × ℕ × ℕ ↦ a.2.2) hm
  exact (by decide +kernel : ¬Nat.Prime 301) (he ▸ hsPrime)

/-- Korselt divisibility excludes four ordered prime factors starting at 151. -/
private theorem fourFactor151 {q r s : ℕ} (hq : 151 < q) (hqr : q < r) (hrs : r < s) (hqp : q.Prime)
    (hrp : r.Prime) (hsp : s.Prime) (hb : 151 * q * r * s ≤ 3215031751) :
    ¬Nat.IsCarmichael (151 * q * r * s) := by
  intro hc
  have hpD : 151 ∣ 151 * q * r * s :=
    ((dvd_mul_right 151 q).trans (dvd_mul_right _ r)).trans (dvd_mul_right _ s)
  have hqD : q ∣ 151 * q * r * s :=
    ((dvd_mul_left q 151).trans (dvd_mul_right _ r)).trans (dvd_mul_right _ s)
  have hrD : r ∣ 151 * q * r * s := (dvd_mul_left r (151 * q)).trans (dvd_mul_right _ s)
  have hsD : s ∣ 151 * q * r * s := dvd_mul_left s (151 * q * r)
  exact
    fourFactorsImpossible hq hqr hrs hb hsp (Nat.odd_iff.mp (Odd.of_dvd_nat hc.odd hqD))
      (Nat.odd_iff.mp (Odd.of_dvd_nat hc.odd hrD)) (Nat.odd_iff.mp (Odd.of_dvd_nat hc.odd hsD))
      (hc.prime_sub_one_dvd (by decide : Nat.Prime 151) hpD) (hc.prime_sub_one_dvd hqp hqD)
      (hc.prime_sub_one_dvd hrp hrD) (carmichael_last_prime_dvd hc hsp)

/-- A nondecreasing list with no duplicates is strictly increasing. -/
private theorem strictFactors {l : List ℕ} (hs : l.Pairwise (· ≤ ·)) (hd : l.Nodup) :
    l.Pairwise (· < ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hs
    obtain ⟨hne, hn⟩ := List.nodup_cons.mp hd
    exact
      List.pairwise_cons.mpr
        ⟨fun b hb ↦ lt_of_le_of_ne (ha b hb) (fun he ↦ hne (he ▸ hb)), ih ht hn⟩

/-- Apply the three-factor and four-factor checks to the ordered prime factor list. -/
private theorem branch151Assemble {n : ℕ} (hc : Nat.IsCarmichael n) (hb : n ≤ 3215031751)
    (hmem : 151 ∈ n.primeFactorsList) (hmin : ∀ q ∈ n.primeFactors, 151 ≤ q)
    (hpass : ∀ b ∈ ([6, 10, 15, 47, 83] : List ℕ), PrimeTest.strongMillerRabinWithBase n b = true)
    (three :
      ∀ {q s : ℕ},
        151 < q →
          q < s →
          q.Prime →
          s.Prime →
          151 * q * s ≤ 3215031751 →
          Nat.IsCarmichael (151 * q * s) →
          (∀ b ∈ ([6, 10, 15, 47, 83] : List ℕ),
            PrimeTest.strongMillerRabinWithBase (151 * q * s) b = true) →
          151 * q * s = 3215031751)
    (four :
      ∀ {q r s : ℕ},
        151 < q →
          q < r →
          r < s →
          q.Prime →
          r.Prime → s.Prime → 151 * q * r * s ≤ 3215031751 → ¬Nat.IsCarmichael (151 * q * r * s)) :
    n = 3215031751 := by
  have hprod : 151 ^ n.primeFactors.card ≤ n := by
    calc
      151 ^ n.primeFactors.card = ∏ q ∈ n.primeFactors, 151 := (Finset.prod_const _).symm
      _ ≤ ∏ q ∈ n.primeFactors, q := Finset.prod_le_prod hmin
      _ = n := Nat.prod_primeFactors_of_squarefree hc.squarefree
  have hcap : n.primeFactors.card < 5 := by
    apply lt_of_not_ge
    intro h
    have hp : 151 ^ 5 ≤ 151 ^ n.primeFactors.card := pow_le_pow_right₀ (by decide) h
    exact (by decide : ¬(151 ^ 5 ≤ (3215031751 : ℕ))) (hp.trans (hprod.trans hb))
  have hnd := hc.squarefree.nodup_primeFactorsList
  have hlen : n.primeFactorsList.length = n.primeFactors.card := by
    rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup hnd]
  have hstrict := strictFactors (Nat.primeFactorsList_sorted n).pairwise hnd
  have hpm : ∀ p ∈ n.primeFactorsList, p.Prime := fun _ hp ↦ Nat.prime_of_mem_primeFactorsList hp
  have heq := Nat.prod_primeFactorsList (Nat.ne_of_gt (Nat.zero_lt_of_lt hc.two_lt))
  have hfirst {p : ℕ} {l : List ℕ} (hl : n.primeFactorsList = p :: l) : p = 151 := by
    have hp : p ∈ n.primeFactors :=
      Nat.toFinset_factors n ▸ List.mem_toFinset.mpr (hl ▸ List.mem_cons_self)
    apply Nat.le_antisymm ?_ (hmin p hp)
    rw [hl, List.mem_cons] at hmem
    exact hmem.elim (fun h ↦ h.ge) (fun h ↦ ((List.pairwise_cons.mp (hl ▸ hstrict)).1 151 h).le)
  have hcases : n.primeFactorsList.length = 3 ∨ n.primeFactorsList.length = 4 := by
    rw [hlen]
    exact
      (show ∀ k : Fin 5, 3 ≤ k.val → k.val = 3 ∨ k.val = 4 from by decide) ⟨_, hcap⟩
        hc.three_le_card_primeFactors
  rcases hcases with h | h
  · obtain ⟨p, q, s, hl⟩ := List.length_eq_three.mp h
    have hq := hpm q (hl ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hs := hpm s (hl ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hps := hfirst hl
    subst p
    rw [hl] at hstrict
    obtain ⟨hf, ht⟩ := List.pairwise_cons.mp hstrict
    simp only [hl, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc] at heq
    subst n
    exact
      three (hf q List.mem_cons_self) ((List.pairwise_cons.mp ht).1 s List.mem_cons_self) hq hs hb
        hc hpass
  · obtain ⟨p, q, r, s, hl⟩ := List.length_eq_four.mp h
    have hq := hpm q (hl ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hr := hpm r (hl ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hs :=
      hpm s
        (hl ▸
          List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hps := hfirst hl
    subst p
    rw [hl] at hstrict
    obtain ⟨hf, ht⟩ := List.pairwise_cons.mp hstrict
    obtain ⟨hg, hu⟩ := List.pairwise_cons.mp ht
    simp only [hl, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc] at heq
    subst n
    exact
      (four (hf q List.mem_cons_self) (hg r List.mem_cons_self)
          ((List.pairwise_cons.mp hu).1 s List.mem_cons_self) hq hr hs hb hc).elim

/-- A bounded Carmichael number with least prime factor 151 passing these five bases
equals 3215031751 by the three-factor scan and four-factor exclusion. -/
public theorem passing_carmichael_of_least_151 {n : ℕ} (hc : Nat.IsCarmichael n)
    (hb : n ≤ 3215031751) (hmem : 151 ∈ n.primeFactorsList) (hmin : ∀ q ∈ n.primeFactors, 151 ≤ q)
    (hpass : ∀ b ∈ ([6, 10, 15, 47, 83] : List ℕ), PrimeTest.strongMillerRabinWithBase n b = true) :
    n = 3215031751 :=
  branch151Assemble hc hb hmem hmin hpass threeFactor151 fourFactor151

/-- The branch at 151 meets the bounded five-base check used in the pruned
minimality criterion. Recover the least prime factor from branch membership. -/
public theorem check_carmichael_branch_151 :
    checkCarmichaelBranch {6, 10, 15, 47, 83} 3215031751 151 = true := by
  apply checkCarmichaelBranch_of_pass
  intro m hm hpass
  rw [restrictedBranch_eq _ (by decide : 0 < 151)] at hm
  have hs :=
    (mem_carmichaelSearch_iff_branch (by decide)).mpr
      ⟨151, Nat.mem_primesLE.mpr ⟨Nat.le_sqrt'.mpr (by decide), by decide⟩, hm⟩
  obtain ⟨hc, hb⟩ := mem_carmichaelSearch_iff.mp hs
  have hp : Nat.Prime 151 := by decide
  have hd := (carmichael_branch_dvd_cube hp.pos hm).1
  have he :=
    passing_carmichael_of_least_151 hc hb
      (Nat.mem_primeFactorsList'.mpr ⟨hp, hd, Nat.ne_of_gt (Nat.zero_lt_of_lt hc.two_lt)⟩)
      (fun q hq ↦
        carmichael_branch_prime_ge hp hm (Nat.prime_of_mem_primeFactors hq)
          (Nat.dvd_of_mem_primeFactors hq))
      (fun b hb ↦
        List.all_eq_true.mp hpass b
          (by
            rw [Finset.mem_sort]
            simpa only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
              Finset.mem_singleton] using hb))
  exact he.ge

end PseudoPrime.PrimeTest.MillerRabin.AGP
