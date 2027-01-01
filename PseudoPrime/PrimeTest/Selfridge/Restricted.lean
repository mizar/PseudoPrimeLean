/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.NumberTheory.JacobiWitness.Smaller
public import PseudoPrime.PrimeTest.Selfridge.Wheel30
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

/-!
# Primes, nine and fifteen suffice for factor-detecting Selfridge search

For odd nonsquares the classical minimum is below three times the input. Its only
possible composite values are nine and fifteen. The three candidate sets therefore
have the same least stop, including proper factors. The finite list scans specify
the order for comparison with the constant-space wheel iterator.
-/

@[expose] public section

namespace PseudoPrime.PrimeTest

/-- Restrict the classical odd magnitudes to primes and the two possible composite minima.
This predicate keeps the factor-detecting stopping rule unchanged. -/
def isPrimeOrExceptional (i : ℕ) : Prop :=
  isClassicalCandidate i ∧ (i.Prime ∨ i = 9 ∨ i = 15)

/-- For an odd nonsquare, the first classical stop survives the restriction.
The composite classification applies because no earlier classical candidate stopped. -/
theorem firstStop_isPrimeOrExceptional {n : ℕ} (hn : Odd n) (hns : ¬IsSquare n)
    (hc : (FirstStopNeOneSet isClassicalCandidate n).Nonempty) :
    firstStopNeOne isClassicalCandidate n hc ∈ FirstStopNeOneSet isPrimeOrExceptional n := by
  have hit := firstStopNeOne_mem isClassicalCandidate n hc
  refine ⟨⟨hit.1, ?_⟩, hit.2⟩
  apply or_iff_not_imp_left.mpr
  intro hcomp
  exact
    classicalNeOne_composite_9_15 hn.pos hn hns hit.1.2.pos hcomp hit
      (fun _ hlt ↦ not_mem_firstStopNeOneSet_of_lt isClassicalCandidate n hc hlt)

/-- The restricted and classical minima agree on odd nonsquares.
Use the retained minimum for one inequality and candidate inclusion for the other. -/
theorem firstStop_restricted_eq_classical {n : ℕ} (hn : Odd n) (hns : ¬IsSquare n)
    (hr : (FirstStopNeOneSet isPrimeOrExceptional n).Nonempty)
    (hc : (FirstStopNeOneSet isClassicalCandidate n).Nonempty) :
    firstStopNeOne isPrimeOrExceptional n hr = firstStopNeOne isClassicalCandidate n hc := by
  have hit := firstStopNeOne_mem isPrimeOrExceptional n hr
  exact
    Nat.le_antisymm (firstStopNeOne_le _ _ hr (firstStop_isPrimeOrExceptional hn hns hc))
      (firstStopNeOne_le _ _ hc ⟨hit.1.1, hit.2⟩)

/-- When the smaller Jacobi witness is three, five or fifteen suffices.
If five has symbol one, multiplicativity supplies fifteen, which cannot be a multiple of n. -/
private theorem stop_of_three {n : ℕ} (hn : Odd n) (h : 5 < n) (h3 : jacobiSym n 3 = -1) :
    ∃ i ∈ FirstStopNeOneSet isClassicalCandidate n, i < 3 * n := by
  by_cases h5 : jacobiSym n 5 = 1
  · have hd : ¬n ∣ 15 := by
      intro hdiv
      rcases Internal.eq_1_or_3_or_5_or_15_of_dvd_15 hn.pos hdiv with rfl | rfl | rfl | rfl
      · exact (by decide : ¬5 < 1) h
      · exact (by decide : ¬5 < 3) h
      · exact Nat.lt_irrefl _ h
      · have hz : jacobiSym ((15 : ℕ) : ℤ) 3 = 0 :=
          NumberTheory.jacobi_eq_zero_iff_not_coprime.mpr (by decide)
        exact (by decide : (0 : ℤ) ≠ -1) (hz.symm.trans h3)
    refine ⟨15, ⟨⟨by decide, by decide⟩, hd, ?_⟩, Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 3)⟩
    rw [jacobi_selfridgeD (by decide) hn, show 15 = 3 * 5 by decide,
      jacobiSym.mul_right' _ (by decide) (by decide), h3, h5]
    decide
  · refine
      ⟨5, ⟨⟨le_rfl, by decide⟩, Nat.not_dvd_of_pos_of_lt (by decide) h, ?_⟩,
        Nat.lt_of_lt_of_le h (Nat.le_mul_of_pos_left n (by decide))⟩
    rwa [jacobi_selfridgeD (by decide) hn]

/-- Every odd nonsquare at most five has a classical stop below three times the input.
One is a square. The two remaining inputs stop at five and seven, respectively. -/
private theorem small_classical_stop {n : ℕ} (hn : Odd n) (hns : ¬IsSquare n) (h : n ≤ 5) :
    ∃ i ∈ FirstStopNeOneSet isClassicalCandidate n, i < 3 * n := by
  interval_cases n <;> norm_num only [Nat.odd_iff, Nat.reduceMod] at hn
  · exact False.elim (hns ⟨1, rfl⟩)
  · exact ⟨5, ⟨⟨le_rfl, by decide⟩, by decide, Internal.jacobiSym_five_three_ne_one⟩, by decide⟩
  · exact
      ⟨7, ⟨⟨by decide, by decide⟩, by decide, Internal.jacobiSym_neg_seven_five_ne_one⟩, by decide⟩

/-- For each odd nonsquare, a classical factor-detecting stop occurs below 3*n.
An odd prime witness below n works directly unless it is three. The small cases close the gap. -/
theorem classical_stop_lt_three_mul {n : ℕ} (hn : Odd n) (hns : ¬IsSquare n) :
    ∃ i ∈ FirstStopNeOneSet isClassicalCandidate n, i < 3 * n := by
  by_cases hs : n ≤ 5
  · exact small_classical_stop hn hns hs
  have h := Nat.gt_of_not_le hs
  obtain ⟨q, hp, ho, hq, hj⟩ :=
    NumberTheory.exists_smaller_jacobi_neg_one_nonsquare hn (Nat.lt_trans (by decide) h) hns
  by_cases he : q = 3
  · exact stop_of_three hn h (he ▸ hj)
  refine
    ⟨q,
      ⟨⟨Internal.oddPrime_ge_five_of_ne_three hp ho he, ho⟩, Nat.not_dvd_of_pos_of_lt hp.pos hq,
        ?_⟩,
      hq.trans_le (Nat.le_mul_of_pos_left n (by decide))⟩
  rw [jacobi_selfridgeD ho hn, hj]
  decide

/-- The reduced candidates are retained by Wheel30.
Primes use the prefix and residue calculation. Both exceptions belong to the prefix. -/
theorem restricted_mem_wheel30 {i : ℕ} (hi : isPrimeOrExceptional i) :
    isWheel30NeOneCandidate i := by
  rcases hi with ⟨⟨h5, ho⟩, hp | rfl | rfl⟩
  · exact prime_mem_wheel30NeOneCandidate hp ho h5
  · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))

/-- For an odd nonsquare the reduced and wheel searches share the same minimum.
The wheel retains the reduced minimum, and every wheel candidate is classical. -/
theorem firstStop_restricted_eq_wheel30 {n : ℕ} (hn : Odd n) (hns : ¬IsSquare n)
    (hr : (FirstStopNeOneSet isPrimeOrExceptional n).Nonempty)
    (hw : (FirstStopNeOneSet isWheel30NeOneCandidate n).Nonempty) :
    firstStopNeOne isPrimeOrExceptional n hr = firstStopNeOne isWheel30NeOneCandidate n hw := by
  have h := firstStopNeOne_mem _ _ hw
  have hit : firstStopNeOne _ _ hw ∈ FirstStopNeOneSet isClassicalCandidate n :=
    ⟨isWheel30NeOneCandidate_isClassical h.1, h.2⟩
  have hc : (FirstStopNeOneSet isClassicalCandidate n).Nonempty := ⟨_, hit⟩
  have hi := firstStopNeOne_mem _ _ hr
  apply Nat.le_antisymm
  · rw [firstStop_restricted_eq_classical hn hns hr hc]
    exact firstStopNeOne_le _ _ hc hit
  exact firstStopNeOne_le _ _ hw ⟨restricted_mem_wheel30 hi.1, hi.2⟩

/-- Rewrite leastness of an inhabited stopping set in order-theoretic form.
This packages membership and the lower bound for comparison with a bounded search. -/
private theorem least_stop {C : ℕ → Prop} {n : ℕ} (h : (FirstStopNeOneSet C n).Nonempty) :
    IsLeast (FirstStopNeOneSet C n) (firstStopNeOne C n h) := by
  exact ⟨firstStopNeOne_mem _ _ h, fun _ hi ↦ firstStopNeOne_le _ _ h hi⟩

/-- Every odd nonsquare has a common first stop below 3*n for all three candidate lists.
The bounded classical witness supplies existence. Its least stop survives both restrictions. -/
theorem common_stop_lt_three_mul {n : ℕ} (hn : Odd n) (hns : ¬IsSquare n) :
    ∃ i < 3 * n,
      IsLeast (FirstStopNeOneSet isClassicalCandidate n) i ∧
        IsLeast (FirstStopNeOneSet isWheel30NeOneCandidate n) i ∧
        IsLeast (FirstStopNeOneSet isPrimeOrExceptional n) i := by
  obtain ⟨j, hj, hjlt⟩ := classical_stop_lt_three_mul hn hns
  have hc : (FirstStopNeOneSet isClassicalCandidate n).Nonempty := ⟨j, hj⟩
  have hit := firstStop_isPrimeOrExceptional hn hns hc
  have hr : (FirstStopNeOneSet isPrimeOrExceptional n).Nonempty := ⟨_, hit⟩
  have hw : (FirstStopNeOneSet isWheel30NeOneCandidate n).Nonempty :=
    ⟨_, restricted_mem_wheel30 hit.1, hit.2⟩
  refine ⟨_, (firstStopNeOne_le _ _ hc hj).trans_lt hjlt, least_stop hc, ?_⟩
  rw [← firstStop_restricted_eq_classical hn hns hr hc]
  exact ⟨(firstStop_restricted_eq_wheel30 hn hns hr hw).symm ▸ least_stop hw, least_stop hr⟩

/-- The BigNat unit-discriminant test on the positive magnitude i.
Its negative branch checks the successor since the signed discriminant is -i. -/
def unitSkip (n i : ℕ) : Prop :=
  if i % 4 = 3 then (i + 1) % n = 0 else i % n = 1

/-- The unit shortcut only skips Jacobi-one candidates.
For odd i, both unsigned branches imply the signed congruence D = 1 modulo n. -/
theorem unitSkip_jacobi {n i : ℕ} (hn : 1 < n) (hi : Odd i) (hs : unitSkip n i) :
    jacobiSym (selfridgeD i) n = 1 := by
  refine (jacobiSym.mod_left' ?_).trans (jacobiSym.one_left n)
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hi) with h1 | h3
  · rw [unitSkip,
      ite_eq_right
        (by
          rw [h1]; decide)] at hs
    have he := hs.trans (Nat.mod_eq_of_lt hn).symm
    rw [selfridgeD_of_mod_four_eq_one h1, ← Int.natCast_emod, he, Int.natCast_emod, Int.natCast_one]
  · rw [unitSkip, ite_eq_left h3] at hs
    have he : (↑(i + 1 : ℕ) : ℤ) ≡ 0 [ZMOD (n : ℤ)] := by
      rw [Int.ModEq, ← Int.natCast_emod, hs, Int.natCast_zero, Int.zero_emod]
    rw [selfridgeD_of_mod_four_eq_three h3]
    simpa only [Int.natCast_add, Int.natCast_one, zero_sub, add_sub_cancel_left] using
      (he.sub_right (i : ℤ)).symm.eq

/-- A multiple of a nontrivial modulus has Jacobi symbol zero.
The gcd of the signed discriminant and n is the gcd of the two magnitudes. -/
theorem jacobi_selfridgeD_zero_of_dvd {n i : ℕ} (hn : 1 < n) (hd : n ∣ i) :
    jacobiSym (selfridgeD i) n = 0 := by
  refine jacobiSym.eq_zero_iff.mpr ⟨(Nat.zero_lt_one.trans hn).ne', ?_⟩
  rw [Int.gcd_eq_natAbs, selfridgeD_natAbs, Int.natAbs_natCast, Nat.gcd_eq_right_iff_dvd.mpr hd]
  exact hn.ne'

/-- The arithmetic stopping condition in selfridge_scan for candidate predicate C.
The upper limit is strict. A proper factor stops the search even though it returns no parameter. -/
def screenedStops (C : ℕ → Prop) (n : ℕ) : Set ℕ :=
  {i |
    C i ∧
      i < 3 * n ∧
      i ≠ n ∧
      ¬unitSkip n i ∧
      jacobiSym (selfridgeD i) n ≠ 1 ∧ (jacobiSym (selfridgeD i) n ≠ 0 ∨ Nat.gcd i n ≠ n)}

/-- For n greater than one and odd candidates, the BigNat guards enforce exactly the bounded
factor-detecting rule. A zero symbol stops only if the gcd is a proper factor. -/
theorem screened_iff {C : ℕ → Prop} {n i : ℕ} (hn : 1 < n) (hc : ∀ j, C j → Odd j) :
    i ∈ screenedStops C n ↔ i ∈ FirstStopNeOneSet C n ∧ i < 3 * n := by
  constructor
  · rintro ⟨hi, hlt, _, _, hj, hg⟩
    refine ⟨⟨hi, ?_, hj⟩, hlt⟩
    exact fun hd ↦
      hg.elim (fun hz ↦ hz (jacobi_selfridgeD_zero_of_dvd hn hd))
        (fun hne ↦ hne (Nat.gcd_eq_right_iff_dvd.mpr hd))
  · rintro ⟨⟨hi, hd, hj⟩, hlt⟩
    exact
      ⟨hi, hlt, fun he ↦ hd (he.symm ▸ dvd_refl n), fun hs ↦ hj (unitSkip_jacobi hn (hc i hi) hs),
        hj, Or.inr (fun hg ↦ hd (Nat.gcd_eq_right_iff_dvd.mp hg))⟩

/-- Test the restricted classical candidates: primes from five, nine and fifteen.
This Boolean predicate lets the finite comparison run without an unbounded search. -/
def primeOrExceptional (i : ℕ) : Bool :=
  classicalCandidate i && decide (i.Prime ∨ i = 9 ∨ i = 15)

/-- The Boolean restriction exactly implements the reduced candidate set.
The classical test already enforces the lower bound and parity. -/
theorem primeOrExceptional_iff {i : ℕ} : primeOrExceptional i = true ↔ isPrimeOrExceptional i := by
  rw [primeOrExceptional, Bool.and_eq_true, classicalCandidate_eq_true_iff, decide_eq_true_eq]
  rfl

/-- For the Boolean list filter c, stop at a nonmultiple with symbol different from one.
The symbol is computed only for a surviving candidate and includes proper factor stops. -/
def factorHit (c : ℕ → Bool) (n i : ℕ) : Bool :=
  c i && (decide (¬n ∣ i) && decide (jacobiSym (selfridgeD i) n ≠ 1))

/-- The factor test implements the mathematical stopping condition for any certified filter.
This step separates the scan order from the arithmetic guards. -/
private theorem factorHit_iff {C : ℕ → Prop} {c : ℕ → Bool} (hc : ∀ j, c j = true ↔ C j) (n i : ℕ) :
    factorHit c n i = true ↔ i ∈ FirstStopNeOneSet C n := by
  simp only [factorHit, Bool.and_eq_true, hc, decide_eq_true_eq, FirstStopNeOneSet,
    Set.mem_ofPred_eq]

/-- Scan magnitudes in [5, 3*n), returning the first stop, including a possible factor.
This finite reference scan compares order. Its list is not needed by the runtime wheel. -/
def boundedStop (c : ℕ → Bool) (n : ℕ) : Option ℕ :=
  (List.range' 5 (3 * n - 5)).find? (factorHit c n)

/-- A finite ascending search returns the least hit when the interval contains it.
Peeling off an earlier magnitude preserves the strict upper endpoint. -/
private theorem find_first_hit {p : ℕ → Bool} {i s len : ℕ} (hit : p i = true)
    (hmin : ∀ j, p j = true → i ≤ j) (lo : s ≤ i) (hi : i < s + len) :
    (List.range' s len).find? p = some i := by
  induction len generalizing s with
  | zero => exact False.elim ((Nat.not_lt_of_ge lo) hi)
  | succ len ih =>
    rw [List.range'_succ]
    rcases Nat.eq_or_lt_of_le lo with he | hlt
    · subst s
      exact List.find?_cons_of_pos hit
    · rw [List.find?_cons_of_neg (fun hs ↦ (Nat.not_le_of_gt hlt) (hmin s hs))]
      exact
        ih (Nat.succ_le_of_lt hlt)
          (by
            rw [Nat.add_right_comm]; exact hi)

/-- The reference scan returns the least mathematical stop below 3*n.
Use the finite search lemma with the equivalence for the supplied filter. -/
theorem boundedStop_of_least {C : ℕ → Prop} {c : ℕ → Bool} {n i : ℕ} (hc : ∀ j, c j = true ↔ C j)
    (h : IsLeast (FirstStopNeOneSet C n) i) (lo : 5 ≤ i) (hi : i < 3 * n) :
    boundedStop c n = some i := by
  apply
    find_first_hit ((factorHit_iff hc n i).mpr h.1) (fun j hj ↦ h.2 ((factorHit_iff hc n j).mp hj))
      lo
  rwa [Nat.add_sub_of_le (lo.trans hi.le)]

/-- For odd nonsquares the classical scan, Wheel30 and the prime-plus-exceptions scan
return the same first magnitude below 3*n. It is also the least screened BigNat stop. -/
theorem three_bounded_stops {n : ℕ} (hn : Odd n) (hns : ¬IsSquare n) :
    ∃ i,
      boundedStop classicalCandidate n = some i ∧
        boundedStop wheel30NeOneCandidate n = some i ∧
        boundedStop primeOrExceptional n = some i ∧
        IsLeast (FirstStopNeOneSet isClassicalCandidate n) i ∧
        IsLeast (screenedStops isWheel30NeOneCandidate n) i := by
  obtain ⟨i, hi, hc, hw, hr⟩ := common_stop_lt_three_mul hn hns
  have h5 : 5 ≤ i := hc.1.1.1
  have h1 := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hn.pos.ne', fun he ↦ hns ⟨1, he⟩⟩
  have hs (j : ℕ) :=
    screened_iff (i := j) (C := isWheel30NeOneCandidate) h1
      (fun _ hj ↦ (isWheel30NeOneCandidate_isClassical hj).2)
  exact
    ⟨i, boundedStop_of_least (fun _ ↦ classicalCandidate_eq_true_iff) hc h5 hi,
      boundedStop_of_least (fun _ ↦ wheel30NeOneCandidate_eq_true_iff) hw h5 hi,
      boundedStop_of_least (fun _ ↦ primeOrExceptional_iff) hr h5 hi, hc,
      ⟨(hs i).mpr ⟨hw.1, hi⟩, fun j hj ↦ hw.2 ((hs j).mp hj).1⟩⟩

/-- An odd prime cannot give symbol zero at a nonmultiple.
The gcd is one, so the non-one stopping condition forces symbol minus one. -/
private theorem stop_symbol_prime {n i : ℕ} (hp : n.Prime)
    (hit : i ∈ FirstStopNeOneSet isWheel30NeOneCandidate n) :
    jacobiSym (selfridgeD i) n = -1 ∧ Nat.gcd i n = 1 := by
  have hg := (hp.coprime_iff_not_dvd.mpr hit.2.1).symm.gcd_eq_one
  have hz : jacobiSym (selfridgeD i) n ≠ 0 := by
    intro h
    have he := (jacobiSym.eq_zero_iff.mp h).2
    rw [Int.gcd_eq_natAbs, selfridgeD_natAbs, Int.natAbs_natCast, hg] at he
    exact he rfl
  exact ⟨((jacobiSym.trichotomy _ _).resolve_left hz).resolve_left hit.2.2, hg⟩

/-- At an odd prime the first screened stop is a valid discriminant below 3*n.
The same magnitude is found by the reduced finite scan. This supplies the arithmetic
witness for prime_candidate without making claims about allocation or word operations. -/
theorem prime_screened_candidate {n : ℕ} (hp : n.Prime) (hn : Odd n) :
    ∃ i,
      boundedStop wheel30NeOneCandidate n = some i ∧
        boundedStop primeOrExceptional n = some i ∧
        IsLeast (screenedStops isWheel30NeOneCandidate n) i ∧
        5 ≤ i ∧
        i < 3 * n ∧
        Odd i ∧ i ≠ n ∧ ¬unitSkip n i ∧ jacobiSym (selfridgeD i) n = -1 ∧ Nat.gcd i n = 1 := by
  obtain ⟨i, _, hw, hr, _, hs⟩ := three_bounded_stops hn (Nat.prime_iff.mp hp).not_isSquare
  have hit :=
    ((screened_iff hp.one_lt (fun _ hj ↦ (isWheel30NeOneCandidate_isClassical hj).2)).mp hs.1).1
  have hc := isWheel30NeOneCandidate_isClassical hit.1
  exact ⟨i, hw, hr, hs, hc.1, hs.1.2.1, hc.2, hs.1.2.2.1, hs.1.2.2.2.1, stop_symbol_prime hp hit⟩

/-- For input 39 the first hit is nine, a zero-symbol proper-factor stop.
Omitting nine would change the first magnitude of the standalone factor-detecting search. -/
theorem first_nine_required :
    boundedStop classicalCandidate 39 = some 9 ∧ jacobiSym (selfridgeD 9) 39 = 0 := by
  decide +kernel

/-- For input 179 the first hit is fifteen, a minus-one stop.
This shows why the second exceptional composite must also be retained. -/
theorem first_fifteen_required :
    boundedStop classicalCandidate 179 = some 15 ∧ jacobiSym (selfridgeD 15) 179 = -1 := by
  decide +kernel

end PseudoPrime.PrimeTest
