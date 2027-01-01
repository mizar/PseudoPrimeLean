/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.BigNat.Jacobi
public import PseudoPrime.PrimeTest.Selfridge.Restricted

/-!
# First stop of the BigNat Selfridge loop

Relate each slot of the executable eighteen-step schedule to its candidate predicate.
The first stop includes a proper factor. Only a negative symbol yields a Lucas parameter
for an odd input. Filtering the wheel retains both kinds of first stop.
-/

@[expose] public section

namespace PseudoPrime.PrimeTest.BigNat

/-- The displacement in selfridge_step. The first ten slots are the fixed prefix.
Slots ten through seventeen make one period modulo thirty. -/
def gap (j : ℕ) : ℕ :=
  if j = 8 ∨ j = 10 ∨ j = 16 then 6 else if j = 7 ∨ j = 11 ∨ j = 13 ∨ j = 15 then 4 else 2

/-- The next slot restarts the period after slot seventeen. -/
def advance (j : ℕ) : ℕ :=
  if j = 17 then 10 else j + 1

/-- Keep the prefix unchanged and represent later magnitudes in the interval [30,60).
The code distinguishes the exceptional prefix from the repeating residues. -/
def wheelCode (m : ℕ) : ℕ :=
  if m < 30 then m else 30 + m % 30

/-- Codes of the eighteen magnitudes at their first occurrence.
The default is irrelevant because every reachable slot is below eighteen. -/
def slotCode (j : ℕ) : ℕ :=
  [5, 7, 9, 11, 13, 15, 17, 19, 23, 29, 31, 37, 41, 43, 47, 49, 53, 59][j]?.getD 0

/-- A wheel state has a valid slot and its current magnitude has the corresponding code.
This invariant allows the step calculation to use just eighteen rows. -/
def Phase (m j : ℕ) : Prop :=
  j < 18 ∧ wheelCode m = slotCode j

/-- The finite table checks membership, progress, the next slot and every intermediate gap.
All offsets under consideration are smaller than six. -/
private theorem rows :
    ∀ j : Fin 18,
      wheel30NeOneCandidate (slotCode j) = true ∧
        0 < gap j ∧
        gap j ≤ 6 ∧
        advance j < 18 ∧
        wheelCode (slotCode j + gap j) = slotCode (advance j) ∧
        ∀ k : Fin 6,
          0 < k.val → k.val < gap j → wheel30NeOneCandidate (slotCode j + k.val) = false := by
  decide +kernel

/-- The prefix contains no magnitude at or beyond thirty.
This isolates the periodic part of the candidate predicate. -/
private theorem no_prefix {m : ℕ} (h : 30 ≤ m) : ¬isWheel30NeOneInitial m := by
  intro he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact absurd h (by decide)

/-- The candidate flag depends only on the code.
After the prefix, adding thirty to the residue preserves the tail test. -/
private theorem candidate_code (m : ℕ) :
    wheel30NeOneCandidate (wheelCode m) = wheel30NeOneCandidate m := by
  rcases Nat.lt_or_ge m 30 with h | h
  · rw [wheelCode, ite_eq_left h]
  have hc : 30 ≤ 30 + m % 30 := Nat.le_add_right _ _
  rw [wheelCode, ite_eq_right (Nat.not_lt.mpr h), Bool.eq_iff_iff,
    wheel30NeOneCandidate_eq_true_iff, wheel30NeOneCandidate_eq_true_iff]
  simp only [isWheel30NeOneCandidate, no_prefix hc, no_prefix h, show 29 < m from h,
    show 29 < 30 + m % 30 from hc, false_or, true_and, isWheel30TailResidue, Nat.add_mod_left,
    Nat.mod_mod]

/-- Advancing a representative and then reducing it gives the code of the actual next magnitude.
Only the periodic branch needs modular arithmetic. -/
private theorem code_add (m k : ℕ) : wheelCode (m + k) = wheelCode (wheelCode m + k) := by
  rcases Nat.lt_or_ge m 30 with h | h
  · rw [show wheelCode m = m by rw [wheelCode, ite_eq_left h]]
  have hm := h.trans (Nat.le_add_right m k)
  have ht := Nat.le_add_right 30 (m % 30 + k)
  rw [show wheelCode m = 30 + m % 30 by rw [wheelCode, ite_eq_right (Nat.not_lt.mpr h)],
    Nat.add_assoc, wheelCode, wheelCode, ite_eq_right (Nat.not_lt.mpr hm),
    ite_eq_right (Nat.not_lt.mpr ht), Nat.add_mod_left, Nat.mod_add_mod]

/-- Every physical step visits a candidate and advances to the next candidate without a gap.
Use the finite table at the current code and exclude all shorter positive offsets. -/
theorem step_spec {m j : ℕ} (h : Phase m j) :
    isWheel30NeOneCandidate m ∧
      0 < gap j ∧
      Phase (m + gap j) (advance j) ∧ ∀ i, isWheel30NeOneCandidate i → m < i → m + gap j ≤ i := by
  obtain ⟨hc, hg, h6, hj, he, hskip⟩ := rows ⟨j, h.1⟩
  refine ⟨wheel30NeOneCandidate_eq_true_iff.mp ?_, hg, ⟨hj, ?_⟩, ?_⟩
  · rw [← candidate_code, h.2]
    exact hc
  · rw [code_add, h.2]
    exact he
  intro i hi hlt
  apply Nat.le_of_not_lt
  intro hsmall
  have hk : i - m < gap j := by
    apply (Nat.add_lt_add_iff_left (k := m)).mp
    rwa [Nat.add_sub_of_le hlt.le]
  have hz := hskip ⟨i - m, hk.trans_le h6⟩ (Nat.sub_pos_of_lt hlt) hk
  have ht := wheel30NeOneCandidate_eq_true_iff.mpr hi
  rw [← Nat.add_sub_of_le hlt.le, ← candidate_code, code_add, h.2, candidate_code] at ht
  exact Bool.false_ne_true (hz.symm.trans ht)

/-- The Boolean unit-discriminant shortcut, using the magnitude instead of a signed division.
On negative inputs the test reduces the successor. -/
def unitBit (n m : ℕ) : Bool :=
  if m % 4 = 3 then decide ((m + 1) % n = 0) else decide (m % n = 1)

/-- The Boolean shortcut is exactly the arithmetic skip condition in the scan invariant. -/
private theorem unitBit_iff (n m : ℕ) : unitBit n m = true ↔ unitSkip n m := by
  by_cases h : m % 4 = 3
  · rw [unitBit, unitSkip, ite_eq_left h, ite_eq_left h, decide_eq_true_eq]
  · rw [unitBit, unitSkip, ite_eq_right h, ite_eq_right h, decide_eq_true_eq]

/-- Return true at either an admissible negative symbol or a proper-factor zero.
The caller keeps the first stopping magnitude even when the result has no parameter. -/
def stopFlag (n m : ℕ) : Bool :=
  let z := signedJacobi m (m % 4 = 3) n
  decide (m ≠ n) &&
    (!unitBit n m && (decide (z < 0) || (decide (z = 0) && decide (Nat.gcd m n ≠ n))))

/-- The signed comparison is the non-one rule with the multiple guard.
Split on the three possible Jacobi values so that zero retains its own test. -/
private theorem cases_iff (z : ℤ) (hz : z = 0 ∨ z = 1 ∨ z = -1) (p : Bool) :
    (decide (z < 0) || (decide (z = 0) && p)) = true ↔ z ≠ 1 ∧ (z ≠ 0 ∨ p = true) := by
  rcases hz with rfl | rfl | rfl <;> cases p <;> decide

/-- The actual sign and gcd guards at any wheel candidate below the limit give precisely
the screened stopping set. Both the candidate and limit are maintained by the outer loop. -/
theorem stopFlag_iff {n m : ℕ} (ho : Odd n) (hc : isWheel30NeOneCandidate m) (hl : m < 3 * n) :
    stopFlag n m = true ↔ m ∈ screenedStops isWheel30NeOneCandidate n := by
  have hu : unitBit n m = false ↔ ¬unitSkip n m :=
    Bool.eq_false_iff.trans (not_congr (unitBit_iff n m))
  simp only [stopFlag, Bool.and_eq_true, Bool.not_eq_true_eq_eq_false, hu, signedJacobi_eq _ _ ho,
    signed_eq_selfridgeD (isWheel30NeOneCandidate_isClassical hc).2,
    cases_iff _ (jacobiSym.trichotomy (selfridgeD m) n), decide_eq_true_eq, screenedStops,
    Set.mem_ofPred_eq, hc, hl, true_and]

/-- The factor-detecting scan with the actual eighteen-slot increment schedule.
A zero-symbol hit is returned here as a magnitude for comparison with the other searches.
The later selection step rejects such a hit. The filter runs before any Jacobi computation. -/
def scanFrom (keep : ℕ → Bool) (n m j : ℕ) : ℕ → Option ℕ
  | 0 => none
  | k + 1 =>
    if m < 3 * n then
      if keep m && stopFlag n m then some m else scanFrom keep n (m + gap j) (advance j) k
    else none

/-- Start at magnitude five and slot zero with enough iterations to reach the strict limit.
This is the arithmetic scan on the odd nonsquare branch, before factor rejection. -/
def wheelStop (keep : ℕ → Bool) (n : ℕ) : Option ℕ :=
  scanFrom keep n 5 0 (3 * n - 5)

/-- Starting no later than the least hit, the step loop cannot pass that hit.
A failed flag forces the hit strictly ahead. Progress pays for one unit of fuel. -/
private theorem scanFrom_least {n t m j k : ℕ} (ho : Odd n)
    (ht : IsLeast (screenedStops isWheel30NeOneCandidate n) t) (keep : ℕ → Bool)
    (hk : keep t = true) (h : Phase m j) (hle : m ≤ t) (room : t < m + k) :
    scanFrom keep n m j k = some t := by
  induction k generalizing m j with
  | zero => exact False.elim (Nat.not_lt_of_ge hle room)
  | succ k ih =>
    obtain ⟨hm, hg, next, skip⟩ := step_spec h
    have hlt := hle.trans_lt ht.1.2.1
    rw [scanFrom, ite_eq_left hlt]
    by_cases hit : (keep m && stopFlag n m) = true
    · have hmin := ht.2 ((stopFlag_iff ho hm hlt).mp (Bool.and_eq_true_iff.mp hit).2)
      rw [ite_eq_left hit, Nat.le_antisymm hle hmin]
    rw [ite_eq_right hit]
    have he : m ≠ t := by
      intro he
      subst m
      exact hit (Bool.and_eq_true_iff.mpr ⟨hk, (stopFlag_iff ho hm hlt).mpr ht.1⟩)
    apply ih next (skip t ht.1.1 (Nat.lt_of_le_of_ne hle he))
    rw [Nat.add_assoc, Nat.add_comm (gap j)]
    exact room.trans_le (Nat.add_le_add_left (Nat.add_le_add_left hg k) m)

/-- An ascending wheel loop starting at five finds the least stop if the filter retains it.
No assumptions about the earlier filter values or prime distribution are necessary. -/
private theorem wheelStop_least {n i : ℕ} (ho : Odd n)
    (hs : IsLeast (screenedStops isWheel30NeOneCandidate n) i) (keep : ℕ → Bool)
    (hk : keep i = true) : wheelStop keep n = some i := by
  have hlo := (isWheel30NeOneCandidate_isClassical hs.1.1).1
  apply scanFrom_least ho hs keep hk ⟨by decide, rfl⟩ hlo
  rw [Nat.add_sub_of_le (hlo.trans hs.1.2.1.le)]
  exact hs.1.2.1

/-- The full wheel, the filtered wheel and both ascending reference scans return the same
magnitude on every odd nonsquare. The leastness certificate includes the strict bound and
covers proper factors as well as selected discriminants. -/
theorem wheel_stop_eq {n : ℕ} (ho : Odd n) (hns : ¬IsSquare n) :
    ∃ i,
      wheelStop (fun _ ↦ true) n = some i ∧
        wheelStop primeOrExceptional n = some i ∧
        boundedStop classicalCandidate n = some i ∧
        boundedStop primeOrExceptional n = some i ∧
        IsLeast (FirstStopNeOneSet isClassicalCandidate n) i ∧
        IsLeast (screenedStops isWheel30NeOneCandidate n) i := by
  obtain ⟨i, hc, _, hr, hmin, hs⟩ := three_bounded_stops ho hns
  have hf : factorHit primeOrExceptional n i = true := List.find?_some hr
  have hk := (Bool.and_eq_true_iff.mp hf).1
  exact ⟨i, wheelStop_least ho hs _ rfl, wheelStop_least ho hs _ hk, hc, hr, hmin, hs⟩

/-- Arithmetic output of selfridge_scan. A factor hit is reported as no parameter.
At two the implementation returns five immediately. On odd inputs only a negative
Jacobi symbol yields a parameter. -/
def selfridgeScan (keep : ℕ → Bool) (n : ℕ) : Option ℕ :=
  if n = 2 then some 5
  else (wheelStop keep n).filter fun m ↦ decide (signedJacobi m (m % 4 = 3) n = -1)

/-- Filtering the wheel does not change the returned parameter or factor rejection.
Both variants first reach the same magnitude. -/
theorem selfridge_filtered_eq {n : ℕ} (ho : Odd n) (hns : ¬IsSquare n) :
    selfridgeScan primeOrExceptional n = selfridgeScan (fun _ ↦ true) n := by
  obtain ⟨i, hw, hr, _⟩ := wheel_stop_eq ho hns
  rw [selfridgeScan, selfridgeScan, hw, hr]

/-- When the implementation selects a parameter, its magnitude is also the first negative
symbol in the ascending classical search. Every such symbol would be a nonmultiple hit. -/
private theorem least_negative {n i : ℕ} (hn : 1 < n)
    (hs : IsLeast (FirstStopNeOneSet isClassicalCandidate n) i)
    (hj : jacobiSym (selfridgeD i) n = -1) :
    IsLeast {j | isClassicalCandidate j ∧ jacobiSym (selfridgeD j) n = -1} i := by
  refine ⟨⟨hs.1.1, hj⟩, ?_⟩
  rintro j ⟨hc, hz⟩
  refine
    hs.2
      ⟨hc, ?_, by
        rw [hz]; decide⟩
  exact fun hd ↦ (by decide : (0 : ℤ) ≠ -1) ((jacobi_selfridgeD_zero_of_dvd hn hd).symm.trans hz)

/-- A nonzero symbol at a positive denominator forces the two magnitudes to be coprime.
The signed discriminant has absolute value i. -/
private theorem gcd_of_symbol {n i : ℕ} (ho : Odd n) (hj : jacobiSym (selfridgeD i) n = -1) :
    Nat.gcd i n = 1 := by
  apply Decidable.byContradiction
  intro he
  have hz : jacobiSym (selfridgeD i) n = 0 := by
    apply jacobiSym.eq_zero_iff.mpr
    rw [Int.gcd_eq_natAbs, selfridgeD_natAbs, Int.natAbs_natCast]
    exact ⟨ho.pos.ne', he⟩
  exact (by decide : (0 : ℤ) ≠ -1) (hz.symm.trans hj)

/-- A successful scan on an odd nonsquare yields the first classical negative symbol.
Its magnitude satisfies the candidate, bound, unit and discriminant conditions. -/
theorem selected_spec {n m : ℕ} (ho : Odd n) (hns : ¬IsSquare n)
    (hit : selfridgeScan (fun _ ↦ true) n = some m) :
    5 ≤ m ∧
      m < 3 * n ∧
      Odd m ∧
      m ≠ n ∧
      ¬unitSkip n m ∧
      Nat.gcd m n = 1 ∧
      IsLeast {i | isClassicalCandidate i ∧ jacobiSym (selfridgeD i) n = -1} m := by
  have hn := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨ho.pos.ne', fun he ↦ hns ⟨1, he⟩⟩
  obtain ⟨i, hw, _, _, _, hc, hs⟩ := wheel_stop_eq ho hns
  have hm := hc.1.1.2
  have h2 : n ≠ 2 := fun h ↦ (by decide : ¬Odd 2) (h ▸ ho)
  rw [selfridgeScan, ite_eq_right h2, Option.filter_eq_some_iff, hw, Option.some.injEq] at hit
  obtain ⟨rfl, hj⟩ := hit
  rw [decide_eq_true_eq, signedJacobi_eq _ _ ho, signed_eq_selfridgeD hm] at hj
  exact
    ⟨hc.1.1.1, hs.1.2.1, hm, hs.1.2.2.1, hs.1.2.2.2.1, gcd_of_symbol ho hj, least_negative hn hc hj⟩

/-- At a prime the arithmetic scan always selects a magnitude, including the special case two.
At an odd prime the screened witness has negative character and therefore survives selection. -/
theorem prime_candidate {n : ℕ} (hp : n.Prime) : ∃ i, selfridgeScan (fun _ ↦ true) n = some i := by
  by_cases ht : n = 2
  · exact ⟨5, by rw [selfridgeScan, ite_eq_left ht]⟩
  have ho := hp.odd_of_ne_two ht
  obtain ⟨i, _, _, hs, _, _, hm, _, _, hj, _⟩ := prime_screened_candidate hp ho
  refine ⟨i, ?_⟩
  rw [selfridgeScan, ite_eq_right ht, Option.filter_eq_some_iff, decide_eq_true_eq,
    signedJacobi_eq _ _ ho, signed_eq_selfridgeD hm]
  exact ⟨wheelStop_least ho hs _ rfl, hj⟩

/-- A zero-symbol stop is observable at nine but returns no parameter.
On input 39 it detects the proper factor three in both wheel implementations. -/
theorem factor_stop_nine :
    wheelStop (fun _ ↦ true) 39 = some 9 ∧
      wheelStop primeOrExceptional 39 = some 9 ∧
      Nat.gcd 9 39 = 3 ∧
      selfridgeScan (fun _ ↦ true) 39 = none ∧ selfridgeScan primeOrExceptional 39 = none := by
  decide +kernel

end PseudoPrime.PrimeTest.BigNat
