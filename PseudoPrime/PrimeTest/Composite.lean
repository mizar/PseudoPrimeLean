/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Algebra.Order.Ring.Abs
public import PseudoPrime.NumberTheory.Jacobi.Basic
public import PseudoPrime.PrimeTest.Selfridge.FirstStop
public import PseudoPrime.PrimeTest.Selfridge.Reciprocity
public import PseudoPrime.PrimeTest.Selfridge.Witness
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

/-!
# Prime-factor extraction from composite Selfridge stops

This file supplies the common structural step in the two composite first-stop classifications.
A composite stopping candidate has a strictly smaller odd prime factor that already carries the
relevant Jacobi value.  The remaining classification isolates the exceptional factor `3`.
-/

@[expose] public section

namespace PseudoPrime.PrimeTest

namespace Internal

/--
A prime divisor of a positive nonprime natural number is strictly smaller than that number.
This local order lemma is used after extracting a prime factor from a Jacobi product.
-/
theorem prime_dvd_lt_of_not_prime {p i : ℕ} (hi : 0 < i) (hp : p.Prime) (hpdvd : p ∣ i)
    (hcomp : ¬i.Prime) : p < i := by
  have hple : p ≤ i := Nat.le_of_dvd hi hpdvd
  exact hple.lt_of_ne fun h ↦ hcomp (h ▸ hp)

/-- A positive divisor of `9` is `1`, `3`, or `9`. -/
theorem eq_one_or_three_or_nine_of_dvd_nine {n : ℕ} (hn : 0 < n) (hdvd : n ∣ 9) :
    n = 1 ∨ n = 3 ∨ n = 9 := by
  have hnle : n ≤ 9 := Nat.le_of_dvd (by norm_num only) hdvd
  interval_cases n <;> norm_num only at hn <;> norm_num only at hdvd <;> decide

/-- A positive divisor of `15` is `1`, `3`, `5`, or `15`. -/
theorem eq_1_or_3_or_5_or_15_of_dvd_15 {n : ℕ} (hn : 0 < n) (hdvd : n ∣ 15) :
    n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 15 := by
  have hnle : n ≤ 15 := Nat.le_of_dvd (by norm_num only) hdvd
  interval_cases n <;> norm_num only at hn <;> norm_num only at hdvd <;> decide

/-- The fixed Jacobi value needed for the input `3` is not `1`. -/
theorem jacobiSym_five_three_ne_one : jacobiSym 5 3 ≠ 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym 3 5]
  intro h
  have hpow := legendreSym.eq_pow 3 5
  rw [h] at hpow
  have hne : (1 : ZMod 3) ≠ 5 := by
    intro hmod
    have hval := congrArg ZMod.val hmod
    rw [@ZMod.val_one 3 ⟨by norm_num only⟩] at hval
    norm_num only [ZMod.val_ofNat] at hval
  norm_num only [Nat.div, Nat.sub] at hpow
  exact hne hpow

/-- The fixed Jacobi value needed for the input `5` is not `1`. -/
theorem jacobiSym_neg_seven_five_ne_one : jacobiSym (-7) 5 ≠ 1 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym 5 (-7)]
  intro h
  have hpow := legendreSym.eq_pow 5 (-7)
  rw [h] at hpow
  have hne : (1 : ZMod 5) ≠ 49 := by
    intro hmod
    have hval := congrArg ZMod.val hmod
    rw [@ZMod.val_one 5 ⟨by norm_num only⟩] at hval
    norm_num only [ZMod.val_ofNat] at hval
  norm_num only [Nat.div, Nat.sub] at hpow
  exact hne hpow

/-- The fixed Jacobi value with non-coprime arguments `5` and `15` is zero. -/
theorem jacobiSym_five_fifteen_eq_zero : jacobiSym 5 15 = 0 := by
  rw [NumberTheory.jacobi_eq_zero_iff_not_coprime]
  norm_num only

/-- An odd prime other than `3` is at least `5`. -/
theorem oddPrime_ge_five_of_ne_three {p : ℕ} (hp : Nat.Prime p) (hpodd : Odd p) (hp3 : p ≠ 3) :
    5 ≤ p := by
  have hp2 := hp.two_le
  have hpmod := Nat.odd_iff.mp hpodd
  by_contra hp5
  have hplt : p < 5 := Nat.lt_of_not_ge hp5
  interval_cases p
  · norm_num only [Nat.reduceMod] at hpmod
  · exact hp3 rfl
  · norm_num only [Nat.reduceMod] at hpmod

end Internal

/--
A positive composite member of the factor-detecting stopping set has a strictly smaller odd
prime divisor at which `J(n | p) ≠ 1`.  Reciprocity converts the stopping value before the
prime-factor extraction lemma is applied.
-/
theorem firstStopNeOne_smaller_prime {C : ℕ → Prop} {n i : ℕ} (hC : CandidateOdd C) (hn : Odd n)
    (hi : 0 < i) (hcomp : ¬i.Prime) (hstop : i ∈ FirstStopNeOneSet C n) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ i ∧ p < i ∧ jacobiSym n p ≠ 1 := by
  have hvalue : jacobiSym n i ≠ 1 := by
    rw [← jacobi_selfridgeD (hC hstop.1) hn]
    exact hstop.2.2
  obtain ⟨p, hp, hpdvd, hpvalue⟩ := NumberTheory.exists_prime_dvd_jacobi_ne_one hi.ne' hvalue
  exact
    ⟨p, hp, (hC hstop.1).of_dvd_nat hpdvd, hpdvd,
      Internal.prime_dvd_lt_of_not_prime hi hp hpdvd hcomp, hpvalue⟩

/--
A composite minimal `≠ 1` stop in the classical candidate sequence is divisible by `3`, and
`J(n | 3) ≠ 1`.  Any extracted prime factor at least `5` would itself be a valid earlier
classical candidate; divisibility by `n` is ruled out using the stop's factor-detection condition.
-/
theorem three_dvd_of_composite_minimal_classical_neOne {n i : ℕ} (hn : Odd n) (hi : 0 < i)
    (hcomp : ¬i.Prime) (hstop : i ∈ FirstStopNeOneSet isClassicalCandidate n)
    (hmin : ∀ j < i, j ∉ FirstStopNeOneSet isClassicalCandidate n) : 3 ∣ i ∧ jacobiSym n 3 ≠ 1 := by
  obtain ⟨p, hp, hpodd, hpdvd, hplt, hpvalue⟩ :=
    firstStopNeOne_smaller_prime isClassicalCandidate_odd hn hi hcomp hstop
  have hp3 : p = 3 := by
    by_contra hpne
    have hp5 : 5 ≤ p := by exact Internal.oddPrime_ge_five_of_ne_three hp hpodd hpne
    have hndvd : ¬n ∣ p := fun hnp ↦ hstop.2.1 (hnp.trans hpdvd)
    exact
      hmin p hplt
        ⟨⟨hp5, hpodd⟩, hndvd, by
          rw [jacobi_selfridgeD hpodd hn]
          exact hpvalue⟩
  subst p
  exact ⟨hpdvd, hpvalue⟩

/--
Subject to validity of the two exceptional composite candidates, a composite classical `≠ 1`
first-stop is exactly `9` or `15`.  The common extraction theorem forces the bad prime factor
to be `3`; Jacobi trichotomy then selects the candidate `9` or `15`.
-/
theorem classicalNeOne_composite_9_15_of_ndvd {n i : ℕ} (hn : Odd n) (hi : 0 < i) (hcomp : ¬i.Prime)
    (hstop : i ∈ FirstStopNeOneSet isClassicalCandidate n)
    (hmin : ∀ j < i, j ∉ FirstStopNeOneSet isClassicalCandidate n) (hndvd9 : ¬n ∣ 9)
    (hndvd15 : ¬n ∣ 15) : i = 9 ∨ i = 15 := by
  obtain ⟨h3dvd, h3ne⟩ := three_dvd_of_composite_minimal_classical_neOne hn hi hcomp hstop hmin
  have hi_ge : 5 ≤ i := hstop.1.1
  have hle : i ≤ 15 := by
    rcases jacobiSym.trichotomy (n : ℤ) 3 with h3 | h3 | h3
    · have h9mem : 9 ∈ FirstStopNeOneSet isClassicalCandidate n := by
        exact
          ⟨⟨by norm_num only, by decide⟩, hndvd9, by
            rw [jacobi_selfridgeD (by decide) hn, show 9 = 3 ^ 2 by norm_num only,
              jacobiSym.pow_right, h3]
            norm_num only⟩
      have hi9 : i ≤ 9 := by
        by_contra hle9
        exact hmin 9 (Nat.lt_of_not_ge hle9) h9mem
      exact Nat.le_trans hi9 (by decide : 9 ≤ 15)
    · exact False.elim (h3ne h3)
    · have hndvd5 : ¬n ∣ 5 := fun h ↦ hndvd15 (h.trans (by norm_num only))
      have hi5 : i ≠ 5 := by
        intro hieq
        subst i
        exact hcomp (by decide)
      have h5lt : 5 < i := lt_of_le_of_ne hi_ge (Ne.symm hi5)
      have h5 : jacobiSym n 5 = 1 := by
        rcases jacobiSym.trichotomy (n : ℤ) 5 with h50 | h51 | h5m
        · exact
            False.elim <|
              hmin 5 h5lt
                ⟨⟨by norm_num only, by decide⟩, hndvd5, by
                  rw [jacobi_selfridgeD (by decide) hn, h50]
                  norm_num only⟩
        · exact h51
        · exact
            False.elim <|
              hmin 5 h5lt
                ⟨⟨by norm_num only, by decide⟩, hndvd5, by
                  rw [jacobi_selfridgeD (by decide) hn, h5m]; norm_num only⟩
      have h15mem : 15 ∈ FirstStopNeOneSet isClassicalCandidate n := by
        exact
          ⟨⟨by norm_num only, by decide⟩, hndvd15, by
            rw [jacobi_selfridgeD (by decide) hn, show 15 = 3 * 5 by norm_num only,
              jacobiSym.mul_right, h3, h5]
            norm_num only⟩
      by_contra hle
      exact hmin 15 (Nat.lt_of_not_ge hle) h15mem
  have himod : i % 2 = 1 := Nat.odd_iff.mp hstop.1.2
  obtain ⟨k, rfl⟩ := h3dvd
  have hkne1 : k ≠ 1 := by
    intro h
    subst k
    norm_num only at hi_ge
  have hk1 : 1 ≤ k :=
    Nat.le_of_mul_le_mul_left
      (by simpa only [Nat.mul_one] using Nat.le_trans (by decide : 3 ≤ 5) hi_ge) (by decide : 0 < 3)
  have hk2 : 2 ≤ k := Nat.succ_le_iff.mpr (lt_of_le_of_ne hk1 (Ne.symm hkne1))
  have hk5 : k ≤ 5 :=
    Nat.le_of_mul_le_mul_left (by simpa only [show 15 = 3 * 5 by decide] using hle)
      (by decide : 0 < 3)
  interval_cases k
  · norm_num only [Nat.reduceMul, Nat.reduceMod] at himod
  · decide
  · norm_num only [Nat.reduceMul, Nat.reduceMod] at himod
  · decide

/--
For a positive nonsquare input n with a composite minimal classical factor-detecting stop,
n does not divide 9. Classify the positive divisors 1,3,9: squares are excluded and
n=3 has the earlier prime stop 5. This validates candidate 9 in the stop classification.
-/
theorem not_dvd_nine_of_minimal_classical_neOne {n i : ℕ} (hnpos : 0 < n) (hns : ¬IsSquare n)
    (hcomp : ¬i.Prime) (hstop : i ∈ FirstStopNeOneSet isClassicalCandidate n)
    (hmin : ∀ j < i, j ∉ FirstStopNeOneSet isClassicalCandidate n) : ¬n ∣ 9 := by
  intro hdvd
  rcases Internal.eq_one_or_three_or_nine_of_dvd_nine hnpos hdvd with rfl | rfl | rfl
  · exact hns ⟨1, by norm_num only⟩
  · have h5lt : 5 < i := by
      have hi5le : 5 ≤ i := hstop.1.1
      have hi5 : i ≠ 5 := fun h ↦ hcomp (h ▸ by decide)
      exact lt_of_le_of_ne hi5le (Ne.symm hi5)
    exact
      hmin 5 h5lt
        (by
          refine ⟨⟨by norm_num only, by decide⟩, by norm_num only, ?_⟩
          exact Internal.jacobiSym_five_three_ne_one)
  · exact hns ⟨3, by norm_num only⟩

/--
For a positive nonsquare input n with a composite minimal classical factor-detecting stop,
n does not divide 15. Its positive divisors 1,3,5,15 are handled by nonsquareness or
an earlier concrete prime stop 5 or 7. This validates candidate 15 in the classification.
-/
theorem not_dvd_fifteen_of_minimal_classical_neOne {n i : ℕ} (hnpos : 0 < n) (hns : ¬IsSquare n)
    (hcomp : ¬i.Prime) (hstop : i ∈ FirstStopNeOneSet isClassicalCandidate n)
    (hmin : ∀ j < i, j ∉ FirstStopNeOneSet isClassicalCandidate n) : ¬n ∣ 15 := by
  intro hdvd
  rcases Internal.eq_1_or_3_or_5_or_15_of_dvd_15 hnpos hdvd with rfl | rfl | rfl | rfl
  · exact hns ⟨1, by norm_num only⟩
  · have h5lt : 5 < i := by
      have hi5le : 5 ≤ i := hstop.1.1
      have hi5 : i ≠ 5 := fun h ↦ hcomp (h ▸ by decide)
      exact lt_of_le_of_ne hi5le (Ne.symm hi5)
    exact
      hmin 5 h5lt
        (by
          refine ⟨⟨by norm_num only, by decide⟩, by norm_num only, ?_⟩
          exact Internal.jacobiSym_five_three_ne_one)
  · have h7lt : 7 < i := by
      have hi5le : 5 ≤ i := hstop.1.1
      have hi5 : i ≠ 5 := fun h ↦ hcomp (h ▸ by decide)
      have hi7 : i ≠ 7 := fun h ↦ hcomp (h ▸ by decide)
      have himod : i % 2 = 1 := Nat.odd_iff.mp hstop.1.2
      by_contra h7lt
      have hi_le7 : i ≤ 7 := Nat.le_of_not_gt h7lt
      interval_cases i
      · exact False.elim (hi5 rfl)
      · norm_num only [Nat.reduceMod] at himod
      · exact False.elim (hi7 rfl)
    exact
      hmin 7 h7lt
        (by
          refine ⟨⟨by norm_num only, by decide⟩, by norm_num only, ?_⟩
          exact Internal.jacobiSym_neg_seven_five_ne_one)
  · have h5lt : 5 < i := by
      have hi5le : 5 ≤ i := hstop.1.1
      have hi5 : i ≠ 5 := fun h ↦ hcomp (h ▸ by decide)
      exact lt_of_le_of_ne hi5le (Ne.symm hi5)
    exact
      hmin 5 h5lt
        (by
          refine ⟨⟨by norm_num only, by decide⟩, by norm_num only, ?_⟩
          change jacobiSym 5 15 ≠ 1
          rw [Internal.jacobiSym_five_fifteen_eq_zero]
          norm_num only)

/--
A composite minimal classical `≠ 1` stop for a positive odd nonsquare input is exactly `9` or
`15`.  Positivity and nonsquareness make both exceptional composite candidates valid for
factor detection, removing the auxiliary divisibility assumptions from the classification.
-/
theorem classicalNeOne_composite_9_15 {n i : ℕ} (hnpos : 0 < n) (hn : Odd n) (hns : ¬IsSquare n)
    (hi : 0 < i) (hcomp : ¬i.Prime) (hstop : i ∈ FirstStopNeOneSet isClassicalCandidate n)
    (hmin : ∀ j < i, j ∉ FirstStopNeOneSet isClassicalCandidate n) : i = 9 ∨ i = 15 := by
  apply classicalNeOne_composite_9_15_of_ndvd hn hi hcomp hstop hmin
  · exact not_dvd_nine_of_minimal_classical_neOne hnpos hns hcomp hstop hmin
  · exact not_dvd_fifteen_of_minimal_classical_neOne hnpos hns hcomp hstop hmin

end PseudoPrime.PrimeTest
