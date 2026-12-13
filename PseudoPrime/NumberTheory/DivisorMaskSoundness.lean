/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.NumberTheory.DivisorMaskCheck

/-! # Extracting covered bits outside a divisor mask

The submitted divisors need not be prime or exhaustive. The soundness proof
uses only divisibility, nontriviality and the absence of the selected bit. -/

@[expose] public section

namespace PseudoPrime.NumberTheory

/-- OR with a shift by a multiple of d preserves the multiples-only invariant. -/
theorem or_shift_testBit_dvd {d step bits : Nat} (hs : d ∣ step)
    (hm : ∀ a, bits.testBit a = true → d ∣ a) {a : Nat}
    (h : (bits ||| (bits <<< step)).testBit a = true) : d ∣ a := by
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exact hm a h
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    have hd := Nat.dvd_add hs (hm _ h.2)
    simpa only [Nat.add_sub_of_le h.1] using hd

/-- The doubling loop needs no assertion about how many multiples it covers. -/
theorem spreadMultiples_testBit_dvd {d k step bits a : Nat} (hs : d ∣ step)
    (hm : ∀ a, bits.testBit a = true → d ∣ a) (h : (spreadMultiples k step bits).testBit a = true) :
    d ∣ a := by
  induction k generalizing step bits with
  | zero => exact hm a h
  | succ k ih =>
    exact ih (Nat.dvd_mul_left_of_dvd hs 2) (fun _ hb => or_shift_testBit_dvd hs hm hb) h

/-- A mask starting at the bit for zero only marks multiples of its stride. -/
theorem spreadMultiples_one_testBit_dvd {d k a : Nat}
    (h : (spreadMultiples k d 1).testBit a = true) : d ∣ a := by
  apply spreadMultiples_testBit_dvd (Nat.dvd_refl d) ?_ h
  intro b hb
  have he : b = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb
  subst b
  exact Nat.dvd_zero d

/-- Unioning submitted divisor masks still supplies an explicit submitted divisor. -/
theorem badMaskDoubling_testBit_exists {ds : List (Nat × Nat)} {a : Nat}
    (h : (badMaskDoubling ds).testBit a = true) : ∃ e, e ∈ ds ∧ e.1 ∣ a := by
  induction ds with
  | nil => simp only [badMaskDoubling, Nat.zero_testBit, Bool.false_eq_true] at h
  | cons e ds ih =>
    rcases e with ⟨d, k⟩
    rw [badMaskDoubling, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨(d, k), List.mem_cons_self, spreadMultiples_one_testBit_dvd h⟩
    · obtain ⟨e, he, hd⟩ := ih h
      exact ⟨e, List.mem_cons_of_mem _ he, hd⟩

/-- Submitted entries need only be nontrivial divisors, not certified prime factors. -/
theorem divisorLevelCheck_spec {q : Nat} {ds : List (Nat × Nat)}
    (h : divisorLevelCheck q ds = true) : ∀ e, e ∈ ds → 1 < e.1 ∧ e.1 ∣ q := by
  intro e he
  have hv := List.all_eq_true.mp h e he
  rw [Bool.and_eq_true] at hv
  exact ⟨Nat.le_of_ble_eq_true hv.1, Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hv.2)⟩

/-- Every unit avoids every checked divisor mask, with arbitrary doubling levels. -/
theorem badMaskDoubling_coprime {q a : Nat} {ds : List (Nat × Nat)}
    (hd : divisorLevelCheck q ds = true) (ha : Nat.Coprime a q) :
    (badMaskDoubling ds).testBit a = false := by
  cases hb : (badMaskDoubling ds).testBit a with
  | false => rfl
  | true =>
    obtain ⟨e, he, hdvd⟩ := badMaskDoubling_testBit_exists hb
    obtain ⟨hgt, hq⟩ := divisorLevelCheck_spec hd e he
    exact False.elim (Nat.not_coprime_of_dvd_of_dvd hgt hdvd hq ha)

/-- Every position below q is set in the full mask by the power-of-two bit law.
This supplies the target bit for a coverage check. -/
theorem fullMask_testBit {q a : ℕ} (ha : a < q) : (fullMask q).testBit a = true := by
  rw [fullMask, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  simp only [ha, decide_true]

/-- If the union covers all positions below q and the exclusion mask misses a,
the witness mask must contain a. Test the union at a to extract the bit shared
by the prime bitmap and unit product arguments. -/
theorem coverage_testBit {q a bits bad : ℕ} (ha : a < q) (hbad : bad.testBit a = false)
    (hcover : ((bits ||| bad) &&& fullMask q) = fullMask q) : bits.testBit a = true := by
  have he := congrArg (fun mask : ℕ ↦ mask.testBit a) hcover
  simp only [Nat.testBit_and, Nat.testBit_or, fullMask_testBit ha, hbad, Bool.or_false,
    Bool.and_true] at he
  exact he

end PseudoPrime.NumberTheory
