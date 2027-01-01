/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.Selfridge.Reciprocity

/-!
# Signed binary Jacobi evaluation

The arithmetic recursion mirrors the signs, swap and subtraction of the BigNat
specification. Each positive step decreases the sum of the two magnitudes.
-/

@[expose] public section

namespace PseudoPrime.PrimeTest.BigNat

/-- Decode the sign and magnitude at the integer level for the Jacobi symbol. -/
def signed (b : Prop) [Decidable b] (m : ℕ) : ℤ :=
  if b then -(m : ℤ) else m

/-- The magnitude sign bit agrees with Selfridge's signed discriminant on odd inputs.
This identifies the signed numerator in the pass contract. -/
theorem signed_eq_selfridgeD {m : ℕ} (ho : Odd m) : signed (m % 4 = 3) m = selfridgeD m := by
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ho) with h | h
  · rw [signed,
      ite_eq_right
        (by
          rw [h]; decide),
      selfridgeD_of_mod_four_eq_one h]
  · rw [signed, ite_eq_left h, selfridgeD_of_mod_four_eq_three h]

/-- The binary Jacobi recursion with a signed accumulator. Each positive step removes a
factor two, or subtracts the smaller operand after a possible swap. Fuel is a step bound. -/
def jacobiEval (a b : ℕ) (s : ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
    if a = 0 then (if b = 1 then s else 0)
    else
      if a % 2 = 0 then jacobiEval (a / 2) b (if b % 8 = 3 ∨ b % 8 = 5 then -s else s) k
      else
        if a = 1 then s
        else
          if a < b then jacobiEval (b - a) a (if a % 4 = 3 ∧ b % 4 = 3 then -s else s) k
          else jacobiEval (a - b) b s k

/-- Subtraction preserves the numerator residue whenever the natural subtraction is exact.
This covers both branches of an odd Jacobi step. -/
private theorem sub_symbol {a b : ℕ} (hle : b ≤ a) :
    jacobiSym (↑(a - b : ℕ)) b = jacobiSym a b := by
  apply jacobiSym.mod_left'
  rw [Int.natCast_sub hle, Int.sub_emod_right]

/-- Halving a positive even numerator adjusts the sign exactly as in the binary algorithm.
Use the even-odd identity after casting the quotient. -/
private theorem half_symbol {a b : ℕ} (s : ℤ) (ha : a % 2 = 0) (hb : b % 2 = 1) :
    (if b % 8 = 3 ∨ b % 8 = 5 then -s else s) * jacobiSym (↑(a / 2 : ℕ)) b = s * jacobiSym a b := by
  have h : (a : ℤ) % 2 = 0 := by exact_mod_cast ha
  rw [← jacobiSym.even_odd h hb, Int.natCast_ediv, Nat.cast_ofNat, ite_mul, neg_mul, mul_ite,
    mul_neg]

/-- Swapping two odd arguments changes the sign in just one residue class.
The subsequent subtraction has no effect on the symbol. -/
private theorem swap_symbol {a b : ℕ} (s : ℤ) (ha : a % 2 = 1) (hb : b % 2 = 1) (hlt : a < b) :
    (if a % 4 = 3 ∧ b % 4 = 3 then -s else s) * jacobiSym (↑(b - a : ℕ)) a = s * jacobiSym a b := by
  rw [sub_symbol hlt.le, ← jacobiSym.quadratic_reciprocity_if ha hb, ite_mul, neg_mul, mul_ite,
    mul_neg]

/-- For odd b and more than a+b steps the binary evaluator returns s times the Jacobi symbol.
The induction uses strict decrease of the sum in all three recursive branches. -/
theorem jacobiEval_eq (a b : ℕ) (s : ℤ) (k : ℕ) (hb : b % 2 = 1) (bound : a + b < k) :
    jacobiEval a b s k = s * jacobiSym a b := by
  induction k generalizing a b s with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ k ih =>
    have he := Nat.le_of_lt_succ bound
    have hp := (Nat.odd_iff.mpr hb).pos
    rw [jacobiEval]
    by_cases hz : a = 0
    · rw [ite_eq_left hz, hz]
      by_cases h1 : b = 1
      · rw [ite_eq_left h1, h1, jacobiSym.one_right, mul_one]
      · rw [ite_eq_right h1, Int.natCast_zero,
          jacobiSym.zero_left (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hp.ne', h1⟩), mul_zero]
    have ha := Nat.pos_of_ne_zero hz
    rw [ite_eq_right hz]
    by_cases h2 : a % 2 = 0
    · have hlt := Nat.add_lt_add_right (Nat.div_lt_self ha (by decide : 1 < 2)) b
      rw [ite_eq_left h2, ih _ _ _ hb (hlt.trans_le he), half_symbol _ h2 hb]
    rw [ite_eq_right h2]
    by_cases h1 : a = 1
    · rw [ite_eq_left h1, h1, Int.natCast_one, jacobiSym.one_left, mul_one]
    rw [ite_eq_right h1]
    by_cases hlt : a < b
    · have h := Nat.mod_two_ne_zero.mp h2
      have hd : b - a + a < k := by
        rw [Nat.sub_add_cancel hlt.le]
        exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left ha) he
      rw [ite_eq_left hlt, ih _ _ _ h hd, swap_symbol _ h hb hlt]
    · have h := Nat.not_lt.mp hlt
      have hd : a - b + b < k := by
        rw [Nat.sub_add_cancel h]
        exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hp) he
      rw [ite_eq_right hlt, ih _ _ _ hb hd, sub_symbol h]

/-- Start the signed Jacobi computation at magnitude m with the sign for the numerator.
The sum-plus-one bound is the one used in the BigNat specification. -/
def signedJacobi (m : ℕ) (negative : Prop) [Decidable negative] (n : ℕ) : ℤ :=
  jacobiEval m n (if negative ∧ n % 4 = 3 then -1 else 1) (m + n + 1)

/-- On odd n the signed binary recursion agrees with the mathematical Jacobi symbol.
For a negative numerator the initial sign is the character modulo four. -/
theorem signedJacobi_eq (m : ℕ) (negative : Prop) [Decidable negative] {n : ℕ} (ho : Odd n) :
    signedJacobi m negative n = jacobiSym (signed negative m) n := by
  have hn := Nat.odd_iff.mp ho
  rw [signedJacobi, jacobiEval_eq _ _ _ _ hn (Nat.lt_succ_self _), signed]
  by_cases h : negative
  · rw [ite_eq_left h, jacobiSym.neg _ ho, ZMod.χ₄_nat_eq_if_mod_four,
      ite_eq_right (Nat.mod_two_ne_zero.mpr hn)]
    rcases Nat.odd_mod_four_iff.mp hn with he | he <;>
      simp only [h, true_and, he, Nat.reduceEqDiff, ↓reduceIte]
  · rw [ite_eq_right h, ite_eq_right (fun hh ↦ h hh.1), one_mul]

end PseudoPrime.PrimeTest.BigNat
