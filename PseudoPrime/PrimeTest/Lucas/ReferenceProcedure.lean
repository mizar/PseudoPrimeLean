/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.Lucas.UVQ

/-! # Signed halving and leading-one reference Lucas procedure -/

@[expose] public section

namespace PseudoPrime.PrimeTest

/-- Halve a signed numerator by parity adjustment before reducing modulo n.
For odd n, x + (x mod 2)*n is even, including negative x; the result feeds reference increments. -/
def lucasSignedHalf (n : ℕ) (x : ℤ) : ZMod n :=
  (((x + (x % 2) * (n : ℤ)) / 2 : ℤ) : ZMod n)

/-- An odd modulus makes the raw parity-adjusted numerator exactly divisible by two.
The quotient/remainder decomposition of x provides an explicit integer factor. -/
theorem signedAdjusted_even (n : ℕ) (hn : Odd n) (x : ℤ) : 2 ∣ x + (x % 2) * (n : ℤ) := by
  obtain ⟨k, hk⟩ := hn
  refine ⟨x / 2 + (x % 2) * (k + 1 : ℤ), ?_⟩
  rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  calc
    _ = (x / 2 * 2 + x % 2) + (x % 2) * (2 * (k : ℤ) + 1) :=
      congrArg (fun y ↦ y + (x % 2) * (2 * (k : ℤ) + 1)) (Int.ediv_mul_add_emod x 2).symm
    _ = _ := by ring

/-- Twice the raw signed half recovers the original residue at every odd modulus.
Cast exact integer division and discard the multiple of the modulus; n=1 is included. -/
theorem signedHalf_twice (n : ℕ) (hn : Odd n) (x : ℤ) : 2 * lucasSignedHalf n x = (x : ZMod n) := by
  have hc := congrArg (fun y : ℤ ↦ (y : ZMod n)) (Int.mul_ediv_cancel' (signedAdjusted_even n hn x))
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_natCast, ZMod.natCast_self,
    mul_zero, add_zero] at hc
  exact hc

/-- Raw signed halving and the production residue-first half agree for odd moduli.
Cancel multiplication by two to transport the exact numerator identity. -/
theorem signedHalf_eq (n : ℕ) (hn : Odd n) (x : ℤ) :
    lucasSignedHalf n x = lucasModHalfExec n (x : ZMod n) := by
  rw [lucasModHalfExec_eq]
  have h := congrArg (lucasModHalf n) (signedHalf_twice n hn x)
  rw [lucasModHalf_twice n hn] at h
  exact h

/-- Increment U, V, and Q using raw signed numerators from canonical state residues.
Both half formulas use the old state and signed P, Q; normalization follows halving. -/
def lucasSignedIncrement (n : ℕ) (P Q : ℤ) (x : LucasUVQState n) : LucasUVQState n :=
  ⟨lucasSignedHalf n (P * (x.u.val : ℤ) + x.v.val),
    lucasSignedHalf n ((P * P - 4 * Q) * (x.u.val : ℤ) + P * (x.v.val : ℤ)), x.qk * (Q : ZMod n)⟩

/-- The raw signed increment equals the production triple increment for odd n.
The half bridge and canonical-residue cast identities identify all components. -/
theorem signedIncrement_eq (n : ℕ) (hn : Odd n) (P Q : ℤ) (x : LucasUVQState n) :
    lucasSignedIncrement n P Q x = lucasUVQIncrement n P Q x := by
  let : NeZero n := ⟨Nat.ne_of_gt hn.pos⟩
  apply LucasUVQState.ext
  · simp only [lucasSignedIncrement, lucasUVQIncrement, signedHalf_eq n hn, Int.cast_add,
      Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  · simp only [lucasSignedIncrement, lucasUVQIncrement, signedHalf_eq n hn, Int.cast_add,
      Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_sub, Int.cast_ofNat]
  · rfl

/-- Process one remaining binary digit after initializing the leading one.
Double the triple, then use the raw signed increment only for a one digit. -/
def lucasLeadingBit (n : ℕ) (P Q : ℤ) (b : Bool) (x : LucasUVQState n) : LucasUVQState n :=
  let y := lucasUVQDouble n x
  if b then lucasSignedIncrement n P Q y else y

/-- The reference digit step agrees with the production digit step on odd moduli.
The signed increment bridge identifies the only operational difference. -/
theorem leadingBit_eq (n : ℕ) (hn : Odd n) (P Q : ℤ) (b : Bool) (x : LucasUVQState n) :
    lucasLeadingBit n P Q b x = lucasUVQBit n P Q b x := by
  simp only [lucasLeadingBit, lucasUVQBit, signedIncrement_eq n hn]

/-- Evaluate Lucas triples from the leading-one state (1,P,Q).
Exponent zero returns (0,2,1); positive exponents process only the remaining binary digits.
This executable reference model supports correspondence with the C++/Python procedure. -/
def lucasUVQLeading (n : ℕ) (P Q : ℤ) (k : ℕ) : LucasUVQState n :=
  Nat.binaryRecFromOne (motive := fun _ ↦ LucasUVQState n) ⟨0, 2, 1⟩ ⟨1, P, Q⟩
    (fun b _ _ x ↦ lucasLeadingBit n P Q b x) k

/-- The explicit leading-one state represents U_1, V_1, Q^1 at every modulus.
The Lucas initial values identify the triple without performing a digit update. -/
theorem leadingOne_spec (n : ℕ) (P Q : ℤ) :
    (⟨1, P, Q⟩ : LucasUVQState n) = lucasUVQSpec n P Q 1 := by
  simp only [lucasUVQSpec, lucasUZMod, lucasVZMod, lucasU_one, lucasV_one, lucasQPow, pow_one,
    Int.cast_one]

/-- Leading-one and zero-prefix initialization agree for all exponents at odd moduli.
Binary induction separates exponents zero and one before transporting the remaining digits. -/
theorem leading_eq (n : ℕ) (hn : Odd n) (P Q : ℤ) (k : ℕ) :
    lucasUVQLeading n P Q k = lucasUVQ n P Q k := by
  rw [lucasUVQ_eq n hn]
  induction k using Nat.binaryRec' with
  | zero =>
    rw [lucasUVQLeading, Nat.binaryRecFromOne_zero, ← lucasUVQ_zero]; rfl
  | bit b k hk ih =>
    by_cases hz : k = 0
    · subst k
      have hb := hk rfl
      subst b
      rw [Nat.bit_true_apply, Nat.mul_zero, Nat.zero_add, lucasUVQLeading, Nat.binaryRecFromOne_one,
        leadingOne_spec]
    · rw [lucasUVQLeading, Nat.binaryRecFromOne_eq b k hz]
      change lucasLeadingBit n P Q b (lucasUVQLeading n P Q k) = _
      rw [ih, leadingBit_eq n hn, lucasUVQBit_spec n hn]

end PseudoPrime.PrimeTest
