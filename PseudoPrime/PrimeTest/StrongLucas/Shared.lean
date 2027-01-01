/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import PseudoPrime.PrimeTest.StrongLucas.Loop
public import PseudoPrime.PrimeTest.Lucas.UVQ
public import PseudoPrime.PrimeTest.StrongLucas.Defs

/-! # Shared strengthened Lucas scan and Euler bridge -/

@[expose] public section

namespace PseudoPrime.PrimeTest

/--
Result of the shared Strong/Lucas-V/Euler scan for modulus n.
strongOk accumulates the initial U=0 test and the visited V=0 tests; v stores the final
doubled V, while qk stores the Q power before that final doubling.
The record itself imposes no invariant: scan correctness lemmas identify the represented
indices, and the strengthened test consumes all three fields.
-/
structure LucasStrengthenedState (n : ℕ) where
  strongOk : Bool
  v : ZMod n
  qk : ZMod n

/-- Scan the strong V range and retain the final Lucas-V and half-index Q
power. Check V before doubling. With one check remaining, double V only;
otherwise square Q and recurse. U is used only to initialize ok. -/
def lucasStrengthenedScan (n : ℕ) (v q : ZMod n) (ok : Bool) : ℕ → LucasStrengthenedState n
  | 0 => ⟨ok, v, q⟩
  | s + 1 =>
    let nextOk := ok || (v == 0)
    let nextV := v ^ 2 - 2 * q
    match s with
    | 0 => ⟨nextOk, nextV, q⟩
    | k + 1 => lucasStrengthenedScan n nextV (q ^ 2) nextOk (k + 1)

/-- The accumulated flag equals the initial flag or the ordinary strong
scan. Boolean associativity aligns the finite recursive checks. -/
theorem lucasStrengthenedScan_strong (n : ℕ) (v q : ZMod n) (ok : Bool) (s : ℕ) :
    (lucasStrengthenedScan n v q ok s).strongOk = (ok || lucasVScan n v q s) := by
  induction s generalizing v q ok with
  | zero => simp only [lucasStrengthenedScan, lucasVScan, Bool.or_false]
  | succ s ih =>
    cases s with
    | zero => simp only [lucasStrengthenedScan, lucasVScan, Bool.or_false]
    | succ s => simp only [lucasStrengthenedScan, lucasVScan, ih, Bool.or_assoc]

/-- From index d, the terminal V represents d * 2^s for any scan length.
The last V doubling is included even when only one check remains. -/
theorem lucasStrengthenedScan_v (n : ℕ) (P Q : ℤ) (d s : ℕ) (ok : Bool) :
    (lucasStrengthenedScan n (lucasVZMod n P Q d) (lucasQPow Q d) ok s).v =
      lucasVZMod n P Q (d * 2 ^ s) := by
  induction s generalizing d ok with
  | zero => simp only [lucasStrengthenedScan, pow_zero, mul_one]
  | succ s ih =>
    cases s with
    | zero =>
      simp only [lucasStrengthenedScan, Nat.zero_add, pow_one]
      rw [Nat.mul_comm d 2, lucasVZMod_two_mul]
    | succ s =>
      simp only [lucasStrengthenedScan]
      rw [← lucasVZMod_two_mul, lucasQPow_double, ih]
      congr 1
      rw [pow_succ]
      ring

/-- For s + 1 checks, terminal Q represents d * 2^s. The final Q square
is omitted, so this exponent is half the exponent of terminal V. -/
theorem lucasStrengthenedScan_qk (n : ℕ) (P Q : ℤ) (d s : ℕ) (ok : Bool) :
    (lucasStrengthenedScan n (lucasVZMod n P Q d) (lucasQPow Q d) ok (s + 1)).qk =
      (lucasQPow Q (d * 2 ^ s) : ZMod n) := by
  induction s generalizing d ok with
  | zero => simp only [lucasStrengthenedScan, pow_zero, mul_one]
  | succ s ih =>
    simp only [lucasStrengthenedScan]
    rw [← lucasVZMod_two_mul, lucasQPow_double, ih]
    congr 2
    rw [pow_succ]
    ring

/-- Initialize all Lucas components once at the odd part, then scan V and Q.
The initial U zero check supplies strongOk; correctness uses odd n. -/
def lucasStrengthenedState (n : ℕ) (D P Q : ℤ) : LucasStrengthenedState n :=
  let x := lucasUVQ n P Q (strongLucasOddPart n D)
  lucasStrengthenedScan n x.v x.qk (x.u == 0) (strongLucasTwoAdicExponent n D)

/-- For odd n, terminal V has the selected Lucas index. The two-adic
factorization connects the scan invariant to the existing sequence. -/
theorem lucasStrengthenedState_v (n : ℕ) (hn : Odd n) (D P Q : ℤ) :
    (lucasStrengthenedState n D P Q).v = lucasVZMod n P Q (lucasProbablePrimeIndex n D) := by
  simp only [lucasStrengthenedState, lucasUVQ_eq n hn, lucasUVQSpec, lucasStrengthenedScan_v,
    strongLucasOddPart, strongLucasTwoAdicExponent, Nat.divMaxPow_mul_pow_padicValNat]

/-- When at least one strong check occurs, terminal Q has half the selected
index. The final-iteration invariant and index factorization prove this. -/
theorem lucasStrengthenedState_qk (n : ℕ) (hn : Odd n) (D P Q : ℤ)
    (hspos : 1 ≤ strongLucasTwoAdicExponent n D) :
    (lucasStrengthenedState n D P Q).qk =
      (lucasQPow Q (lucasProbablePrimeIndex n D / 2) : ZMod n) := by
  have hd :
    strongLucasOddPart n D * 2 ^ strongLucasTwoAdicExponent n D = lucasProbablePrimeIndex n D :=
    Nat.divMaxPow_mul_pow_padicValNat 2 _
  cases hs : strongLucasTwoAdicExponent n D with
  | zero =>
    rw [hs] at hspos
    exact (Nat.not_succ_le_zero 0 hspos).elim
  | succ
    s =>
    simp only [lucasStrengthenedState, lucasUVQ_eq n hn, lucasUVQSpec, hs, lucasStrengthenedScan_qk]
    rw [← hd, hs, pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]

/-- For odd n, the half exponent of n + 1 is one more than n / 2.
The division formula and odd remainder justify the Euler exponent shift. -/
theorem lucasOdd_half_succ (n : ℕ) (hn : Odd n) : (n + 1) / 2 = n / 2 + 1 := by
  rw [Nat.add_div (by decide : 0 < 2), Nat.odd_iff.mp hn]
  rfl

/-- A valid Jacobi -1 discriminant prevents Q from being zero modulo n.
If Q were zero, the discriminant would be the square of P. This fact is
valid without primality and supplies the prime-modulus gcd bridge. -/
theorem lucasQ_ne_zero_of_discriminant (n : ℕ) (D P Q : ℤ) (hdisc : D = P * P - 4 * Q)
    (hD : jacobiSym D n = -1) : (Q : ZMod n) ≠ 0 := by
  intro hzero
  apply lucasDiscriminant_not_isSquare_of_jacobi_neg_one hD
  refine ⟨(P : ZMod n), ?_⟩
  simp only [hdisc, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, hzero, mul_zero, sub_zero]

end PseudoPrime.PrimeTest
