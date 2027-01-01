/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.BigNat.Jacobi
public import PseudoPrime.PrimeTest.BigNat.MillerRabin
public import PseudoPrime.PrimeTest.StrongLucas.NoGcd
public import PseudoPrime.PrimeTest.StrongLucas.FromLucas

/-!
# Method A* and the two Lucas tests

The shared modular evaluator supplies the strong flag, terminal companion and Euler
identity. Translate them to the signed parameters and natural remainders used in the
BigNat contract. The ordinary test needs just the strong flag.
-/

@[expose] public section

namespace PseudoPrime.PrimeTest.BigNat

/-- The BigNat check rejects a zero Q symbol before the strong, V and multiplied Euler checks.
This record-free Boolean is the arithmetic target of the Montgomery register comparison. -/
def checkedLucas (n : ℕ) (p : LucasParams) : Bool :=
  decide (jacobiSym p.Q n ≠ 0) && strengthenedLucasSharedEulerCore n p

/-- The four arithmetic obligations of a successful checked Lucas evaluation.
The last two equalities use the selected index n+1 and its half. -/
def Conditions (n : ℕ) (p : LucasParams) : Prop :=
  jacobiSym p.Q n ≠ 0 ∧
    IsStrongLucasProbablePrime n p ∧
    lucasVZMod n p.P p.Q (n + 1) = 2 * (p.Q : ZMod n) ∧
    (p.Q : ZMod n) ^ ((n + 1) / 2) = (p.Q : ZMod n) * (jacobiSym p.Q n : ZMod n)

/-- Read the shared strong flag directly on odd inputs.
The UVQ invariant and companion scan give the defining disjunction, including the range bound. -/
private theorem strong_flag {n : ℕ} (ho : Odd n) (p : LucasParams) :
    (lucasStrengthenedState n p.D p.P p.Q).strongOk = true ↔ IsStrongLucasProbablePrime n p := by
  simp only [lucasStrengthenedState, lucasUVQ_eq n ho, lucasUVQSpec, lucasStrengthenedScan_strong,
    Bool.or_eq_true, beq_iff_eq, lucasVScan_spec, IsStrongLucasProbablePrime, List.mem_range]

/-- The shared test implements the four obligations on every odd input with Jacobi D = -1.
The last doubling leaves Q at the half index. No cancellation by Q is required. -/
theorem checked_iff {n : ℕ} (ho : Odd n) (p : LucasParams) (hj : jacobiSym p.D n = -1) :
    checkedLucas n p = true ↔ Conditions n p := by
  have hp : 1 ≤ strongLucasTwoAdicExponent n p.D := by
    rw [strongLucasTwoAdicExponent, lucasProbablePrimeIndex_of_jacobi_eq_neg_one hj]
    exact (split_even (Nat.succ_ne_zero n) (ho.add_odd (by decide : Odd 1))).1
  have hq := lucasStrengthenedState_qk n ho p.D p.P p.Q hp
  simp only [lucasProbablePrimeIndex_of_jacobi_eq_neg_one hj, lucasQPow, Int.cast_pow] at hq
  simp only [checkedLucas, strengthenedLucasSharedEulerCore, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, strong_flag ho p, lucasStrengthenedState_v n ho,
    lucasProbablePrimeIndex_of_jacobi_eq_neg_one hj, hq, Conditions]

/-- The signed Q has nonzero symbol at a prime with a valid discriminant.
A zero character would make Q zero and the discriminant a square. -/
private theorem prime_q_symbol {n : ℕ} (hp : n.Prime) (p : LucasParams)
    (hj : jacobiSym p.D n = -1) : jacobiSym p.Q n ≠ 0 := by
  let _ : Fact n.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym n p.Q, Ne, legendreSym.eq_zero_iff]
  exact lucasQ_ne_zero_of_discriminant n p.D p.P p.Q p.discr hj

/-- For odd primes multiply the signed Euler identity by Q.
This gives exactly the comparison performed at the end of the Lucas loop. -/
private theorem prime_euler {n : ℕ} (hp : n.Prime) (ho : Odd n) (q : ℤ) :
    (q : ZMod n) ^ ((n + 1) / 2) = (q : ZMod n) * (jacobiSym q n : ZMod n) := by
  let _ : Fact n.Prime := ⟨hp⟩
  rw [lucasOdd_half_succ n ho, pow_succ', ← jacobiSym.legendreSym.to_jacobiSym n q,
    legendreSym.eq_pow]

/-- Odd primes pass the checked Lucas implementation for any valid Jacobi-minus-one parameters.
Combine the strong test, the finite-field companion identity and the signed Euler computation. -/
theorem checked_prime {n : ℕ} (hp : n.Prime) (ho : Odd n) (p : LucasParams)
    (hj : jacobiSym p.D n = -1) : checkedLucas n p = true := by
  let _ : Fact n.Prime := ⟨hp⟩
  have hd : ¬IsSquare ((p.P : ZMod n) * p.P - 4 * p.Q) := by
    simpa only [p.discr, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] using
      lucasDiscriminant_not_isSquare_of_jacobi_neg_one hj
  have hu : lucasUZMod n p.P p.Q (lucasProbablePrimeIndex n p.D) = 0 := by
    rw [lucasProbablePrimeIndex_of_jacobi_eq_neg_one hj]
    exact lucasUZMod_prime_eq_zero n p.P p.Q hd
  have hs := strongLucas_of_prime_U_index_zero p hu
  exact
    (checked_iff ho p hj).mpr
      ⟨prime_q_symbol hp p hj, hs, lucasVZMod_prime_eq_two_mul n p.P p.Q hd, prime_euler hp ho p.Q⟩

/-- The natural P in Method A*. Only the special magnitude five changes P. -/
def paramP (m : ℕ) : ℕ :=
  if m = 5 then 5 else 1

/-- Magnitude of Q, with the extra unit for a negative discriminant. -/
def magQ (m : ℕ) : ℕ :=
  if m = 5 then 5 else m / 4 + if m % 4 = 3 then 1 else 0

/-- Negative Q occurs for positive discriminants other than the special case five. -/
abbrev negQ (m : ℕ) : Prop :=
  m ≠ 5 ∧ m % 4 ≠ 3

/-- A negative coefficient uses the factor n-1 in the natural congruences. -/
def residue (n : ℕ) (b : Prop) [Decidable b] (m : ℕ) : ℕ :=
  (if b then n - 1 else 1) * m

/-- Modular casting identifies the natural and signed encodings for positive n.
This applies to the representation of both Q and the discriminant. -/
private theorem cast_sign {n : ℕ} (hn : 0 < n) (b : Prop) [Decidable b] (m : ℕ) :
    (residue n b m : ZMod n) = (signed b m : ZMod n) := by
  by_cases hb : b
  · simp only [residue, signed, hb, ↓reduceIte, Nat.cast_mul, Nat.cast_sub hn, ZMod.natCast_self,
      Nat.cast_one, zero_sub, neg_one_mul, Int.cast_neg, Int.cast_natCast]
  · simp only [residue, signed, hb, ↓reduceIte, one_mul, Int.cast_natCast]

/-- The signed Q supplied by the implementation. The sign test is decidable by reduction. -/
def paramQ (m : ℕ) : ℤ :=
  signed (negQ m) (magQ m)

/-- The implementation's Method A* fields satisfy D = P² - 4Q.
Use m modulo four for both ordinary signs and handle the exceptional five explicitly. -/
theorem params_discr {m : ℕ} (ho : Odd m) :
    selfridgeD m = (paramP m : ℤ) * paramP m - 4 * paramQ m := by
  by_cases h5 : m = 5
  · subst m
    decide
  have he : (m : ℤ) = (↑(m % 4) : ℤ) + 4 * ↑(m / 4) := by exact_mod_cast (Nat.mod_add_div m 4).symm
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ho) with h | h
  · rw [h] at he
    have hm : m % 4 ≠ 3 := by
      rw [h]; decide
    simp only [selfridgeD_of_mod_four_eq_one h, paramP, h5, ↓reduceIte, Int.natCast_one, paramQ,
      signed, magQ, hm, Nat.add_zero, ite_eq_left (show negQ m from ⟨h5, hm⟩)]
    rw [he]
    ring
  · rw [h] at he
    simp only [selfridgeD_of_mod_four_eq_three h, paramP, h5, ↓reduceIte, Int.natCast_one, paramQ,
      signed, magQ, h, Int.natCast_add, ite_eq_right (show ¬negQ m from fun hq ↦ hq.2 h)]
    rw [he]
    ring

/-- Package the actual BigNat fields for the existing strong Lucas theorems.
The oddness proof fixes the sign and discharges the integer discriminant identity. -/
def params (m : ℕ) (ho : Odd m) : LucasParams :=
  ⟨selfridgeD m, paramP m, paramQ m, params_discr ho⟩

/-- Coefficients of (p+t)^k with t²=d, in the order used by lucas_pair.
Only the specification uses this unreduced recurrence. The evaluator keeps modular registers. -/
def pair (p d : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 =>
    let v := pair p d k
    (p * v.1 + d * v.2, v.1 + p * v.2)

/-- Natural numerator in the U congruences, using the inverse of two modulo odd n. -/
def u (n p d k : ℕ) : ℕ :=
  2 * ((n + 1) / 2) ^ k * (pair p d k).2

/-- Natural numerator in the V congruences, using the constant coefficient. -/
def v (n p d k : ℕ) : ℕ :=
  2 * ((n + 1) / 2) ^ k * (pair p d k).1

/-- The modulus-dependent natural half represents the inverse of two for every odd n.
Double the natural quotient and then cancel the factor in the residue ring. -/
private theorem cast_half {n : ℕ} (ho : Odd n) :
    (↑((n + 1) / 2 : ℕ) : ZMod n) = (2 : ZMod n)⁻¹ := by
  have hd : 2 ∣ n + 1 := even_iff_two_dvd.mp (ho.add_odd (by decide : Odd 1))
  have he : (2 : ZMod n) * ↑((n + 1) / 2 : ℕ) = 1 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, ZMod.natCast_self,
      zero_add] using congrArg (fun x : ℕ ↦ (x : ZMod n)) (Nat.mul_div_cancel' hd)
  rw [← lucasModHalf_twice n ho (↑((n + 1) / 2 : ℕ)), he, lucasModHalf, mul_one]

/-- Natural coefficient extraction agrees with both Lucas residues at every index.
Induct using the modular halving identities. The integer parameters may have either sign. -/
theorem pair_cast {n p d : ℕ} {P Q : ℤ} (ho : Odd n) (hp : (p : ZMod n) = P)
    (hd : (d : ZMod n) = ((P * P - 4 * Q : ℤ) : ZMod n)) (k : ℕ) :
    (u n p d k : ZMod n) = lucasUZMod n P Q k ∧ (v n p d k : ZMod n) = lucasVZMod n P Q k := by
  induction k with
  | zero =>
    simp only [u, v, pair, pow_zero, mul_one, mul_zero, lucasUZMod, lucasVZMod, lucasU_zero,
      lucasV_zero, Nat.cast_zero, Int.cast_zero, Nat.cast_ofNat, Int.cast_ofNat, and_self]
  | succ k
    ih =>
    rw [← lucasUZMod_succ_half n ho, ← lucasVZMod_succ_half n ho, ← ih.1, ← ih.2, ← hp, ← hd]
    simp only [u, v, pair, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add, cast_half ho,
      pow_succ, lucasModHalf]
    constructor <;> ring

/-- The exact strong-hit indices used by the implementation.
The companion exponents are counted backwards, from i=s down to i=1. -/
def StrongHit (n p d s : ℕ) : Prop :=
  u n p d ((n + 1) / 2 ^ s) % n = 0 ∨ ∃ i, 0 < i ∧ i ≤ s ∧ v n p d ((n + 1) / 2 ^ i) % n = 0

/-- Reverse the strong companion index without any truncated division.
Use the exact decomposition, split off the denominator and cancel it. -/
private theorem reverse_index {m r : ℕ} (hr : r < padicValNat 2 m) :
    m / 2 ^ (padicValNat 2 m - r) = Nat.divMaxPow m 2 * 2 ^ r := by
  apply Nat.div_eq_of_eq_mul_left (Nat.pow_pos (by decide : 0 < 2))
  rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hr.le, Nat.divMaxPow_mul_pow_padicValNat]

/-- A zero residue gives the corresponding natural zero remainder.
The trivial residue on the right is the cast of zero. -/
private theorem mod_zero {n a : ℕ} (h : (a : ZMod n) = 0) : a % n = 0 := by
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a n).mp h)

/-- A finite strong Lucas pass gives a witness with the indexing used by strong_hit.
The hit is either the initial U check or a V check strictly before the terminal V. -/
theorem strong_hit {n p d : ℕ} (ho : Odd n) (x : LucasParams) (hj : jacobiSym x.D n = -1)
    (hp : (p : ZMod n) = x.P) (hd : (d : ZMod n) = (x.D : ZMod n))
    (hit : IsStrongLucasProbablePrime n x) : StrongHit n p d (padicValNat 2 (n + 1)) := by
  rw [x.discr] at hd
  have huv := pair_cast ho hp hd
  simp only [IsStrongLucasProbablePrime, strongLucasOddPart, strongLucasTwoAdicExponent,
    lucasProbablePrimeIndex_of_jacobi_eq_neg_one hj, List.mem_range] at hit
  rcases hit with hu | ⟨r, hr, hv⟩
  · exact
      Or.inl
        (mod_zero
          ((huv _).1.trans
            (by
              rw [quotient_eq_divMaxPow]; exact hu)))
  · refine Or.inr ⟨_, Nat.sub_pos_of_lt hr, Nat.sub_le _ _, ?_⟩
    apply mod_zero
    rw [(huv _).2, reverse_index hr]
    exact hv

/-- The two natural-remainder branches of the Euler check.
The sign determines whether to compare directly or add the representative of Q. -/
def EulerPass (n q : ℕ) (symbol : ℤ) : Prop :=
  (symbol = 1 ∧ q ^ ((n + 1) / 2) % n = q % n) ∨ (symbol = -1 ∧ (q ^ ((n + 1) / 2) + q) % n = 0)

/-- A nonzero Jacobi symbol lets us translate the multiplied Euler equality for any modulus.
Casting preserves powers and the negative branch is an additive zero test. -/
private theorem euler_pass {n q : ℕ} {Q : ℤ} (hq : (q : ZMod n) = Q) (hj : jacobiSym Q n ≠ 0)
    (he : (Q : ZMod n) ^ ((n + 1) / 2) = (Q : ZMod n) * (jacobiSym Q n : ZMod n)) :
    EulerPass n q (jacobiSym Q n) := by
  rcases (jacobiSym.trichotomy Q n).resolve_left hj with h | h
  · refine Or.inl ⟨h, (ZMod.natCast_eq_natCast_iff' _ _ n).mp ?_⟩
    rw [Nat.cast_pow, hq, he, h, Int.cast_one, mul_one]
  · refine Or.inr ⟨h, mod_zero ?_⟩
    rw [Nat.cast_add, Nat.cast_pow, hq, he, h, Int.cast_neg, Int.cast_one, mul_neg_one,
      neg_add_cancel]

/-- The Lucas pass obligations in natural arithmetic, with signed Jacobi symbols.
Both witnesses are exposed. Only the comparison with the specification uses the raw powers. -/
def LucasPass (n : ℕ) : Prop :=
  ∃ m s : ℕ,
    let d := residue n (m % 4 = 3) m
    let q := residue n (negQ m) (magQ m)
    5 ≤ m ∧
      m < 3 * n ∧
      m % 2 = 1 ∧
      signedJacobi m (m % 4 = 3) n = -1 ∧
      Split (n + 1) s ∧
      StrongHit n (paramP m) d s ∧
      v n (paramP m) d (n + 1) % n = 2 * q % n ∧ EulerPass n q (signedJacobi (magQ m) (negQ m) n)

/-- Given a valid magnitude for odd n, a successful shared Lucas check supplies lucas_pass.
Cast the natural encodings of P, D and Q, and take the exact two-adic exponent of n+1. -/
theorem lucas_pass {n m : ℕ} (ho : Odd n) (h5 : 5 ≤ m) (hlt : m < 3 * n) (hm : Odd m)
    (hj : jacobiSym (selfridgeD m) n = -1) (hc : checkedLucas n (params m hm) = true) :
    LucasPass n := by
  let x := params m hm
  have hp : (paramP m : ZMod n) = x.P := (Int.cast_natCast _).symm
  have hd : (residue n (m % 4 = 3) m : ZMod n) = (x.D : ZMod n) := by
    rw [cast_sign ho.pos, signed_eq_selfridgeD hm]
    rfl
  have hq : (residue n (negQ m) (magQ m) : ZMod n) = (x.Q : ZMod n) := cast_sign ho.pos _ _
  obtain ⟨hz, hs, hv, he⟩ := (checked_iff ho x hj).mp hc
  refine
    ⟨m, _, h5, hlt, Nat.odd_iff.mp hm, by rwa [signedJacobi_eq _ _ ho, signed_eq_selfridgeD hm],
      split_even (Nat.succ_ne_zero n) (ho.add_odd (by decide : Odd 1)), strong_hit ho x hj hp hd hs,
      (ZMod.natCast_eq_natCast_iff' _ _ n).mp ?_, by
      rw [signedJacobi_eq _ _ ho]; exact euler_pass hq hz he⟩
  rw [x.discr] at hd
  rw [(pair_cast ho hp hd _).2, hv, Nat.cast_mul, Nat.cast_ofNat, hq]

/-- The ordinary strong test on odd inputs, using UVQ and the same companion scan.
The terminal V and Euler comparisons belong only to the strengthened evaluator. -/
def ordinaryLucas (n : ℕ) (p : LucasParams) : Bool :=
  let x := lucasUVQ n p.P p.Q (strongLucasOddPart n p.D)
  (x.u == 0) || lucasVScan n x.v x.qk (strongLucasTwoAdicExponent n p.D)

/-- For odd n the ordinary test implements the strong U-or-V disjunction.
The shared state computes the same flag before its two extra comparisons. -/
theorem ordinary_iff {n : ℕ} (ho : Odd n) (p : LucasParams) :
    ordinaryLucas n p = true ↔ IsStrongLucasProbablePrime n p := by
  rw [← strong_flag ho p]
  simp only [ordinaryLucas, lucasStrengthenedState, lucasStrengthenedScan_strong]

end PseudoPrime.PrimeTest.BigNat
