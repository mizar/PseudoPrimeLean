/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import PseudoPrime.AnalyticNumberTheory.NumberField.DedekindZetaRationalEuler

import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict

/-! # Absolute norms of primes in rational cyclotomic fields -/

public section

namespace PseudoPrime.AnalyticNumberTheory.NumberField

/-- The norm of a prime ideal over a rational prime `p` is `p` to its residue degree.
This is the input to the local Dedekind Euler factor. -/
private theorem absNorm_over_rat_prime {K : Type} [Field K] [NumberField K] (p : ℕ)
    (P : Ideal (NumberField.RingOfIntegers K)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    P.absNorm = p ^ P.inertiaDeg ℤ := by
  rw [← Ideal.absNorm_pow_inertiaDeg (Ideal.span {(p : ℤ)}) P, Ideal.absNorm_span_natCast,
    Module.finrank_self, pow_one]

/-- At a rational prime `p` prime to the level `q`, every prime ideal of the cyclotomic
field above `p` has norm `p ^ orderOf (p : ZMod q)`. -/
theorem cyclotomic_prime_norm_unramified {q p : ℕ} [NeZero q] [Fact p.Prime]
    (P : Ideal (NumberField.RingOfIntegers (CyclotomicField q ℚ))) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p : ℤ)})] (hpq : ¬p ∣ q) : P.absNorm = p ^ orderOf (p : ZMod q) := by
  let _ : IsCyclotomicExtension {q} ℚ (CyclotomicField q ℚ) :=
    CyclotomicField.isCyclotomicExtension q ℚ
  rw [absNorm_over_rat_prime p P,
    IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p (CyclotomicField q ℚ) P hpq]

/-- For a level `q = p ^ (k + 1) * m` with `p ∤ m`, the norms at `p` are determined
by the order of `p` modulo the prime-to-`p` part `m`. This handles the ramified Euler factors. -/
theorem cyclotomic_prime_norm_ramified {q p m k : ℕ} [NeZero q] [Fact p.Prime]
    (P : Ideal (NumberField.RingOfIntegers (CyclotomicField q ℚ))) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p : ℤ)})] (hq : q = p ^ (k + 1) * m) (hm : ¬p ∣ m) :
    P.absNorm = p ^ orderOf (p : ZMod m) := by
  let _ : IsCyclotomicExtension {q} ℚ (CyclotomicField q ℚ) :=
    CyclotomicField.isCyclotomicExtension q ℚ
  rw [absNorm_over_rat_prime p P,
    IsCyclotomicExtension.Rat.inertiaDeg_eq q (CyclotomicField q ℚ) P hq hm]

/-- The local Dedekind Euler factor at the rational prime `p` in the `q`th cyclotomic
field. Each prime ideal above `p` contributes the inverse of `1 - N(P) ^ (-s)`. -/
noncomputable def cyclotomicLocalEulerFactor (q p : ℕ) [NeZero q] (s : ℂ) : ℂ :=
  dedekindLocalEulerFactor (CyclotomicField q ℚ) p s

/-- If all prime ideals above `p` have norm `p ^ f`, their local factors combine to a
single factor raised to the number of prime ideals above `p`. -/
private theorem cyclotomic_local_factor_of_norm (q p f : ℕ) [NeZero q] (s : ℂ)
    (hnorm :
      ∀ P : (Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers (CyclotomicField q ℚ)),
        P.val.absNorm = p ^ f) :
    cyclotomicLocalEulerFactor q p s =
      (1 - ((p ^ f : ℕ) : ℂ) ^ (-s))⁻¹ ^
        ((Ideal.span {(p : ℤ)}).primesOver
            (NumberField.RingOfIntegers (CyclotomicField q ℚ))).ncard := by
  classical
  unfold cyclotomicLocalEulerFactor dedekindLocalEulerFactor
  simp only [hnorm, Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card, Set.ncard,
    Set.encard, ENat.toNat_card]

/-- The Dedekind Euler factor at `p ∤ q` is determined by the order of `p` modulo `q`
and the number of primes above `p`. This is the ideal-side factor in the unramified comparison. -/
theorem cyclotomic_local_factor_unramified (q p : ℕ) [NeZero q] [Fact p.Prime] (hpq : ¬p ∣ q)
    (s : ℂ) :
    cyclotomicLocalEulerFactor q p s =
      (1 - ((p ^ orderOf (p : ZMod q) : ℕ) : ℂ) ^ (-s))⁻¹ ^
        ((Ideal.span {(p : ℤ)}).primesOver
            (NumberField.RingOfIntegers (CyclotomicField q ℚ))).ncard :=
  cyclotomic_local_factor_of_norm q p _ s (fun P ↦ cyclotomic_prime_norm_unramified P.val hpq)

/-- At a prime dividing `q = p ^ (k + 1) * m`, with `p ∤ m`, the residue degree used
in the Dedekind Euler factor is the order of `p` modulo `m`. -/
theorem cyclotomic_local_factor_ramified (q p m k : ℕ) [NeZero q] [Fact p.Prime]
    (hq : q = p ^ (k + 1) * m) (hm : ¬p ∣ m) (s : ℂ) :
    cyclotomicLocalEulerFactor q p s =
      (1 - ((p ^ orderOf (p : ZMod m) : ℕ) : ℂ) ^ (-s))⁻¹ ^
        ((Ideal.span {(p : ℤ)}).primesOver
            (NumberField.RingOfIntegers (CyclotomicField q ℚ))).ncard :=
  cyclotomic_local_factor_of_norm q p _ s (fun P ↦ cyclotomic_prime_norm_ramified P.val hq hm)

/-- The fundamental identity relates the number of primes above `p`, their common
ramification index and their common residue degree to the cyclotomic degree. -/
private theorem cyclotomic_prime_count_fundamental (q p : ℕ) [NeZero q] [Fact p.Prime] (K : Type)
    [Field K] [NumberField K] [IsCyclotomicExtension {q} ℚ K] :
    let I : Ideal ℤ := Ideal.span {(p : ℤ)}
    let B := NumberField.RingOfIntegers K
    (I.primesOver B).ncard * (I.ramificationIdxIn B * I.inertiaDegIn B) = q.totient := by
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  let B := NumberField.RingOfIntegers K
  let _ : IsGalois ℚ K := IsCyclotomicExtension.isGalois {q} ℚ K
  have hp : p.Prime := Fact.out
  let _ : I.IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn I B (K ≃ₐ[ℚ] K)
  rw [IsGaloisGroup.card_eq_finrank (K ≃ₐ[ℚ] K) ℚ K, IsCyclotomicExtension.Rat.finrank q K] at h
  exact h

/-- At an unramified prime, the number of prime ideals times the residue degree equals
the degree of the cyclotomic field. -/
theorem cyclotomic_prime_count_unramified (q p : ℕ) [NeZero q] [Fact p.Prime] (hpq : ¬p ∣ q) :
    ((Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers (CyclotomicField q ℚ))).ncard *
        orderOf (p : ZMod q) =
      q.totient := by
  let K := CyclotomicField q ℚ
  let _ : IsCyclotomicExtension {q} ℚ K := CyclotomicField.isCyclotomicExtension q ℚ
  have h := cyclotomic_prime_count_fundamental q p K
  dsimp only at h
  rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p K hpq,
    IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K hpq, one_mul] at h
  exact h

/-- At a ramified prime, canceling the degree of the prime-power cyclotomic part leaves
the totient of the prime-to-`p` part. -/
theorem cyclotomic_prime_count_ramified (q p m k : ℕ) [NeZero q] [Fact p.Prime]
    (hq : q = p ^ (k + 1) * m) (hm : ¬p ∣ m) :
    ((Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers (CyclotomicField q ℚ))).ncard *
        orderOf (p : ZMod m) =
      m.totient := by
  let K := CyclotomicField q ℚ
  let _ : IsCyclotomicExtension {q} ℚ K := CyclotomicField.isCyclotomicExtension q ℚ
  have hp : p.Prime := Fact.out
  have ht : q.totient = (p ^ (k + 1)).totient * m.totient := by
    rw [hq, Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hm).pow_left _)]
  have h := cyclotomic_prime_count_fundamental q p K
  dsimp only at h
  rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq q K hq hm,
    IsCyclotomicExtension.Rat.inertiaDegIn_eq q K hq hm, ← Nat.totient_prime_pow_succ hp, ht, ←
    Nat.mul_assoc, Nat.mul_comm _ ((p ^ (k + 1)).totient), Nat.mul_assoc] at h
  exact Nat.mul_left_cancel (Nat.totient_pos.mpr (pow_pos hp.pos _)) h

/-- The Euler product of the rational cyclotomic field, grouped by rational primes.
Its factors on the Dedekind side are the local terms computed by the norm formulas. -/
theorem hasProd_cyclotomicZeta (q : ℕ) [NeZero q] {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ cyclotomicLocalEulerFactor q p.val s)
      (NumberField.dedekindZeta (CyclotomicField q ℚ) s) :=
  hasProd_dedekindZeta_rational (CyclotomicField q ℚ) hs

end PseudoPrime.AnalyticNumberTheory.NumberField
