/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.NumberField.DedekindZetaPrimeSeries
import Mathlib.RingTheory.QuasiFinite.Basic

/-! # Dedekind Euler products indexed by rational primes -/

public section

namespace PseudoPrime.AnalyticNumberTheory.NumberField

/-- The finite product of Dedekind Euler factors over the prime ideals above a rational
prime. The definition also accepts a natural number as the index. -/
@[expose]
noncomputable def dedekindLocalEulerFactor (K : Type) [Field K] [NumberField K] (p : ℕ) (s : ℂ) :
    ℂ :=
  letI :=
    (Algebra.QuasiFinite.finite_primesOver (S := NumberField.RingOfIntegers K)
        (Ideal.span {(p : ℤ)})).fintype
  Finset.univ.prod fun P : (Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K) ↦
    (1 - (P.val.absNorm : ℂ) ^ (-s))⁻¹

/-- A prime ideal above a rational prime is nonzero, and hence prime as an element
of the integral ideal monoid. -/
private def primeIdealOfRationalFiber (K : Type) [Field K] [NumberField K] (p : Nat.Primes)
    (P : (Ideal.span {(p.val : ℤ)}).primesOver (NumberField.RingOfIntegers K)) :
    IntegralIdealPrime K :=
  ⟨P.val,
    (Ideal.prime_iff_isPrime
          (Ideal.ne_bot_of_mem_primesOver
            (fun h ↦ p.property.ne_zero (Int.natCast_eq_zero.mp (Ideal.span_singleton_eq_bot.mp h)))
            P.property)).mpr
      P.property.1⟩

/-- The prime ideals of a number field are partitioned into finite fibers over the
rational primes. The base prime is the absolute norm of the contraction to the integers. -/
private noncomputable def rationalPrimeFiberEquiv (K : Type) [Field K] [NumberField K] :
    (Σ p : Nat.Primes, (Ideal.span {(p.val : ℤ)}).primesOver (NumberField.RingOfIntegers K)) ≃
      IntegralIdealPrime K :=
  Equiv.ofBijective (fun P ↦ primeIdealOfRationalFiber K P.1 P.2)
    (by
      constructor
      · rintro ⟨p, P⟩ ⟨q, Q⟩ h
        have hPQ : P.val = Q.val := congrArg Subtype.val h
        have hspan : Ideal.span {(p.val : ℤ)} = Ideal.span {(q.val : ℤ)} :=
          (Ideal.over_def P.val _).trans (hPQ ▸ (Ideal.over_def Q.val _).symm)
        have hpq := congrArg Ideal.absNorm hspan
        rw [Ideal.absNorm_span_natCast, Ideal.absNorm_span_natCast, Module.finrank_self, pow_one,
          pow_one] at hpq
        have he : p = q := Subtype.ext hpq
        subst q
        exact congrArg (Sigma.mk p) (Subtype.ext hPQ)
      · intro P
        have hn : P.val ≠ ⊥ := P.property.ne_zero
        have hP : P.val.IsPrime := (Ideal.prime_iff_isPrime hn).mp P.property
        let I := P.val.under ℤ
        have hI : I.IsPrime := Ideal.IsPrime.under ℤ P.val
        have hp : I.absNorm.Prime :=
          (Int.prime_absNorm I).mpr ((Ideal.prime_iff_isPrime (Ideal.under_ne_bot ℤ hn)).mpr hI)
        refine ⟨⟨⟨I.absNorm, hp⟩, ⟨P.val, hP, ⟨Int.ideal_span_absNorm_eq_self I⟩⟩⟩, ?_⟩
        exact Subtype.ext rfl)

/-- The Dedekind zeta Euler product can be indexed by rational primes. Each term is the
finite product of the factors above that prime, including the ramified case. -/
theorem hasProd_dedekindZeta_rational (K : Type) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ dedekindLocalEulerFactor K p.val s)
      (NumberField.dedekindZeta K s) := by
  let e := rationalPrimeFiberEquiv K
  have h := e.hasProd_iff.mpr (hasProd_dedekindZeta K hs)
  refine h.sigma fun p ↦ ?_
  unfold dedekindLocalEulerFactor
  let _ :=
    (Algebra.QuasiFinite.finite_primesOver (S := NumberField.RingOfIntegers K)
        (Ideal.span {(p.val : ℤ)})).fintype
  change
    HasProd
      (fun P : (Ideal.span {(p.val : ℤ)}).primesOver (NumberField.RingOfIntegers K) ↦
        (1 - primeIdealZetaWeight K s (primeIdealOfRationalFiber K p P))⁻¹)
      _
  simpa only [primeIdealZetaWeight, primeIdealOfRationalFiber] using
    (hasProd_fintype fun P : (Ideal.span {(p.val : ℤ)}).primesOver (NumberField.RingOfIntegers K) ↦
      (1 - (P.val.absNorm : ℂ) ^ (-s))⁻¹)

end PseudoPrime.AnalyticNumberTheory.NumberField
