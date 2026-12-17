/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTrace
import PseudoPrime.PrimeTestBounds.MillerRabin.LocalEvenWitness
import PseudoPrime.LLS.Theorem11S1Subgroup
import PseudoPrime.AnalyticNumberTheory.Arithmetic.PrimitiveComparison
import PseudoPrime.NumberTheory.DirichletCharacterParity
import PseudoPrime.LLS.PaperStatements.GammaSignedPrefixCharacterBounds

/-! # The one-character comparison at a small local modulus -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The single-character comparison at height L. The test beats the
log conductor bound (L + log b)/2 and the gamma term at the same cutoff X. -/
def SingleMassAbove (b : ℕ) (L X : ℝ) : Prop :=
  ∃ (f : ℝ → ℝ) (N : ℕ),
    ShortTest f N ∧ (L + Real.log b) / 2 + compactEvenGamma f < traceMass 1 X f N

/-- A primitive even nonprincipal character taking value one on the
covered primes must satisfy the opposite mass inequality. Use its real
part, which is between minus one and one on every residue. -/
theorem ShortTest.single_le {f : ℝ → ℝ} {N d : ℕ} [NeZero d] (hf : ShortTest f N)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hp : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even) {X : ℝ}
    (ht : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → χ p = 1) :
    traceMass 1 X f N ≤ Real.log d + compactEvenGamma f := by
  refine le_trans (trace_mass_le f N (fun m ↦ (χ m).re) ?_ ?_) (hf.arith_le hg hd hp hne he)
  · intro m
    exact abs_le.mp ((Complex.abs_re_le_norm _).trans (χ.norm_le_one m))
  · intro m hm hx
    have h := ht m.minFac (Nat.minFac_prime hm.ne_one) hx
    conv_lhs => rw [← hm.minFac_pow_factorization_eq]
    rw [Nat.cast_pow, map_pow, h, one_pow, Complex.one_re]

/-- A successful comparison rules out every even nonprincipal character
of log level at most (L + log b)/2 that is trivial on all covered primes.
Passing to the inducing character preserves evenness and these values. -/
theorem SingleMassAbove.excludes {b : ℕ} {L X : ℝ} (h : SingleMassAbove b L X)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) (he : χ.Even)
    (hq : Real.log q ≤ (L + Real.log b) / 2) (ht : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → χ p = 1) :
    False := by
  obtain ⟨f, N, hf, hx⟩ := h
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hp := AnalyticNumberTheory.Arithmetic.primitiveCharacter_ne_one χ hne
  have h1 := AnalyticNumberTheory.DirichletL.character_level_ne_one_of_ne_one hp
  have h2 : 2 ≤ χ.conductor :=
    Nat.succ_le_iff.mpr (Nat.lt_of_le_of_ne (NeZero.pos χ.conductor) (Ne.symm h1))
  have hl :=
    Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos χ.conductor))
      (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level))
  have hb :=
    hf.single_le hg h2 χ.primitiveCharacter_isPrimitive hp
      ((NumberTheory.primitiveCharacter_even_iff χ).mpr he) (X := X)
      (fun p hpr hx ↦ LLS.PaperStatements.primitiveCharacter_apply_one_of_apply_one χ (ht p hpr hx))
  exact (not_lt_of_ge (hb.trans (add_le_add_left (hl.trans hq) _))) hx

/-- If every pass maps into a proper subgroup at a small divisor level,
the one-character comparison gives a rejecting prime. The passing residue
minus one guarantees that the pulled-back quotient character is even. -/
theorem SingleMassAbove.local_witness {n q b : ℕ} [NeZero q] {X : ℝ}
    (h : SingleMassAbove b (Real.log n) X) (hn : 1 < n) (ho : Odd n) (hqn : q ∣ n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hq : Real.log q ≤ (Real.log n + Real.log b) / 2) (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤)
    (hpass :
      ∀ a : ℕ,
        PrimeTest.StrongMillerRabinPass n (a : ZMod n) →
          ∃ u : (ZMod q)ˣ, u ∈ H ∧ (u : ZMod q) = (a : ZMod q)) :
    HasRejectingPrime n X := by
  have : Nontrivial ((ZMod q)ˣ ⧸ H) := QuotientGroup.nontrivial_iff.mpr hH
  obtain ⟨x, hx⟩ := exists_ne (1 : (ZMod q)ˣ ⧸ H)
  obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity ((ZMod q)ˣ ⧸ H) ℂ hx
  have he : (LLS.pullbackCharacter χ).Even := by
    change (LLS.pullbackCharacter χ) (-1) = 1
    simpa only [Units.val_neg, Units.val_one] using
      LLS.pullbackCharacter_eq_one_of_mem χ (neg_one_mem_of_local_pass hn ho hqn H hpass)
  by_contra hno
  apply h.excludes hg (LLS.pullbackCharacter_ne_one_of_ne_one χ hχ) he hq
  intro p hp hx
  obtain ⟨u, hu, heq⟩ := hpass p (Classical.byContradiction fun h ↦ hno ⟨p, hp, hx, h⟩)
  rw [← heq, LLS.pullbackCharacter_eq_one_of_mem χ hu]

end PseudoPrime.PrimeTestBounds.MillerRabin
