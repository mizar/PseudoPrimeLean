/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortQuotient
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassCover
import PseudoPrime.PrimeTestBounds.MillerRabin.LocalEvenWitness

/-! # Large local indices in the two low comparisons -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A test for the nonprincipal quotient family. The multiplier b is
three in ordinary cells and four in the two exceptional bands. Each
character has log conductor at most two thirds of the height L. -/
def FamilyMassAbove (b : ℕ) (L X : ℝ) : Prop :=
  ∃ (f : ℝ → ℝ) (N : ℕ),
    ShortTest f N ∧ (b : ℝ) * (2 * L / 3 + compactEvenGamma f) < traceMass b X f N

/-- The ordinary triple test already supplies the family test with
multiplier three, by cancelling the factor three in the conductor bound. -/
theorem SignedMassAbove.family {L X : ℝ} (h : SignedMassAbove L X) : FamilyMassAbove 3 L X := by
  obtain ⟨f, R, K, N, he, hc, hs, h0, hr, ht, hk, hf, hp, hm⟩ := h
  refine ⟨f, N, ⟨he, hc, hs, h0, ht, R, K, hr, hk, hf, hp⟩, ?_⟩
  rw [Nat.cast_ofNat, trace_mass_three]
  linarith only [hm]

/-- For a prime divisor q with q³ at most n², a subgroup containing all
passing residues and having index greater than b yields a rejecting prime.
The quotient excludes simultaneous passage of all covered primes. -/
theorem FamilyMassAbove.local_witness {n q b : ℕ} [NeZero q] {X : ℝ}
    (h : FamilyMassAbove b (Real.log n) X) (hn : 1 < n) (ho : Odd n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hq : q.Prime) (hqn : q ∣ n)
    (hs : q ^ 3 ≤ n ^ 2) (hb : 0 < b) (H : Subgroup (ZMod q)ˣ) (hi : b < H.index)
    (hpass :
      ∀ a : ℕ,
        PrimeTest.StrongMillerRabinPass n (a : ZMod n) →
          ∃ u : (ZMod q)ˣ, u ∈ H ∧ (u : ZMod q) = (a : ZMod q)) :
    HasRejectingPrime n X := by
  obtain ⟨f, N, hf, ht⟩ := h
  have hl :=
    Real.log_le_log (pow_pos (Nat.cast_pos.mpr hq.pos : (0 : ℝ) < q) 3)
      (show (q : ℝ) ^ 3 ≤ (n : ℝ) ^ 2 by exact_mod_cast hs)
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hl
  have hu : Real.log q ≤ 2 * Real.log n / 3 := by linarith only [hl]
  by_contra hno
  have hm := neg_one_mem_of_local_pass hn ho hqn H hpass
  have he :=
    hf.quotient_le hg hq hb hi hm (X := X) fun p hp hx ↦
      hpass p (Classical.byContradiction fun he ↦ hno ⟨p, hp, hx, he⟩)
  exact
    (not_lt_of_ge (he.trans (mul_le_mul_of_nonneg_left (add_le_add_left hu _) (Nat.cast_nonneg b))))
      ht

end PseudoPrime.PrimeTestBounds.MillerRabin
