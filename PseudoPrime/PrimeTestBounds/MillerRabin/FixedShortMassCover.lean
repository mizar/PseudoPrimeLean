/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSignedMass
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortReduction

/-! # From signed mass certificates to the corrected Miller–Rabin criterion -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A normalized compact test with nonnegative Fourier transform and
inverse-square decay whose weighted mass at X beats twice the height L
plus three archimedean terms. The support is truncated only after its
last nonzero term. This is the comparison for uniform triples. -/
def SignedMassAbove (L X : ℝ) : Prop :=
  ∃ (f : ℝ → ℝ) (R K : ℝ) (N : ℕ),
    Function.Even f ∧
      Continuous f ∧
      HasCompactSupport f ∧
      f 0 = 1 ∧
      (∀ x, R < |x| → f x = 0) ∧
      (∀ m : ℕ, N ≤ m → f (Real.log m) = 0) ∧
      0 ≤ K ∧
      (∀ t, ‖splineAngularFourier f t‖ ≤ K / (1 / 4 + t ^ 2)) ∧
      (∀ t, 0 ≤ (splineAngularFourier f t).re) ∧
      2 * L + 3 * compactEvenGamma f < signedPairMass f X N

/-- Raising the base cutoff can only increase the guaranteed mass.
Each newly covered prime power takes its actual weight instead of a minimum. -/
theorem signedPairMass_mono (f : ℝ → ℝ) (N : ℕ) {X Y : ℝ} (h : X ≤ Y) :
    signedPairMass f X N ≤ signedPairMass f Y N := by
  unfold signedPairMass
  apply Finset.sum_le_sum
  intro m _
  dsimp only
  by_cases hx : (m.minFac : ℝ) ≤ X
  · rw [ite_eq_left hx, ite_eq_left (hx.trans h)]
  rw [ite_eq_right hx]
  split
  · exact min_le_left _ _
  exact le_rfl

/-- A test certified at a larger height and a smaller cutoff still works.
Use monotonicity of the mass and preserve the strict comparison. -/
theorem SignedMassAbove.weaken {L U X Y : ℝ} (h : SignedMassAbove U X) (hl : L ≤ U) (hx : X ≤ Y) :
    SignedMassAbove L Y := by
  obtain ⟨f, R, K, N, he, hc, hs, h0, hr, ht, hk, hf, hp, hm⟩ := h
  refine ⟨f, R, K, N, he, hc, hs, h0, hr, ht, hk, hf, hp, ?_⟩
  exact lt_of_le_of_lt (by linarith only [hl]) (hm.trans_le (signedPairMass_mono f N hx))

/-- On positive heights the squared height and the nonnegative clamped
coefficient both increase. Hence a lower endpoint suffices for a fixed cutoff. -/
theorem fixedShortCutoff_mono : MonotoneOn fixedShortCutoff (Set.Ioi 0) := by
  intro a ha b hb hab
  apply max_le_max le_rfl
  exact
    mul_le_mul (pow_le_pow_left₀ (le_of_lt ha) hab 2)
      (max_le_max le_rfl (fixedShortCoeff_mono ha hb hab))
      (le_trans (by norm_num only) (le_max_left _ _)) (sq_nonneg _)

/-- A single strict mass bound at the upper height covers the closed cell
when the fixed base cutoff is admissible at its positive lower height. -/
theorem SignedMassAbove.cell {a b L X : ℝ} (h : SignedMassAbove b X) (ha : 0 < a) (hl : a ≤ L)
    (hu : L ≤ b) (hx : X ≤ fixedShortCutoff a) : SignedMassAbove L (fixedShortCutoff L) := by
  exact h.weaken hu (hx.trans (fixedShortCutoff_mono ha (ha.trans_le hl) hl))

/-- Apply a mass certificate to a uniform triple using the signed form of
the explicit formula under GRH. No positivity assumption on test values is needed. -/
theorem SignedMassAbove.witness {n : ℕ} {X : ℝ} (h : SignedMassAbove (Real.log n) X) (hn : 1 < n)
    (ho : Odd n) (hu : UniformKorseltTriple n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) : HasRejectingPrime n X := by
  obtain ⟨f, R, K, N, he, hc, hs, h0, hr, ht, hk, hf, hp, hm⟩ := h
  exact uniform_witness_of_signed_mass hn ho hu hg he hc hs h0 hr ht hk hf hp hm

/-- For odd n greater than one, the low witnesses and the two real signed
mass bounds suffice for the corrected test under GRH. The mass bounds are
independent of the arithmetic factorization of n. -/
theorem fixedShort_criterion_of_mass {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (low :
      ¬n.Prime →
        24.5 ≤ Real.log n →
        Real.log n ≤ 645.606 → HasRejectingPrime n (fixedShortCutoff (Real.log n)))
    (mid :
      727.75 ≤ Real.log n →
        Real.log n ≤ 6000 → SignedMassAbove (Real.log n) (fixedShortCutoff (Real.log n)))
    (late :
      8000 ≤ Real.log n →
        Real.log n ≤ 11000 → SignedMassAbove (Real.log n) (fixedShortCutoff (Real.log n))) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ fixedShortCutoff (Real.log n) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  exact
    fixedShort_criterion_of_ranges hn ho hg low (fun _ hu ha hb ↦ (mid ha hb).witness hn ho hu hg)
      (fun _ hu ha hb ↦ (late ha hb).witness hn ho hu hg)

end PseudoPrime.PrimeTestBounds.MillerRabin
