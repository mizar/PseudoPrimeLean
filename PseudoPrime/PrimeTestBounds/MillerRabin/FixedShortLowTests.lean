/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSupply

/-! # Reducing the low Miller–Rabin range to smooth counts and signed tests -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At log height at least 24.5 the constant part of the corrected
coefficient suffices to include every prime through 96. -/
theorem fixedShort_ge_96 {L : ℝ} (h : 24.5 ≤ L) : 96 ≤ fixedShortCutoff L := by
  refine le_trans ?_ (le_max_right _ _)
  have hs := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 24.5) h 2
  exact
    (by norm_num only : (96 : ℝ) ≤ 24.5 ^ 2 * 0.16).trans
      (mul_le_mul hs (le_max_left _ _) (by norm_num only) (sq_nonneg L))

/-- The signed smooth products and the two tests suffice for the low
range. At the two exceptional bands take b = 4 and provide the uniform
triple comparison separately. All factor restrictions follow from passage. -/
theorem fixedShort_low_tests {n b : ℕ} {X : ℝ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hl : 24.5 ≤ Real.log n) (hx : 96 ≤ X)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hs : SmoothSupply n X)
    (hb : 0 < b) (h1 : SingleMassAbove b (Real.log n) X) (h2 : FamilyMassAbove b (Real.log n) X)
    (hu : UniformKorseltTriple n → HasRejectingPrime n X) : HasRejectingPrime n X := by
  by_contra hno
  have ht (p : ℕ) (hp : p.Prime) (hpX : (p : ℝ) ≤ X) :
    PrimeTest.StrongMillerRabinPass n (p : ZMod n) :=
    Classical.byContradiction fun h ↦ hno ⟨p, hp, hpX, h⟩
  exact
    hno
      (fixedShort_local_cases hn ho hc (hs.squarefree hn ho hx ht)
        (fun p hp hd ↦ (hs.prime_cube hn ho hc hl ht p hp hd).le) hg hb h1 h2 hu)

/-- Ordinary cells need only the two tests. The same multiplier-three
test handles both the quotient family and the uniform triple. -/
theorem fixedShort_low_regular {n : ℕ} {X : ℝ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hl : 24.5 ≤ Real.log n) (hx : 96 ≤ X)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hs : SmoothSupply n X)
    (h1 : SingleMassAbove 3 (Real.log n) X) (h3 : SignedMassAbove (Real.log n) X) :
    HasRejectingPrime n X := by
  exact
    fixedShort_low_tests hn ho hc hl hx hg hs (by decide : 0 < 3) h1 h3.family
      (fun hu ↦ h3.witness hn ho hu hg)

/-- For an odd n greater than one, reduce the full corrected test under
GRH to the numerical comparisons. Only the exceptional low branch needs
a separate uniform witness. Neither alternative assumes a factor bound. -/
theorem fixedShort_criterion_of_tests {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (supply :
      24.5 ≤ Real.log n → Real.log n ≤ 645.606 → SmoothSupply n (fixedShortCutoff (Real.log n)))
    (low :
      24.5 ≤ Real.log n →
        Real.log n ≤ 645.606 →
          let L := Real.log n
          let X := fixedShortCutoff L
          (SingleMassAbove 3 L X ∧ SignedMassAbove L X) ∨
            (SingleMassAbove 4 L X ∧
              FamilyMassAbove 4 L X ∧ (UniformKorseltTriple n → HasRejectingPrime n X)))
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
  refine fixedShort_criterion_of_mass hn ho hg ?_ mid late
  intro hc ha hb
  have hs := supply ha hb
  rcases low ha hb with ⟨h1, h3⟩ | ⟨h1, h4, hu⟩
  · exact fixedShort_low_regular hn ho hc ha (fixedShort_ge_96 ha) hg hs h1 h3
  exact fixedShort_low_tests hn ho hc ha (fixedShort_ge_96 ha) hg hs (by decide : 0 < 4) h1 h4 hu

end PseudoPrime.PrimeTestBounds.MillerRabin
