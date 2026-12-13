/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletL.FamilyHalfScaleBudget
public import PseudoPrime.AnalyticNumberTheory.DirichletL.UnconditionalHalfScaleBudget
public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.FamilyRegularizedGap

/-! # Unconditional primitive-family half-scale arithmetic budgets -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.LogFreeDensity

open Classical in
/-- There are fixed positive constants bounding the aggregate half-scale
arithmetic norm of any finite primitive nonprincipal family outside the reduced
exceptional conductors, with conductor four excluded. Split at height `H+1`,
apply the proved regularized near-one family estimate, and sum the individual
explicit remainders. The leading exponential error has no character-count factor.
All density, counting, truncation, and remainder estimates are unconditional;
only the displayed scale and exception-avoidance conditions remain. -/
theorem primitiveHalfScale_explicit :
    let A := LogFreeDensity.familyDensityExponent
    let B := LogFreeDensity.halfScaleLeadingCoeff
      let C := DirichletL.halfRemainderCoeff
      let K := DirichletL.localMultiplicityCoeff
      let T := DirichletL.localMultiplicityCoeff
      0 < A ∧
      0 < B ∧
      0 < C ∧
      0 < K ∧
      0 < T ∧
      ∀ (c : ℝ),
        0 < c →
          ∀ (H : ℕ),
            2 ≤ H →
              ∀ (x σ : ℝ),
                4 ≤ x →
                  (1 / 2 : ℝ) ≤ σ →
                  σ ≤ 1 →
                  A * (1 - σ) ≤ 1 / 2 →
                  2 * A * Real.log ((H + 1 + 1 : ℕ) : ℝ) ≤ Real.log x →
                  ∀ S : Finset (FamilyCharacterLabel (H + 1)),
                    (∀ p ∈ S, p.2.IsPrimitive) →
                      (∀ p ∈ S, p.2 ≠ 1) →
                      (∀ p ∈ S, p.1.val + 1 ≠ 4) →
                      (∀ p ∈ S,
                        p.1.val + 1 ∉
                          exceptionalExceptFour (H + 1) (1 - c / Real.log ((H + 1 : ℕ) : ℝ))) →
                      (∑ p ∈ S,
                          ‖Arithmetic.characterLogWeightedSum x p.2 -
                              Arithmetic.characterLogWeightedSum (x / 2) p.2‖) ≤
                        B * x * Real.exp (-(c / Real.log ((H + 1 : ℕ) : ℝ)) * Real.log x / 2) +
                          ∑ p ∈ S,
                            DirichletL.primitiveHalfScaleRemainderBudget (p.1.val + 1) x σ H C K
                              T := by
  obtain ⟨hA, hB, hnear⟩ := family_regularOff_at
  let C := DirichletL.halfRemainderCoeff
  let K := DirichletL.localMultiplicityCoeff
  let T := DirichletL.localMultiplicityCoeff
  obtain ⟨hC, hK, hT, hpart⟩ := DirichletL.logWeighted_half_truncated_at
  refine ⟨hA, hB, hC, hK, hT, ?_⟩
  intro c hc H hH x σ hx hσlo hσhi hδ hscale S hp hne hfour havoid
  have hx2 : 2 ≤ x := by linarith only [hx]
  have hH2 : 2 ≤ H + 1 := hH.trans (Nat.le_succ H)
  have hb := hnear c hc (H + 1) hH2 x σ hx2 hσlo hσhi hδ hscale S hfour havoid
  have hs :
    (∑ p ∈ S,
        ‖Arithmetic.characterLogWeightedSum x p.2 -
            Arithmetic.characterLogWeightedSum (x / 2) p.2‖) ≤
      (∑ p ∈ S,
          if hne : p.2 ≠ 1 then
            if _hp : p.2.IsPrimitive then
              ∑
                ρ ∈
                  DirichletL.completedZerosInRectangle p.2 hne
                    ((σ : ℂ) - ((H + 1 : ℕ) : ℝ) * Complex.I)
                    ((1 : ℂ) + ((H + 1 : ℕ) : ℝ) * Complex.I),
                ‖DirichletL.regularizedLogHalfZeroTerm p.2 x ρ‖
            else 0
          else 0) +
        ∑ p ∈ S, DirichletL.primitiveHalfScaleRemainderBudget (p.1.val + 1) x σ H C K T := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hps
    have hpn := hne p hps
    have hpp := hp p hps
    have hq := DirichletL.two_le_level_of_primitive_ne_one hpp hpn
    have hb := hpart (p.1.val + 1) hq p.2 hpp hpn (inv_ne_one.mpr hpn) x σ hx hσhi H hH
    rw [dite_eq_left hpn, dite_eq_left hpp]
    dsimp only [DirichletL.primitiveHalfScaleRemainderBudget]
    linarith only [hb]
  exact hs.trans (add_le_add hb le_rfl)

/-- There are fixed positive constants bounding the aggregate half-scale
arithmetic norm of any finite primitive nonprincipal family outside the reduced
exceptional conductors, with conductor four excluded. Split at height `H+1`,
apply the proved regularized near-one family estimate, and sum the individual
explicit remainders. The leading exponential error has no character-count factor.
All density, counting, truncation, and remainder estimates are unconditional;
only the displayed scale and exception-avoidance conditions remain. -/
theorem primitiveHalfScaleOff_at :
    ∃ A B : ℝ,
      let C := DirichletL.halfRemainderCoeff
      let K := DirichletL.localMultiplicityCoeff
      let T := DirichletL.localMultiplicityCoeff
      0 < A ∧
        0 < B ∧
        0 < C ∧
        0 < K ∧
        0 < T ∧
        ∀ (c : ℝ),
          0 < c →
            ∀ (H : ℕ),
              2 ≤ H →
                ∀ (x σ : ℝ),
                  4 ≤ x →
                    (1 / 2 : ℝ) ≤ σ →
                    σ ≤ 1 →
                    A * (1 - σ) ≤ 1 / 2 →
                    2 * A * Real.log ((H + 1 + 1 : ℕ) : ℝ) ≤ Real.log x →
                    ∀ S : Finset (FamilyCharacterLabel (H + 1)),
                      (∀ p ∈ S, p.2.IsPrimitive) →
                        (∀ p ∈ S, p.2 ≠ 1) →
                        (∀ p ∈ S, p.1.val + 1 ≠ 4) →
                        (∀ p ∈ S,
                          p.1.val + 1 ∉
                            exceptionalExceptFour (H + 1) (1 - c / Real.log ((H + 1 : ℕ) : ℝ))) →
                        (∑ p ∈ S,
                            ‖Arithmetic.characterLogWeightedSum x p.2 -
                                Arithmetic.characterLogWeightedSum (x / 2) p.2‖) ≤
                          B * x * Real.exp (-(c / Real.log ((H + 1 : ℕ) : ℝ)) * Real.log x / 2) +
                            ∑ p ∈ S,
                              DirichletL.primitiveHalfScaleRemainderBudget (p.1.val + 1) x σ H C K
                                T := by
  obtain ⟨hA, hB, hC, hK, hT, hbound⟩ := primitiveHalfScale_explicit
  exact ⟨_, _, hA, hB, hC, hK, hT, hbound⟩

/-- There are fixed positive constants bounding the aggregate half-scale
arithmetic norm of any finite primitive nonprincipal family outside the reduced
exceptional conductors, with conductor four excluded. Split at height `H+1`,
apply the proved regularized near-one family estimate, and sum the individual
explicit remainders. The leading exponential error has no character-count factor.
All density, counting, truncation, and remainder estimates are unconditional;
only the displayed scale and exception-avoidance conditions remain. -/
theorem primitiveHalfScaleOff :
    ∃ A B C K T : ℝ,
      0 < A ∧
        0 < B ∧
        0 < C ∧
        0 < K ∧
        0 < T ∧
        ∀ (c : ℝ),
          0 < c →
            ∀ (H : ℕ),
              2 ≤ H →
                ∀ (x σ : ℝ),
                  4 ≤ x →
                    (1 / 2 : ℝ) ≤ σ →
                    σ ≤ 1 →
                    A * (1 - σ) ≤ 1 / 2 →
                    2 * A * Real.log ((H + 1 + 1 : ℕ) : ℝ) ≤ Real.log x →
                    ∀ S : Finset (FamilyCharacterLabel (H + 1)),
                      (∀ p ∈ S, p.2.IsPrimitive) →
                        (∀ p ∈ S, p.2 ≠ 1) →
                        (∀ p ∈ S, p.1.val + 1 ≠ 4) →
                        (∀ p ∈ S,
                          p.1.val + 1 ∉
                            exceptionalExceptFour (H + 1) (1 - c / Real.log ((H + 1 : ℕ) : ℝ))) →
                        (∑ p ∈ S,
                            ‖Arithmetic.characterLogWeightedSum x p.2 -
                                Arithmetic.characterLogWeightedSum (x / 2) p.2‖) ≤
                          B * x * Real.exp (-(c / Real.log ((H + 1 : ℕ) : ℝ)) * Real.log x / 2) +
                            ∑ p ∈ S,
                              DirichletL.primitiveHalfScaleRemainderBudget (p.1.val + 1) x σ H C K
                                T := by
  obtain ⟨A, B, hA, hB, hC, hK, hT, hbound⟩ := primitiveHalfScaleOff_at
  exact ⟨A, B, _, _, _, hA, hB, hC, hK, hT, hbound⟩

end PseudoPrime.AnalyticNumberTheory.LogFreeDensity
