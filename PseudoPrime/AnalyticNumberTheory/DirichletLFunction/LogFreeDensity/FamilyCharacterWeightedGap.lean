/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.FamilyWeightedReindex

/-! # Gap-weighted actual zero sums for finite character families -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

namespace LogFreeDensity

open Classical in
/-- Positive absolute constants bound the actual divisor-weighted near-one zero
sum of any finite character family outside the reduced exceptional conductors,
with conductor four excluded. The real-part and scale conditions are explicit.
Select the family packet in the occurrence ledger and apply the proved gap-weighted
density estimate, then reindex exactly by character labels. No extra character-count
factor, unproved density input, or RH assumption is introduced. -/
theorem family_weightedOff_at :
    let A := familyDensityExponent
    let C := 16 * familyDensityCoeff * Analysis.exponentialHalfTailConstant
    0 < A ∧
      0 < C ∧
      ∀ (c : ℝ),
        0 < c →
          ∀ (R : ℕ),
            2 ≤ R →
              ∀ (x σ₀ : ℝ),
                1 < x →
                  (1 / 2 : ℝ) ≤ σ₀ →
                  σ₀ ≤ 1 →
                  A * (1 - σ₀) ≤ 1 / 2 →
                  2 * A * Real.log ((R + 1 : ℕ) : ℝ) ≤ Real.log x →
                  ∀ S : Finset (FamilyCharacterLabel R),
                    (∀ p ∈ S, p.1.val + 1 ≠ 4) →
                      (∀ p ∈ S, p.1.val + 1 ∉ exceptionalExceptFour R (1 - c / Real.log R)) →
                      (∑ p ∈ S,
                          if hne : p.2 ≠ 1 then
                            if _hp : p.2.IsPrimitive then
                              ∑
                                ρ ∈
                                  completedZerosInRectangle p.2 hne ((σ₀ : ℂ) - (R : ℝ) * Complex.I)
                                    ((1 : ℂ) + (R : ℝ) * Complex.I),
                                (MeromorphicOn.divisor p.2.completedLFunction Set.univ ρ : ℝ) *
                                  (x ^ ρ.re / (1 + ρ.im ^ 2))
                            else 0
                          else 0) ≤
                        C * x * Real.exp (-(c / Real.log R) * Real.log x / 2) := by
  let A := familyDensityExponent
  let C := 16 * familyDensityCoeff * Analysis.exponentialHalfTailConstant
  obtain ⟨hA, hC, hbound⟩ := family_inverseOff_at
  refine ⟨hA, hC, ?_⟩
  intro c hc R hR x σ₀ hx hσlo hσhi hδ hscale S hfour havoid
  let T := (occurrenceLedger R σ₀ R).filter (fun o ↦ occurrenceLabel o ∈ S)
  have hT : T ⊆ occurrenceLedger R (1 / 2) R := fun o ho ↦
    ledger_antitone_re hσlo hσhi (Finset.mem_filter.mp ho).1
  have hb :=
    hbound c hc R hR x σ₀ hx hσlo hσhi hδ hscale T hT
      (fun o ho ↦ (occurrence_re_bounds hσhi (Finset.mem_filter.mp ho).1).1)
      (fun o ho ↦ hfour (occurrenceLabel o) (Finset.mem_filter.mp ho).2)
      (fun o ho ↦ havoid (occurrenceLabel o) (Finset.mem_filter.mp ho).2)
  dsimp only [T] at hb
  rw [occurrence_labels_sum R R σ₀ S (fun ρ : ℂ ↦ x ^ ρ.re / (1 + ρ.im ^ 2))] at hb
  exact hb

/-- Positive absolute constants bound the actual divisor-weighted near-one zero
sum of any finite character family outside the reduced exceptional conductors,
with conductor four excluded. The real-part and scale conditions are explicit.
Select the family packet in the occurrence ledger and apply the proved gap-weighted
density estimate, then reindex exactly by character labels. No extra character-count
factor, unproved density input, or RH assumption is introduced. -/
theorem family_weightedOff :
    (by
      classical
        exact
        ∃ A C : ℝ,
          0 < A ∧
            0 < C ∧
            ∀ (c : ℝ),
              0 < c →
                ∀ (R : ℕ),
                  2 ≤ R →
                    ∀ (x σ₀ : ℝ),
                      1 < x →
                        (1 / 2 : ℝ) ≤ σ₀ →
                        σ₀ ≤ 1 →
                        A * (1 - σ₀) ≤ 1 / 2 →
                        2 * A * Real.log ((R + 1 : ℕ) : ℝ) ≤ Real.log x →
                        ∀ S : Finset (FamilyCharacterLabel R),
                          (∀ p ∈ S, p.1.val + 1 ≠ 4) →
                            (∀ p ∈ S, p.1.val + 1 ∉ exceptionalExceptFour R (1 - c / Real.log R)) →
                            (∑ p ∈ S,
                                if hne : p.2 ≠ 1 then
                                  if _hp : p.2.IsPrimitive then
                                    ∑
                                      ρ ∈
                                        completedZerosInRectangle p.2 hne
                                          ((σ₀ : ℂ) - (R : ℝ) * Complex.I)
                                          ((1 : ℂ) + (R : ℝ) * Complex.I),
                                      (MeromorphicOn.divisor p.2.completedLFunction Set.univ ρ :
                                          ℝ) *
                                        (x ^ ρ.re / (1 + ρ.im ^ 2))
                                  else 0
                                else 0) ≤
                              C * x * Real.exp (-(c / Real.log R) * Real.log x / 2)) := by
  obtain ⟨hA, hC, hbound⟩ := family_weightedOff_at
  exact ⟨_, _, hA, hC, hbound⟩

end LogFreeDensity

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
