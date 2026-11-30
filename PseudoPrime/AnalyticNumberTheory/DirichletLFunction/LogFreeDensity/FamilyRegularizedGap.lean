/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.UnconditionalLogRightPowerWeights
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.FamilyCharacterWeightedGap

/-! # Regularized near-one zero norm sums outside exceptional conductors -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

namespace LogFreeDensity

open Classical in
/-- For the coefficient `2.31` level range, the upper-strip regularized
explicit-formula sum is eventually at most `ε * y`. Apply the inverse-norm
density estimate at tolerance `ε/24`, using the pointwise kernel bound. -/
theorem eventually_upper_regularized_zeros_231 {k ε κ C : ℝ} (hε : 0 < ε) (hκ : 0 < κ)
    (hC : 0 ≤ C) :
    ∃ b : ℝ,
      0 < b ∧
        ∃ H : ℕ,
          0 < H ∧
            ∀ᶠ R : ℕ in Filter.atTop,
              let σR := 1 - b / Real.log R
              ∀ (T : ℕ),
                2 ≤ T →
                  (T : ℝ) ≤ (R : ℝ) ^ k →
                    ∀ (y : ℝ),
                      2 ≤ y →
                        Real.log R ≤ κ * Real.log y →
                          ∀ (n : ℕ) [NeZero n] (hn : n ≤ R),
                            (n : ℝ) ≤ y ^ (83 / 200 : ℝ) →
                              (∀ e ∈ exceptionalConductorsAtHeight R H σR, ¬e ∣ n) →
                                let S :=
                                  (occurrenceLedger R (73 / 125) T).filter (fun o ↦ o.1.val + 1 ∣ n)
                                (∀ σ : ℝ,
                                    73 / 125 ≤ σ →
                                      σ ≤ 1 →
                                      ∀ j : ℕ,
                                        (((S.filter (fun o ↦ σ ≤ (occurrenceValue o).re)).filter
                                                (fun o ↦
                                                  |(occurrenceValue o).im| ≤
                                                    (2 ^ (j + 1) : ℕ))).card :
                                            ℝ) ≤
                                          C * Real.exp ((2401 / 1000) * Real.log n * (1 - σ)) *
                                            ((2 ^ (j + 1) : ℕ) : ℝ) ^
                                              ((2401 / 1000 : ℝ) * (1 - σ))) →
                                  ∀ (P : Finset (DirichletCharacter ℂ n)),
                                    (∀ χ ∈ P, χ ≠ 1) →
                                      (∑ χ ∈ P,
                                          let p := Arithmetic.boundedPrimitiveCharacterLabel hn χ
                                          if hne : p.2 ≠ 1 then
                                            ∑
                                              ρ ∈
                                                completedZerosInRectangle p.2 hne
                                                  (((73 / 125 : ℝ) : ℂ) - (T : ℝ) * Complex.I)
                                                  ((1 : ℂ) + (T : ℝ) * Complex.I),
                                              ‖regularizedLogHalfZeroTerm p.2 y ρ‖
                                          else 0) ≤
                                        ε * y := by
  have he : 0 < ε / 24 := div_pos hε (by norm_num only)
  obtain ⟨b, hb, H, hH, hu⟩ := eventually_upper_character_zeros_231 (k := k) he hκ hC
  refine ⟨b, hb, H, hH, ?_⟩
  filter_upwards [hu] with R hu
  dsimp only
  intro T hT hTk y hy hscale n _ hn hmod hav hcount P hP
  have hw :=
    hu T hT hTk y ((by norm_num only : (1 : ℝ) < 2).trans_le hy) hscale n hn hmod hav hcount P hP
  have hc : (24 : ℝ) * (ε / 24 * y) = ε * y := by ring
  refine
    le_trans ?_ ((mul_le_mul_of_nonneg_left hw (by norm_num only : (0 : ℝ) ≤ 24)) |>.trans_eq hc)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro χ hχ
  obtain ⟨_, _, hne⟩ := Arithmetic.boundedPrimitiveCharacterLabel_properties hn χ (hP χ hχ)
  simp only [dite_eq_left hne, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ρ hρ
  have hre := rectangleZero_halfStrip_re_bounds hne (by norm_num only : (73 / 125 : ℝ) ≤ 1) T hρ
  exact regularizedHalfTerm_inv_norm_le hne hy (level_strip_split_231.1.trans hre.1) hre.2

/-- Leading coefficient for the regularized half-scale zero sum. Multiply the
density coefficient by the inverse-height, exponential-tail and regularization factors. -/
noncomputable def halfScaleLeadingCoeff : ℝ :=
  (8 + 4 * Real.log 2) * (16 * familyDensityCoeff * Analysis.exponentialHalfTailConstant)

open Classical in
/-- Positive absolute constants bound the total regularized near-one zero norm
sum of any finite character family avoiding the reduced exceptional conductors
and conductor four. The scale and real-part conditions remain explicit. Absorb
the genus correction into the power weight and apply the proved multiplicity-
preserving family density estimate. The total leading error acquires no extra
factor from the number of characters, and neither RH nor an unproved density
input is assumed. This is the near-one contribution to the half-scale family budget. -/
theorem family_regularOff_at :
    let A := familyDensityExponent
    let C := halfScaleLeadingCoeff
    0 < A ∧
      0 < C ∧
      ∀ (c : ℝ),
        0 < c →
          ∀ (R : ℕ),
            2 ≤ R →
              ∀ (x σ₀ : ℝ),
                2 ≤ x →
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
                                ‖regularizedLogHalfZeroTerm p.2 x ρ‖
                            else 0
                          else 0) ≤
                        C * x * Real.exp (-(c / Real.log R) * Real.log x / 2) := by
  let A := familyDensityExponent
  let C := 16 * familyDensityCoeff * Analysis.exponentialHalfTailConstant
  obtain ⟨hA, hC, hbound⟩ := family_weightedOff_at
  let K : ℝ := 8 + 4 * Real.log 2
  have hK : 0 < K := by
    dsimp only [K]
    linarith only [Real.log_nonneg (by norm_num only : (1 : ℝ) ≤ 2)]
  refine ⟨hA, mul_pos hK hC, ?_⟩
  intro c hc R hR x σ₀ hx hσlo hσhi hδ hscale S hfour havoid
  have hb := hbound c hc R hR x σ₀ (by linarith only [hx]) hσlo hσhi hδ hscale S hfour havoid
  have hm := mul_le_mul_of_nonneg_left hb hK.le
  have hn :
    (∑ p ∈ S,
        if hne : p.2 ≠ 1 then
          if _hp : p.2.IsPrimitive then
            ∑
              ρ ∈
                completedZerosInRectangle p.2 hne ((σ₀ : ℂ) - (R : ℝ) * Complex.I)
                  ((1 : ℂ) + (R : ℝ) * Complex.I),
              ‖regularizedLogHalfZeroTerm p.2 x ρ‖
          else 0
        else 0) ≤
      K *
        ∑ p ∈ S,
          if hne : p.2 ≠ 1 then
            if _hp : p.2.IsPrimitive then
              ∑
                ρ ∈
                  completedZerosInRectangle p.2 hne ((σ₀ : ℂ) - (R : ℝ) * Complex.I)
                    ((1 : ℂ) + (R : ℝ) * Complex.I),
                (MeromorphicOn.divisor p.2.completedLFunction Set.univ ρ : ℝ) *
                  (x ^ ρ.re / (1 + ρ.im ^ 2))
            else 0
          else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    by_cases hne : p.2 ≠ 1
    · rw [dite_eq_left hne, dite_eq_left hne]
      by_cases hp : p.2.IsPrimitive
      · rw [dite_eq_left hp, dite_eq_left hp]
        exact regularizedHalfTerm_rectangle_bound hne hx hσlo hσhi R
      · rw [dite_eq_right hp, dite_eq_right hp, mul_zero]
    · rw [dite_eq_right hne, dite_eq_right hne, mul_zero]
  calc
    _ ≤ K * (C * x * Real.exp (-(c / Real.log R) * Real.log x / 2)) := hn.trans hm
    _ = _ := by
      change _ = K * C * x * Real.exp (-(c / Real.log R) * Real.log x / 2)
      ring

/-- Positive absolute constants bound the total regularized near-one zero norm
sum of any finite character family avoiding the reduced exceptional conductors
and conductor four. The scale and real-part conditions remain explicit. Absorb
the genus correction into the power weight and apply the proved multiplicity-
preserving family density estimate. The total leading error acquires no extra
factor from the number of characters, and neither RH nor an unproved density
input is assumed. This is the near-one contribution to the half-scale family budget. -/
theorem family_regularOff_le :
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
                      2 ≤ x →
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
                                      ‖regularizedLogHalfZeroTerm p.2 x ρ‖
                                  else 0
                                else 0) ≤
                              C * x * Real.exp (-(c / Real.log R) * Real.log x / 2)) := by
  obtain ⟨hA, hC, hbound⟩ := family_regularOff_at
  exact ⟨_, _, hA, hC, hbound⟩

end LogFreeDensity

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
