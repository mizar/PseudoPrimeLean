/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.ConductorFourExplicit
public import PseudoPrime.AnalyticNumberTheory.AGP.UnconditionalNarrowThetaSupply
public import PseudoPrime.AnalyticNumberTheory.AGP.PrimorialProgressionCountData

/-! # Narrow-modulus theta supply with an explicit conductor-four input -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- A conductor-four budget at the specified start supplies narrow progressions
with the family density cap on the exceptional moduli. -/
theorem narrowTheta_of_four_budget {Y : ℝ}
    (hfour : DirichletLFunction.InducedConductorFourBudget (Real.log (5 / 4) / 512 / 3) Y) :
    let A := DirichletLFunction.LogFreeDensity.familyDensityExponent
    let B := DirichletLFunction.LogFreeDensity.halfScaleLeadingCoeff
    let C := DirichletLFunction.halfRemainderCoeff
    let K := DirichletLFunction.localMultiplicityCoeff
    let C₀ := DirichletLFunction.LogFreeDensity.familyDensityCoeff
    let ε := Real.log (5 / 4) / 512
    let b := DirichletLFunction.LogFreeDensity.halfScaleExponent A B ε
    let σ := DirichletLFunction.LogFreeDensity.halfScaleStrip A
    let R := DirichletLFunction.remainderAbsorptionThreshold ((1 - σ) / 2) C K K (ε / 3)
    let R₀ := max R (max 4 Y)
    2 ≤ 8 * b ∧
      NarrowThetaSupply (8 * b) ⌈C₀ * Real.exp A⌉₊ (narrowThetaStart b R₀ ((2 : ℝ) ^ 64)) := by
  let ε := Real.log (5 / 4) / 512
  have hε : 0 < ε := div_pos (Real.log_pos (by norm_num only)) (by norm_num only)
  obtain ⟨hb, hhalf⟩ := uniformHalf_of_four_budget hε hfour
  have hR₀ :
    (4 : ℝ) ≤
      max
        (DirichletLFunction.remainderAbsorptionThreshold
          ((1 -
              DirichletLFunction.LogFreeDensity.halfScaleStrip
                DirichletLFunction.LogFreeDensity.familyDensityExponent) /
            2)
          DirichletLFunction.halfRemainderCoeff DirichletLFunction.localMultiplicityCoeff
          DirichletLFunction.localMultiplicityCoeff (ε / 3))
        (max 4 Y) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have htheta := polynomialTheta_of_uniformHalf hb hR₀ hhalf
  have hJ := (by decide : 2 ≤ 8 * 1).trans (Nat.mul_le_mul_left 8 hb)
  refine ⟨hJ, narrowTheta_of_polynomial hb (by norm_num only) htheta ?_⟩
  intro R hR₂ hlog
  have hc :=
    DirichletLFunction.LogFreeDensity.exceptionalCap_at 1 (by norm_num only) R hR₂
      (by simpa only [mul_one] using hlog)
  exact
    ⟨Finset.card_erase_le.trans (by simpa only [mul_one] using hc), fun _ he ↦
      DirichletLFunction.LogFreeDensity.exceptFour_not_dvd he⟩

/-- The unconditional conductor-four cutoff gives narrow theta supply with
the same exponent, exceptional count and scalar absorption as the polynomial
progression estimate. The starting scale is expressed by the explicit constants. -/
theorem narrowTheta_at_four_cutoff :
    let A := DirichletLFunction.LogFreeDensity.familyDensityExponent
    let B := DirichletLFunction.LogFreeDensity.halfScaleLeadingCoeff
    let C := DirichletLFunction.halfRemainderCoeff
    let K := DirichletLFunction.localMultiplicityCoeff
    let C₀ := DirichletLFunction.LogFreeDensity.familyDensityCoeff
    let ε := Real.log (5 / 4) / 512
    let b := DirichletLFunction.LogFreeDensity.halfScaleExponent A B ε
    let σ := DirichletLFunction.LogFreeDensity.halfScaleStrip A
    let R := DirichletLFunction.remainderAbsorptionThreshold ((1 - σ) / 2) C K K (ε / 3)
    let R₀ := max R (max 4 (conductorFourCutoff (ε / 3)))
    2 ≤ 8 * b ∧
      NarrowThetaSupply (8 * b) ⌈C₀ * Real.exp A⌉₊ (narrowThetaStart b R₀ ((2 : ℝ) ^ 64)) := by
  exact
    narrowTheta_of_four_budget
      (conductor_four_budget_at_cutoff
        (div_pos (div_pos (Real.log_pos (by norm_num only)) (by norm_num only)) (by norm_num only)))

/-- The explicit conductor-four start at reciprocal budget 1/7680 supplies the
narrow progression estimate with the standard exceptional count. -/
theorem narrowTheta_at_integer_height :
    let m : ℕ := 7680
    let H := (17252352 * m) ^ 2
    let g := 1 / (8 * conductorFourPoleScale ((H + 1 : ℕ) : ℝ))
    let M := DirichletLFunction.conductor4_mass_bound g
    let Y :=
      max 4
        (DirichletLFunction.fixedHalfErrorCutoff (1 / (3 * (m : ℝ))) g M (2 * Real.log 2 * M)
          DirichletLFunction.halfRemainderCoeff)
    let A := DirichletLFunction.LogFreeDensity.familyDensityExponent
    let B := DirichletLFunction.LogFreeDensity.halfScaleLeadingCoeff
    let C := DirichletLFunction.halfRemainderCoeff
    let K := DirichletLFunction.localMultiplicityCoeff
    let C₀ := DirichletLFunction.LogFreeDensity.familyDensityCoeff
    let ε := Real.log (5 / 4) / 512
    let b := DirichletLFunction.LogFreeDensity.halfScaleExponent A B ε
    let σ := DirichletLFunction.LogFreeDensity.halfScaleStrip A
    let R := DirichletLFunction.remainderAbsorptionThreshold ((1 - σ) / 2) C K K (ε / 3)
    let R₀ := max R (max 4 Y)
    2 ≤ 8 * b ∧
      NarrowThetaSupply (8 * b) ⌈C₀ * Real.exp A⌉₊ (narrowThetaStart b R₀ ((2 : ℝ) ^ 64)) := by
  intro m H g M Y
  apply narrowTheta_of_four_budget
  intro q _ S hne hc x hx
  have hb := conductor_four_budget_at_integer m (by decide) q S hne hc x hx
  have hl := Real.one_sub_inv_le_log_of_pos (by norm_num only : (0 : ℝ) < 5 / 4)
  have he : 1 / (m : ℝ) ≤ Real.log (5 / 4) / 512 / 3 := by
    norm_num only [m, Nat.cast_ofNat] at ⊢
    linarith only [hl]
  exact
    hb.trans
      (add_le_add_left
        (mul_le_mul_of_nonneg_right he
          ((by norm_num only : (0 : ℝ) ≤ 4).trans ((le_max_left _ _).trans hx)))
        _)

/-- The explicit unconditional narrow theta supply gives primorial progression
count data, including the starting scale and the exceptional-conductor count. -/
theorem countData_at_four_cutoff : AGPProgressionCountDataExists := by
  obtain ⟨hJ, hsupply⟩ := narrowTheta_at_four_cutoff
  exact countData_of_primorial_powTwo_theta _ _ _ ((by decide : 1 ≤ 2).trans hJ) hsupply

/-- The odd conductor-four psi bounds give narrow theta supply with the explicit
family density bound for the number of exceptional conductors. -/
theorem narrowTheta_of_four_psi_explicit {X A₄ : ℝ} (hX : 1 < X) (hA : 0 ≤ A₄)
    (hψ :
      ∀ y ≥ X, ∀ a : ℕ, a = 1 ∨ a = 3 → |psiInProgression y 4 a - y / 2| ≤ A₄ * y / Real.log y) :
    let A := DirichletLFunction.LogFreeDensity.familyDensityExponent
    let B := DirichletLFunction.LogFreeDensity.halfScaleLeadingCoeff
      let C := DirichletLFunction.halfRemainderCoeff
      let K := DirichletLFunction.localMultiplicityCoeff
      let T := DirichletLFunction.localMultiplicityCoeff
      0 < A ∧
      0 < B ∧
        0 < C ∧
          0 < K ∧
            0 < T ∧
              let A₀ := DirichletLFunction.LogFreeDensity.familyDensityExponent
              let C₀ := DirichletLFunction.LogFreeDensity.familyDensityCoeff
              let ε := Real.log (5 / 4) / 512
              let b := DirichletLFunction.LogFreeDensity.halfScaleExponent A B ε
              let σ := DirichletLFunction.LogFreeDensity.halfScaleStrip A
              let R := DirichletLFunction.remainderAbsorptionThreshold ((1 - σ) / 2) C K T (ε / 3)
              let R₀ := max R (2 * max X (Real.exp (A₄ / ((ε / 3) / 3))))
              2 ≤ 8 * b ∧
                NarrowThetaSupply (8 * b) ⌈C₀ * Real.exp A₀⌉₊
                  (narrowThetaStart b R₀ ((2 : ℝ) ^ 64)) := by
  let ε := Real.log (5 / 4) / 512
  have hε : 0 < ε := div_pos (Real.log_pos (by norm_num only)) (by norm_num only)
  obtain ⟨hApos, hB, hC, hK, hT, hb, hhalf⟩ := uniformHalf_of_four_psi_explicit hX hA hε hψ
  let A := DirichletLFunction.LogFreeDensity.familyDensityExponent
  let C := DirichletLFunction.halfRemainderCoeff
  let K := DirichletLFunction.localMultiplicityCoeff
  let T := DirichletLFunction.localMultiplicityCoeff
  have hR :
    4 ≤
      DirichletLFunction.remainderAbsorptionThreshold
        ((1 - DirichletLFunction.LogFreeDensity.halfScaleStrip A) / 2) C K T (ε / 3) :=
    le_max_left _ _
  have htheta := polynomialTheta_of_uniformHalf hb (hR.trans (le_max_left _ _)) hhalf
  have hJ := (by decide : 2 ≤ 8 * 1).trans (Nat.mul_le_mul_left 8 hb)
  refine ⟨hApos, hB, hC, hK, hT, hJ, narrowTheta_of_polynomial hb (by norm_num only) htheta ?_⟩
  intro R hR₂ hlog
  have hc :=
    DirichletLFunction.LogFreeDensity.exceptionalCap_at 1 (by norm_num only) R hR₂
      (by simpa only [mul_one] using hlog)
  exact
    ⟨Finset.card_erase_le.trans (by simpa only [mul_one] using hc), fun _ he ↦
      DirichletLFunction.LogFreeDensity.exceptFour_not_dvd he⟩

/-- The two odd progression estimates modulo four give the narrow theta input
at a scale expressed in terms of the half-scale and exceptional-count constants.
The scalar theta and principal-character errors use fixed numerical thresholds,
and the height is rounded before applying the polynomial theta estimate. -/
theorem narrowTheta_of_four_psi {X A₄ : ℝ} (hX : 1 < X) (hA : 0 ≤ A₄)
    (hψ :
      ∀ y ≥ X, ∀ a : ℕ, a = 1 ∨ a = 3 → |psiInProgression y 4 a - y / 2| ≤ A₄ * y / Real.log y) :
    ∃ A B C K T A₀ C₀ : ℝ,
      0 < A ∧
        0 < B ∧
          0 < C ∧
            0 < K ∧
              0 < T ∧
                0 < A₀ ∧
                  0 < C₀ ∧
                    let ε := Real.log (5 / 4) / 512
                    let b := DirichletLFunction.LogFreeDensity.halfScaleExponent A B ε
                    let σ := DirichletLFunction.LogFreeDensity.halfScaleStrip A
                    let R :=
                      DirichletLFunction.remainderAbsorptionThreshold ((1 - σ) / 2) C K T (ε / 3)
                    let R₀ := max R (2 * max X (Real.exp (A₄ / ((ε / 3) / 3))))
                    2 ≤ 8 * b ∧
                      NarrowThetaSupply (8 * b) ⌈C₀ * Real.exp A₀⌉₊
                        (narrowThetaStart b R₀ ((2 : ℝ) ^ 64)) := by
  obtain ⟨hA', hB, hC, hK, hT, hsupply⟩ := narrowTheta_of_four_psi_explicit hX hA hψ
  have hA₀ := DirichletLFunction.LogFreeDensity.familyDensity_at.1
  have hC₀ := DirichletLFunction.LogFreeDensity.familyDensity_at.2.1
  exact ⟨_, _, _, _, _, _, _, hA', hB, hC, hK, hT, hA₀, hC₀, hsupply⟩

end PseudoPrime.AnalyticNumberTheory.AGP
