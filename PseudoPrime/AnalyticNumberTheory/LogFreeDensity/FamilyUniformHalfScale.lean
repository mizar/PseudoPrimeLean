/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletL.HalfScaleBudgetScaleSelection
public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.FamilyScalarHalfScaleBudget

/-! # Uniform nonprincipal half-scale bounds away from exceptional conductors -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.LogFreeDensity

open Classical in
/-- At heights beyond `R₀` and times beyond the height to the power `b`,
the aggregate nonprincipal half-scale error is bounded by `ε * x` on the
admissible levels. -/
abbrev UniformHalfScaleBudget (ε : ℝ) (b : ℕ) (R₀ : ℝ) : Prop :=
  ∀ H : ℕ,
    3 ≤ H →
      R₀ ≤ ((H + 1 : ℕ) : ℝ) →
      ∀ q : ℕ,
        ∀ [NeZero q],
          q ≤ H + 1 →
            (q : ℝ) ≤ Real.sqrt ((H + 1 : ℕ) : ℝ) →
            ∀ S : Finset (DirichletCharacter ℂ q),
              (∀ χ ∈ S, χ ≠ 1) →
                (∀ e ∈ exceptionalExceptFour (H + 1) (1 - 1 / Real.log ((H + 1 : ℕ) : ℝ)), ¬e ∣ q) →
                ∀ x : ℝ,
                  ((H + 1 : ℕ) : ℝ) ^ b ≤ x →
                    (∑ χ ∈ S,
                        ‖Arithmetic.characterLogWeightedSum x χ -
                            Arithmetic.characterLogWeightedSum (x / 2) χ‖) ≤
                      ε * x

/-- The strip for the uniform budget takes a quarter-width or the smaller
density-controlled width. -/
noncomputable def halfScaleStrip (A : ℝ) : ℝ :=
  1 - min (1 / 4) (1 / (4 * A))

/-- The exponent meets the power balance, density scale, and leading
exponential error bounds. The natural ceiling retains all three inequalities. -/
noncomputable def halfScaleExponent (A B ε : ℝ) : ℕ :=
  ⌈max (max 1 (2 / ((1 - halfScaleStrip A) / 2))) (max (4 * A) (2 * Real.log (B / (ε / 3))))⌉₊

open Classical in
/-- Absorb the scalar budget using the displayed polynomial exponent and the
maximum of the explicit remainder and input thresholds. -/
theorem uniformHalf_explicit_of_scalar {A B C K T ε X : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hT : 0 ≤ T) (hε : 0 < ε) (hbound : ScalarHalfScaleBudget A B C K T (ε / 3) X) :
    1 ≤ halfScaleExponent A B ε ∧
      UniformHalfScaleBudget ε (halfScaleExponent A B ε)
        (max (DirichletL.remainderAbsorptionThreshold ((1 - halfScaleStrip A) / 2) C K T (ε / 3))
          X) := by
  let η := min (1 / 4 : ℝ) (1 / (4 * A))
  let σ := 1 - η
  have hη : 0 < η :=
    lt_min (by norm_num only) (one_div_pos.mpr (by nlinarith only [hA] : 0 < 4 * A))
  have hηquarter : η ≤ 1 / 4 := min_le_left _ _
  have hηA : η ≤ 1 / (4 * A) := min_le_right _ _
  have hσlo : (1 / 2 : ℝ) ≤ σ := by
    dsimp only [σ]; linarith only [hηquarter]
  have hσhi : σ < 1 := by
    dsimp only [σ]; linarith only [hη]
  have hstrip : A * (1 - σ) ≤ 1 / 2 := by
    have hh := (le_div_iff₀ (by nlinarith only [hA] : 0 < 4 * A)).mp hηA
    dsimp only [σ]
    nlinarith only [hh]
  have hεthird : 0 < ε / 3 := div_pos hε (by norm_num only)
  let δ := (1 - σ) / 2
  have hδ : 0 < δ := by
    dsimp only [δ]; linarith only [hσhi]
  let R₁ := DirichletL.remainderAbsorptionThreshold δ C K T (ε / 3)
  have hR₁ : 4 ≤ R₁ := le_max_left _ _
  let b := halfScaleExponent A B ε
  have hb := Nat.le_ceil (max (max 1 (2 / δ)) (max (4 * A) (2 * Real.log (B / (ε / 3)))))
  have hb₁ : (1 : ℝ) ≤ b := ((le_max_left 1 (2 / δ)).trans (le_max_left _ _)).trans hb
  have hbpos : 1 ≤ b := by exact_mod_cast hb₁
  have hbδ : 2 ≤ (b : ℝ) * δ :=
    (div_le_iff₀ hδ).mp (((le_max_right 1 (2 / δ)).trans (le_max_left _ _)).trans hb)
  have hbA : 4 * A ≤ (b : ℝ) := ((le_max_left (4 * A) _).trans (le_max_right _ _)).trans hb
  have hexp : B * Real.exp (-(b : ℝ) / 2) ≤ ε / 3 :=
    DirichletL.small_exp_at hB hεthird
      (((le_max_right (4 * A) _).trans (le_max_right _ _)).trans hb)
  refine ⟨hbpos, ?_⟩
  intro H hH hR q inst hq hsqrt S hne havoid x hx
  have hR₁H : R₁ ≤ ((H + 1 : ℕ) : ℝ) := (le_max_left R₁ X).trans hR
  have hXH : X ≤ ((H + 1 : ℕ) : ℝ) := (le_max_right R₁ X).trans hR
  have hRtwo : (2 : ℝ) ≤ ((H + 1 : ℕ) : ℝ) := by linarith only [hR₁.trans hR₁H]
  have hRx : ((H + 1 : ℕ) : ℝ) ≤ x := by
    have hp :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hRtwo] : (1 : ℝ) ≤ ((H + 1 : ℕ) : ℝ))
        (by exact_mod_cast hbpos : (1 : ℝ) ≤ (b : ℝ))
    rw [Real.rpow_one, Real.rpow_natCast] at hp
    exact hp.trans hx
  have hlogs := DirichletL.polynomial_scale_log_bounds hRtwo hA.le hbA hx
  have hscale : 2 * A * Real.log ((H + 1 + 1 : ℕ) : ℝ) ≤ Real.log x := by
    simpa only [Nat.cast_add, Nat.cast_one] using hlogs.1
  have hmain :=
    hbound 1 (by norm_num only) H ((by norm_num only : 2 ≤ (3 : ℕ)).trans hH) x σ (hXH.trans hRx)
      hσlo hσhi.le hstrip hscale q hq S hne havoid
  have hrem :=
    DirichletL.remainder_absorption_polynomial hσlo hσhi hC hK hT hεthird hbpos hbδ H hH hR₁H q
      (NeZero.pos q) hq hsqrt x hx
  have hxp : 0 ≤ x := (by linarith only [hRtwo] : (0 : ℝ) ≤ ((H + 1 : ℕ) : ℝ)).trans hRx
  have hleading := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlogs.2) (mul_nonneg hB.le hxp)
  have he := mul_le_mul_of_nonneg_right hexp hxp
  nlinarith only [hmain, hrem, hleading, he]

open Classical in
/-- Absorb the scalar half-scale budget into a linear error at a polynomial
time scale. Keep the input threshold separate from the remainder threshold. -/
theorem uniformHalf_of_scalar {A B C K T ε X : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hT : 0 ≤ T) (hε : 0 < ε) (hbound : ScalarHalfScaleBudget A B C K T (ε / 3) X) :
    ∃ b : ℕ, 1 ≤ b ∧ ∃ R₁ : ℝ, 4 ≤ R₁ ∧ UniformHalfScaleBudget ε b (max R₁ X) := by
  have h := uniformHalf_explicit_of_scalar hA hB hC hK hT hε hbound
  exact
    ⟨halfScaleExponent A B ε, h.1,
      DirichletL.remainderAbsorptionThreshold ((1 - halfScaleStrip A) / 2) C K T (ε / 3),
      le_max_left _ _, h.2⟩

open Classical in
/-- Every positive tolerance admits a polynomial exponent and height threshold chosen
before the level, finite nonprincipal character family, and time. For levels at most the
square root of the height parameter and avoiding the exceptional conductor divisors,
the actual sum of half-scale errors is at most the tolerance times time. The proof fixes
a strip below one, absorbs all explicit remainders, and chooses one exponent for both
the density scale and leading exponential error. Conductor four is included. -/
theorem exists_uniformHalf :
    ∀ ε : ℝ, 0 < ε → ∃ b : ℕ, 1 ≤ b ∧ ∃ R₀ : ℝ, 4 ≤ R₀ ∧ UniformHalfScaleBudget ε b R₀ := by
  intro ε hε
  obtain ⟨A, B, C, K, T, hA, hB, hC, hK, hT, hbudget⟩ := exists_halfScalar
  obtain ⟨X, _, hbound⟩ := hbudget (ε / 3) (div_pos hε (by norm_num only))
  obtain ⟨b, hb, R₁, hR₁, h⟩ := uniformHalf_of_scalar hA hB hC.le hK.le hT.le hε hbound
  exact ⟨b, hb, max R₁ X, hR₁.trans (le_max_left _ _), h⟩

end PseudoPrime.AnalyticNumberTheory.LogFreeDensity
