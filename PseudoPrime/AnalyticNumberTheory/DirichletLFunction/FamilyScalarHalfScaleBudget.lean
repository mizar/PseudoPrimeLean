/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.HalfScaleBudgetMonotonicity
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.FamilyFullHalfScaleBudget
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.CharacterFamilyCardinality

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.HalfScaleBudgetPowerBounds

import PseudoPrime.Analysis.LogarithmicPowerAbsorption

/-! # Scalar modulus majorants for the full half-scale family budget -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

open Classical in
/-- For a finite character family at bounded nonzero level and scale at least two,
nonnegative budget constants bound the primitive remainder sum by the level times
one remainder at that level. Each primitive conductor is smaller, and the image
has cardinality at most the original level. This removes dependent labels from
the remainder that must be absorbed uniformly. -/
theorem primitiveRemainders_level_bound {q Q H : ℕ} [NeZero q] (hq : q ≤ Q)
    (S : Finset (DirichletCharacter ℂ q)) {x σ C K T : ℝ} (hx : 2 ≤ x) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hT : 0 ≤ T) :
    (∑ p ∈ S.image (Arithmetic.boundedPrimitiveCharacterLabel hq),
        primitiveHalfScaleRemainderBudget (p.1.val + 1) x σ H C K T) ≤
      (q : ℝ) * primitiveHalfScaleRemainderBudget q x σ H C K T := by
  have hs :
    (∑ p ∈ S.image (Arithmetic.boundedPrimitiveCharacterLabel hq),
        primitiveHalfScaleRemainderBudget (p.1.val + 1) x σ H C K T) ≤
      ∑ _p ∈ S.image (Arithmetic.boundedPrimitiveCharacterLabel hq),
        primitiveHalfScaleRemainderBudget q x σ H C K T := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hp
    exact
      halfScaleRemainder_mono_modulus (Nat.succ_pos _)
        (Arithmetic.boundedPrimitiveCharacterLabel_level_le hq χ) hx hK hT
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  have hcard : (((S.image (Arithmetic.boundedPrimitiveCharacterLabel hq)).card : ℕ) : ℝ) ≤ q := by
    exact_mod_cast Finset.card_image_le.trans (Arithmetic.card_character_family_le_level S)
  exact
    hs.trans
      (mul_le_mul_of_nonneg_right hcard (halfScaleRemainder_nonneg (NeZero.pos q) hx hC hK hT))

/-- At any real scale and nonzero level, the explicit family level-change
correction is at most `q^2 log(x)^2`. Bound both the family size and the distinct
prime-factor count by the level. This coarse scalar estimate suffices for
polynomial-height scale selection. -/
theorem character_level_correction_le_square {q : ℕ} [NeZero q]
    (S : Finset (DirichletCharacter ℂ q)) (x : ℝ) :
    (S.card : ℝ) * ((q.primeFactors.card : ℝ) * (Real.log x) ^ 2) ≤
      (q : ℝ) ^ 2 * (Real.log x) ^ 2 := by
  have hs : (S.card : ℝ) ≤ q := by exact_mod_cast Arithmetic.card_character_family_le_level S
  have hω : (q.primeFactors.card : ℝ) ≤ q := by
    exact_mod_cast Arithmetic.card_primeFactors_le_level (NeZero.ne q)
  have hm := mul_le_mul hs hω (Nat.cast_nonneg q.primeFactors.card) (Nat.cast_nonneg q)
  have hmul := mul_le_mul_of_nonneg_right hm (sq_nonneg (Real.log x))
  nlinarith only [hmul]

namespace LogFreeDensity

open Classical in
/-- The scalar half-scale budget replaces the remainder sum and the level-change
correction by bounds depending on the ambient modulus. -/
abbrev ScalarHalfScaleBudget (A B C K T ε X : ℝ) : Prop :=
  ∀ (c : ℝ),
    0 < c →
      ∀ (H : ℕ),
        2 ≤ H →
          ∀ (x σ : ℝ),
            X ≤ x →
              (1 / 2 : ℝ) ≤ σ →
              σ ≤ 1 →
              A * (1 - σ) ≤ 1 / 2 →
              2 * A * Real.log ((H + 1 + 1 : ℕ) : ℝ) ≤ Real.log x →
              ∀ (q : ℕ) [NeZero q],
                q ≤ H + 1 →
                  ∀ S : Finset (DirichletCharacter ℂ q),
                    (∀ χ ∈ S, χ ≠ 1) →
                      (∀ e ∈ exceptionalExceptFour (H + 1) (1 - c / Real.log ((H + 1 : ℕ) : ℝ)),
                        ¬e ∣ q) →
                      (∑ χ ∈ S,
                          ‖Arithmetic.characterLogWeightedSum x χ -
                              Arithmetic.characterLogWeightedSum (x / 2) χ‖) ≤
                        B * x * Real.exp (-(c / Real.log ((H + 1 : ℕ) : ℝ)) * Real.log x / 2) +
                          ε * x +
                          (q : ℝ) * primitiveHalfScaleRemainderBudget q x σ H C K T +
                          (q : ℝ) ^ 2 * (Real.log x) ^ 2

/-- A full half-scale budget gives the scalar estimate at the same threshold.
Bound the primitive remainders and level-change term using the ambient modulus. -/
theorem scalarHalfScale_of_full {A B C K T ε X : ℝ} (hX : 4 ≤ X) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hT : 0 ≤ T) (hbound : FullHalfScaleBudget A B C K T ε X) :
    ScalarHalfScaleBudget A B C K T ε X := by
  intro c hc H hH x σ hx hσlo hσhi hδ hscale q inst hq S hne havoid
  have hb := hbound c hc H hH x σ hx hσlo hσhi hδ hscale q hq S hne havoid
  have hr :=
    primitiveRemainders_level_bound (H := H) (σ := σ) hq (S.filter (fun χ ↦ χ.conductor ≠ 4))
      (by linarith only [hX.trans hx] : 2 ≤ x) hC hK hT
  have he := character_level_correction_le_square S x
  exact hb.trans (add_le_add (add_le_add le_rfl hr) he)

/-- Fixed positive constants give a scalar half-scale bound for every finite
nonprincipal family avoiding exceptional conductor divisors, including conductor
four. Preserve the leading gap-controlled and arbitrary-precision errors, bound
the primitive remainder sum by one level majorant, and bound the level correction
quadratically. The remaining expression depends only on the level and the chosen
scale parameters, so its uniform absorption is a scalar analytic problem. -/
theorem exists_halfScalar :
    ∃ A B C K T : ℝ,
      0 < A ∧
        0 < B ∧
        0 < C ∧
        0 < K ∧ 0 < T ∧ ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, 4 ≤ X ∧ ScalarHalfScaleBudget A B C K T ε X := by
  obtain ⟨A, B, C, K, T, hA, hB, hC, hK, hT, hbudget⟩ := exists_halfFamily
  refine ⟨A, B, C, K, T, hA, hB, hC, hK, hT, ?_⟩
  intro ε hε
  obtain ⟨X, hX, hbound⟩ := hbudget ε hε
  exact ⟨X, hX, scalarHalfScale_of_full hX hC.le hK.le hT.le hbound⟩

open Classical in
/-- For a nonprincipal character family, sum the split explicit formula
through the injective primitive labels. The two finite zero sums and a
common per-character remainder bound control the original arithmetic norm. -/
theorem halfFamily_split_le {n R H : ℕ} [NeZero n] (hn : n ≤ R) {x σ : ℝ} (hx : 4 ≤ x)
    (hnx : (n : ℝ) ≤ x) (hσ₀ : 1 / 2 ≤ σ) (hσ₁ : σ ≤ 1) (hH : 2 ≤ H) (hcut : x ≤ ((H - 1 : ℕ) : ℝ))
    (hcut' : (H : ℝ) + 6 ≤ 2 * x) (P : Finset (DirichletCharacter ℂ n)) (hP : ∀ χ ∈ P, χ ≠ 1) :
    let T := H + 1
    let L := Arithmetic.boundedPrimitiveCharacterLabel hn
    let G := 12 + (genusMassShift + genusMassCenter) * (Real.log 4 + 1)
    let M := 3000 * localMultiplicityCoeff + 32 * (G + 1) + halfRemainderCoeff
    ∑ χ ∈ P,
        ‖Arithmetic.characterLogWeightedSum x χ - Arithmetic.characterLogWeightedSum (x / 2) χ‖ ≤
      (∑ χ ∈ P,
          if hne : (L χ).2 ≠ 1 then
            ∑
              ρ ∈
                completedZerosInRectangle (L χ).2 hne ((σ : ℂ) - (T : ℝ) * Complex.I)
                  ((1 : ℂ) + (T : ℝ) * Complex.I),
              ‖regularizedLogHalfZeroTerm (L χ).2 x ρ‖
          else 0) +
        24 *
          (∑ χ ∈ P.attach,
            middleStripZeroSum (L χ.val).2
              (Arithmetic.boundedPrimitiveCharacterLabel_properties hn χ.val
                  (hP χ.val χ.property)).2.2
              x σ T) +
        (n : ℝ) * (M * (Real.sqrt x * (1 + Real.log x) ^ 3)) +
        (n : ℝ) ^ 2 * (Real.log x) ^ 2 := by
  dsimp only
  let L := Arithmetic.boundedPrimitiveCharacterLabel hn
  let A (χ : DirichletCharacter ℂ n) :=
    ‖Arithmetic.characterLogWeightedSum x (L χ).2 -
        Arithmetic.characterLogWeightedSum (x / 2) (L χ).2‖
  let U (χ : DirichletCharacter ℂ n) :=
    if hne : (L χ).2 ≠ 1 then
      ∑
        ρ ∈
          completedZerosInRectangle (L χ).2 hne ((σ : ℂ) - ((H + 1 : ℕ) : ℝ) * Complex.I)
            ((1 : ℂ) + ((H + 1 : ℕ) : ℝ) * Complex.I),
        ‖regularizedLogHalfZeroTerm (L χ).2 x ρ‖
    else 0
  let G := 12 + (genusMassShift + genusMassCenter) * (Real.log 4 + 1)
  let M := 3000 * localMultiplicityCoeff + 32 * (G + 1) + halfRemainderCoeff
  let E := M * (Real.sqrt x * (1 + Real.log x) ^ 3)
  have hE : 0 ≤ E := by
    have hG : 0 ≤ G := by
      dsimp only [G]
      have h :=
        mul_nonneg (add_nonneg genusMassShift_pos.le genusMassCenter_pos.le)
          (add_nonneg (Real.log_nonneg (by norm_num only : (1 : ℝ) ≤ 4)) zero_le_one)
      linarith only [h]
    have hM : 0 ≤ M := by
      dsimp only [M]
      linarith only [localMultiplicity_at.1, hG, logWeighted_half_regularized_at.1]
    have hlog : 0 ≤ 1 + Real.log x := by
      linarith only [Real.log_nonneg (by linarith only [hx] : 1 ≤ x)]
    exact mul_nonneg hM (mul_nonneg (Real.sqrt_nonneg x) (pow_nonneg hlog _))
  let B (χ : ↥P) :=
    middleStripZeroSum (L χ.val).2
      (Arithmetic.boundedPrimitiveCharacterLabel_properties hn χ.val (hP χ.val χ.property)).2.2 x σ
      (H + 1)
  have hpoint (χ : ↥P) : A χ.val ≤ U χ.val + 24 * B χ + E := by
    let p := L χ.val
    obtain ⟨_, hp, hne⟩ :=
      Arithmetic.boundedPrimitiveCharacterLabel_properties hn χ.val (hP χ.val χ.property)
    have h₂ : 2 ≤ p.1.val + 1 := two_le_level_of_primitive_ne_one hp hne
    have hpx : (↑(p.1.val + 1) : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Arithmetic.boundedPrimitiveCharacterLabel_level_le hn χ.val)).trans hnx
    have hrem := split_half_remainders_le (Nat.succ_le_succ (Nat.zero_le p.1.val)) hpx hx hcut hcut'
    have ha := logWeighted_half_split_right h₂ hp hne (inv_ne_one.mpr hne) hx hσ₀ hσ₁ H hH
    dsimp only at hrem ha
    change A χ.val ≤ _ at ha
    simp only [U, L, dite_eq_left hne]
    dsimp only [B, middleStripZeroSum, E, M, G]
    linarith only [ha, hrem]
  have hs := Finset.sum_le_sum (s := P.attach) (fun χ _ ↦ hpoint χ)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, Finset.card_attach, Finset.sum_attach P A, Finset.sum_attach P U] at hs
  have hb :=
    Arithmetic.sum_norm_logCharSum_half_le_boundedLabels hn P (by linarith only [hx] : 2 ≤ x)
  rw [Finset.sum_image
      (fun χ _ ψ _ h ↦ Arithmetic.boundedPrimitiveCharacterLabel_injective hn h)] at hb
  have hc :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Arithmetic.card_character_family_le_level P)) hE
  have hd := character_level_correction_le_square P x
  change _ ≤ (∑ χ ∈ P, U χ) + 24 * (∑ χ ∈ P.attach, B χ) + n * E + _
  change _ ≤ (∑ χ ∈ P, A χ) + _ at hb
  linarith only [hs, hb, hc, hd]

/-- For θ below one half, the quadratic level-change correction is uniformly o(x). -/
theorem eventually_level_change_small_of_lt_half {ε θ : ℝ} (hε : 0 < ε)
    (ht : θ < 1 / 2) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ n : ℕ, (n : ℝ) ≤ x ^ θ → (n : ℝ) ^ 2 * (Real.log x) ^ 2 ≤ ε * x := by
  have hd : 0 < 1 - (2 * θ : ℝ) := by linarith only [ht]
  have h := Analysis.eventually_mul_one_add_log_pow_lt_rpow (div_nonneg zero_le_one hε.le) hd 2
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx₁
  intro n hn
  have hx₀ := zero_lt_one.trans_le hx₁
  have hl := Real.log_nonneg hx₁
  have hpow := (sq_le_sq₀ (Nat.cast_nonneg n) (Real.rpow_nonneg hx₀.le _)).mpr hn
  have hlog : (Real.log x) ^ 2 ≤ (1 + Real.log x) ^ 2 := by nlinarith only [hl]
  rw [one_div_mul_eq_div, div_lt_iff₀ hε, mul_comm (x ^ _)] at hx
  calc
    _ ≤ (x ^ θ) ^ 2 * (1 + Real.log x) ^ 2 :=
      mul_le_mul hpow hlog (sq_nonneg _) (sq_nonneg _)
    _ = x ^ (2 * θ : ℝ) * (1 + Real.log x) ^ 2 := by
      rw [mul_comm (2 : ℝ) θ, Real.rpow_mul hx₀.le, Real.rpow_two]
    _ ≤ x ^ (2 * θ : ℝ) * (ε * x ^ (1 - (2 * θ : ℝ))) :=
      mul_le_mul_of_nonneg_left hx.le (Real.rpow_nonneg hx₀.le _)
    _ = ε * x := by
      rw [mul_left_comm _ ε, ← Real.rpow_add hx₀,
        show (2 * θ + (1 - 2 * θ) : ℝ) = 1 by ring, Real.rpow_one]

/-- The level-change correction in the split formula is eventually at most
`ε * x`. Two factors of the level leave the power saving `17/100`. -/
theorem eventually_level_change_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ n : ℕ, (n : ℝ) ≤ x ^ (83 / 200 : ℝ) → (n : ℝ) ^ 2 * (Real.log x) ^ 2 ≤ ε * x := by
  exact eventually_level_change_small_of_lt_half hε (by norm_num only)

open Classical in
/-- Off the exceptional conductors, dyadic density above τ bounds the half-scale
character sum by εx for levels up to x^θ. Split the explicit formula at τ and use
θ + τ < 1 for the middle strip and the two level-dependent remainder terms. -/
theorem halfFamily_small_of_density {ε κ k C A θ τ d : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hθ : 0 ≤ θ) (hhalf : 1 / 2 ≤ τ) (hm : θ + τ < 1) (hA : 0 ≤ A)
    (hd : 0 < d) (hsave : A * θ ≤ 1 - d) (hs : A * (1 - τ) < 1) :
    ∃ b : ℝ,
      0 < b ∧
        ∃ H₀ : ℕ,
          0 < H₀ ∧
            ∃ X₀ : ℝ,
              8 ≤ X₀ ∧
                ∀ᶠ R : ℕ in Filter.atTop,
                  let σR := 1 - b / Real.log R
                  ∀ x : ℝ,
                    X₀ ≤ x →
                      x + 3 ≤ (R : ℝ) ^ k →
                        Real.log R ≤ κ * Real.log x →
                          ∀ (n : ℕ) [NeZero n],
                            n ≤ R →
                              (n : ℝ) ≤ x ^ θ →
                                (∀ e ∈ exceptionalConductorsAtHeight R H₀ σR, ¬e ∣ n) →
                                  let T := ⌈x⌉₊ + 2
                                  let S :=
                                    (occurrenceLedger R τ T).filter
                                      (fun o ↦ o.1.val + 1 ∣ n)
                                  (∀ σ : ℝ,
                                      τ ≤ σ →
                                        σ ≤ 1 →
                                        ∀ j : ℕ,
                                          (((S.filter (fun o ↦ σ ≤ (occurrenceValue o).re)).filter
                                                  (fun o ↦
                                                    |(occurrenceValue o).im| ≤
                                                      (2 ^ (j + 1) : ℕ))).card :
                                              ℝ) ≤
                                            C * Real.exp (A * Real.log n * (1 - σ)) *
                                              ((2 ^ (j + 1) : ℕ) : ℝ) ^
                                                (A * (1 - σ))) →
                                    ∀ (P : Finset (DirichletCharacter ℂ n)),
                                      (∀ χ ∈ P, χ ≠ 1) →
                                        ∑ χ ∈ P,
                                            ‖Arithmetic.characterLogWeightedSum x χ -
                                                Arithmetic.characterLogWeightedSum (x / 2) χ‖ ≤
                                          ε * x := by
  have he : 0 < ε / 4 := div_pos hε (by norm_num only)
  have he' : 0 < ε / 96 := div_pos hε (by norm_num only)
  have ht : τ < 1 := by linarith only [hθ, hm]
  have hθ' : θ < 1 / 2 := by linarith only [hm, hhalf]
  obtain ⟨b, hb, H₀, hH₀, hu⟩ :=
    eventually_upper_regularized_zeros (k := k) he hκ hC hA hd hsave hhalf ht hs
  let G := 12 + (genusMassShift + genusMassCenter) * (Real.log 4 + 1)
  let M := 3000 * localMultiplicityCoeff + 32 * (G + 1) + halfRemainderCoeff
  have hG : 0 ≤ G := by
    dsimp only [G]
    have h :=
      mul_nonneg (add_nonneg genusMassShift_pos.le genusMassCenter_pos.le)
        (add_nonneg (Real.log_nonneg (by norm_num only : (1 : ℝ) ≤ 4)) zero_le_one)
    linarith only [h]
  have hM : 0 ≤ M := by
    dsimp only [M]
    linarith only [localMultiplicity_at.1, hG, logWeighted_half_regularized_at.1]
  have hm := eventually_middle_character_zeros (η := 2) hθ hm (by norm_num only) he'
  have hr := eventually_level_sqrt_log_small_of_lt_half hM he hθ'
  have hc := eventually_level_change_small_of_lt_half he hθ'
  obtain ⟨X₀, hX₀⟩ :=
    Filter.eventually_atTop.mp (hm.and (hr.and (hc.and (Filter.eventually_ge_atTop (8 : ℝ)))))
  refine ⟨b, hb, H₀, hH₀, max X₀ 8, le_max_right _ _, ?_⟩
  filter_upwards [hu] with R hu
  dsimp only
  intro x hx hR hscale n _ hn hmod hav hdensity P hP
  obtain ⟨hm, hr, hc, hx₈⟩ := hX₀ x ((le_max_left _ _).trans hx)
  let H := ⌈x⌉₊ + 1
  let T := H + 1
  have hx₀ : 0 ≤ x := by linarith only [hx₈]
  have hH₁ : x ≤ ((H - 1 : ℕ) : ℝ) := by
    change x ≤ ((⌈x⌉₊ + 1 - 1 : ℕ) : ℝ)
    rw [Nat.add_sub_cancel]
    exact Nat.le_ceil x
  have hH₂ : 2 ≤ H := by
    have h : (1 : ℝ) ≤ (⌈x⌉₊ : ℝ) := (by linarith only [hx₈] : 1 ≤ x).trans (Nat.le_ceil x)
    exact Nat.succ_le_succ (by exact_mod_cast h)
  have hH₃ : (H : ℝ) + 6 ≤ 2 * x := by
    dsimp only [H]
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one hx₀, hx₈]
  have hT : (T : ℝ) ≤ x + 3 := by
    dsimp only [T, H]
    simp only [Nat.cast_add, Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one hx₀]
  have hT₂ : (T : ℝ) ≤ x ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    exact hT.trans (by nlinarith only [hx₈, sq_nonneg (x - 8)])
  have hx₁ : 1 ≤ x := by linarith only [hx₈]
  have hnx : (n : ℝ) ≤ x :=
    hmod.trans
      ((Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hθ'] : θ ≤ 1)).trans_eq
        (Real.rpow_one x))
  have hupper :=
    hu T (hH₂.trans (Nat.le_succ H)) (hT.trans hR) x (by linarith only [hx₈] : 2 ≤ x) hscale n hn
      hmod hav hdensity P hP
  have hmiddle := hm n R hn hmod T hT₂ P hP
  have hf :=
    halfFamily_split_le hn (by linarith only [hx₈]) hnx hhalf ht.le
      hH₂ hH₁ hH₃ P hP
  dsimp only at hf
  linarith only [hf, hupper, hmiddle, hr n hmod, hc n hmod]

open Classical in
/-- For a fixed density constant, choose one exceptional-set threshold and
one lower cutoff for the argument. The split explicit formula then makes
the total nonprincipal half-scale error at most `ε * x` uniformly in the
level and family. Take the ordinate cutoff to be `ceil x + 2`. -/
theorem halfFamily_small_of_density_231 {ε κ k C : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hC : 0 ≤ C) :
    ∃ b : ℝ,
      0 < b ∧
        ∃ H₀ : ℕ,
          0 < H₀ ∧
            ∃ X₀ : ℝ,
              8 ≤ X₀ ∧
                ∀ᶠ R : ℕ in Filter.atTop,
                  let σR := 1 - b / Real.log R
                  ∀ x : ℝ,
                    X₀ ≤ x →
                      x + 3 ≤ (R : ℝ) ^ k →
                        Real.log R ≤ κ * Real.log x →
                          ∀ (n : ℕ) [NeZero n],
                            n ≤ R →
                              (n : ℝ) ≤ x ^ (83 / 200 : ℝ) →
                                (∀ e ∈ exceptionalConductorsAtHeight R H₀ σR, ¬e ∣ n) →
                                  let T := ⌈x⌉₊ + 2
                                  let S :=
                                    (occurrenceLedger R (73 / 125) T).filter
                                      (fun o ↦ o.1.val + 1 ∣ n)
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
                                        ∑ χ ∈ P,
                                            ‖Arithmetic.characterLogWeightedSum x χ -
                                                Arithmetic.characterLogWeightedSum (x / 2) χ‖ ≤
                                          ε * x := by
  exact halfFamily_small_of_density (k := k) (d := 3 / 1000) hε hκ hC (by norm_num only)
    level_strip_split_231.1 level_strip_split_231.2.1 (by norm_num only) (by norm_num only)
    (by norm_num only) level_strip_split_231.2.2

/-- Off the exceptional conductors, the nonprincipal character error on the half scale
is at most εx plus the explicit remaining zero weight. The cutoff ceil x + 2 absorbs
both scalar remainders uniformly at level exponent 83/200. -/
theorem halfFamily_divisor_remainder {τ β b k ε : ℝ} (hlo : 73 / 125 ≤ τ) (hτ : τ < 117 / 200)
    (hβ : β < 11829397 / 20000000) (hb : 0 < b) (hε : 0 < ε) :
    ∃ H₀ : ℕ,
      0 < H₀ ∧
        ∃ X : ℝ,
          8 ≤ X ∧
            ∀ᶠ R : ℕ in Filter.atTop,
              ∀ x : ℝ,
                X ≤ x →
                  x + 3 ≤ (R : ℝ) ^ k →
                    ∀ (n : ℕ) [NeZero n],
                      n ≤ R →
                        (n : ℝ) ≤ x ^ (83 / 200 : ℝ) →
                          (∀ e ∈ exceptionalConductorsAtHeight R H₀ (1 - b / Real.log R), ¬e ∣ n) →
                            ∀ (P : Finset (DirichletCharacter ℂ n)),
                              (∀ χ ∈ P, χ ≠ 1) →
                                let S :=
                                  (occurrenceLedger R τ (⌈x⌉₊ + 2)).filter (fun o ↦ o.1.val + 1 ∣ n)
                                ∑ χ ∈ P,
                                    ‖Arithmetic.characterLogWeightedSum x χ -
                                        Arithmetic.characterLogWeightedSum (x / 2) χ‖ ≤
                                  ε * x +
                                    24 *
                                      ∑
                                        o ∈
                                          S.filter
                                            (fun o ↦
                                              (occurrenceValue o).re < 1 - b / Real.log R ∧
                                                (β < (occurrenceValue o).re ∨
                                                  H₀ < |(occurrenceValue o).im|)),
                                        x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  classical
  have he : 0 < ε / 3 := div_pos hε (by norm_num only)
  obtain ⟨H₀, hH₀, Y, hu⟩ :=
    regularized_packet_remainder (k := k) (η := 2) hlo hτ hβ hb (by norm_num only) he
  let G := 12 + (genusMassShift + genusMassCenter) * (Real.log 4 + 1)
  let M := 3000 * localMultiplicityCoeff + 32 * (G + 1) + halfRemainderCoeff
  have hG : 0 ≤ G := by
    dsimp only [G]
    have h :=
      mul_nonneg (add_nonneg genusMassShift_pos.le genusMassCenter_pos.le)
        (add_nonneg (Real.log_nonneg (by norm_num only : (1 : ℝ) ≤ 4)) zero_le_one)
    linarith only [h]
  have hM : 0 ≤ M := by
    dsimp only [M]
    linarith only [localMultiplicity_at.1, hG, logWeighted_half_regularized_at.1]
  have hr := eventually_level_sqrt_log_small hM he
  have hc := eventually_level_change_small he
  obtain ⟨X, hX⟩ :=
    Filter.eventually_atTop.mp (hr.and (hc.and (Filter.eventually_ge_atTop (8 : ℝ))))
  refine ⟨H₀, hH₀, max (max X Y) 8, le_max_right _ _, ?_⟩
  filter_upwards [hu] with R hu
  intro x hx hR n _ hn hmod hav P hP S
  have hx' := (le_max_left (max X Y) 8).trans hx
  obtain ⟨hr, hc, hx₈⟩ := hX x ((le_max_left X Y).trans hx')
  let H := ⌈x⌉₊ + 1
  let T := H + 1
  have hx₀ : 0 ≤ x := by linarith only [hx₈]
  have hH₁ : x ≤ ((H - 1 : ℕ) : ℝ) := by
    change x ≤ ((⌈x⌉₊ + 1 - 1 : ℕ) : ℝ)
    rw [Nat.add_sub_cancel]
    exact Nat.le_ceil x
  have hH₂ : 2 ≤ H := by
    have h : (1 : ℝ) ≤ (⌈x⌉₊ : ℝ) := (by linarith only [hx₈] : 1 ≤ x).trans (Nat.le_ceil x)
    exact Nat.succ_le_succ (by exact_mod_cast h)
  have hH₃ : (H : ℝ) + 6 ≤ 2 * x := by
    dsimp only [H]
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one hx₀, hx₈]
  have hT : (T : ℝ) ≤ x + 3 := by
    dsimp only [T, H]
    simp only [Nat.cast_add, Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one hx₀]
  have hT₂ : (T : ℝ) ≤ x ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    exact hT.trans (by nlinarith only [hx₈, sq_nonneg (x - 8)])
  have hx₁ : 1 ≤ x := by linarith only [hx₈]
  have hnx : (n : ℝ) ≤ x :=
    hmod.trans
      ((Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num only : (83 / 200 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one x))
  have hz :=
    hu x ((le_max_right X Y).trans hx') n T hn P hP (hH₂.trans (Nat.le_succ H)) (hT.trans hR) hT₂
      hmod hav
  have hf :=
    halfFamily_split_le hn (by linarith only [hx₈]) hnx (show 1 / 2 ≤ τ by linarith only [hlo])
      (show τ ≤ 1 by linarith only [hτ]) hH₂ hH₁ hH₃ P hP
  dsimp only at hf hz
  dsimp only [S]
  linarith only [hf, hz, hr n hmod, hc n hmod]

end LogFreeDensity

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
