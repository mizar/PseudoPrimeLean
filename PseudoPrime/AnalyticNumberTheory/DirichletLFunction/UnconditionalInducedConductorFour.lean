/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.FixedConductorCardinality
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.PrimitiveHalfScaleTransfer
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.UnconditionalFixedModulusHalfSum
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.UnconditionalGenusTail

/-! # Uniform half-scale errors for families induced from conductor four -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

/-- A threshold for the sum of the log-weighted half-scale errors of nonprincipal
characters induced from conductor four, including the level-change correction. -/
abbrev InducedConductorFourBudget (ε X : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q],
    ∀ S : Finset (DirichletCharacter ℂ q),
      (∀ χ ∈ S, χ ≠ 1) →
        (∀ χ ∈ S, χ.conductor = 4) →
        ∀ x : ℝ,
          X ≤ x →
            (∑ χ ∈ S,
                ‖Arithmetic.characterLogWeightedSum x χ -
                    Arithmetic.characterLogWeightedSum (x / 2) χ‖) ≤
              ε * x + (S.card : ℝ) * ((q.primeFactors.card : ℝ) * (Real.log x) ^ 2)

/-- Transfer a conductor-four estimate valid from a specified threshold to all
finite families induced from conductor four. The number of primitive labels
controls the aggregate linear error, and the level-change correction is explicit. -/
theorem inducedConductor4_halfSum_at {ε X : ℝ} (hε : 0 < ε) (hX : 2 ≤ X)
    (hfour :
      ∀ x ≥ X,
        ∀ χ : DirichletCharacter ℂ 4,
          χ.IsPrimitive →
            χ ≠ 1 →
            ‖Arithmetic.characterLogWeightedSum x χ -
                  Arithmetic.characterLogWeightedSum (x / 2) χ‖ ≤
              (ε / ((Fintype.card (DirichletCharacter ℂ 4) : ℝ) + 1)) * x) :
    ∀ (q : ℕ) [NeZero q],
      ∀ S : Finset (DirichletCharacter ℂ q),
        (∀ χ ∈ S, χ ≠ 1) →
          (∀ χ ∈ S, χ.conductor = 4) →
          ∀ x : ℝ,
            X ≤ x →
              (∑ χ ∈ S,
                  ‖Arithmetic.characterLogWeightedSum x χ -
                      Arithmetic.characterLogWeightedSum (x / 2) χ‖) ≤
                ε * x + (S.card : ℝ) * ((q.primeFactors.card : ℝ) * (Real.log x) ^ 2) := by
  classical
  let N : ℝ := Fintype.card (DirichletCharacter ℂ 4)
  have hN : 0 < N + 1 := by
    dsimp only [N]
    linarith only [(Nat.cast_nonneg (Fintype.card (DirichletCharacter ℂ 4)) :
        (0 : ℝ) ≤ Fintype.card (DirichletCharacter ℂ 4))]
  let δ : ℝ := ε / (N + 1)
  have hδ : 0 ≤ δ := (div_pos hε hN).le
  intro q inst S hne hcon x hx
  have hx2 : 2 ≤ x := hX.trans hx
  have hxX : X ≤ x := hx
  have hsource (χ : DirichletCharacter ℂ q) (hχ : χ ∈ S) :
    ‖Arithmetic.characterLogWeightedSum x χ.primitiveCharacter -
          Arithmetic.characterLogWeightedSum (x / 2) χ.primitiveCharacter‖ ≤
      δ * x := by
    have htransport :
      ∀ (d : ℕ),
        d = 4 →
          ∀ ψ : DirichletCharacter ℂ d,
            ψ.IsPrimitive →
              ψ ≠ 1 →
              ‖Arithmetic.characterLogWeightedSum x ψ -
                    Arithmetic.characterLogWeightedSum (x / 2) ψ‖ ≤
                δ * x := by
      intro d hd
      subst d
      exact hfour x hxX
    exact
      htransport χ.conductor (hcon χ hχ) χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
        (Arithmetic.primitiveCharacter_ne_one_of_ne_one (hne χ hχ))
  have hcard : (S.card : ℝ) ≤ N := by
    dsimp only [N]
    exact_mod_cast Arithmetic.card_character_family_of_fixed_conductor_le S 4 hcon
  have hm := mul_le_mul_of_nonneg_right (hcard.trans (le_add_of_nonneg_right zero_le_one)) hδ
  have hδeq : δ * (N + 1) = ε := div_mul_cancel₀ _ hN.ne'
  have hscalar : (S.card : ℝ) * δ ≤ ε := by nlinarith only [hm, hδeq]
  have hs :=
    Finset.sum_le_sum (s := S)
      (fun χ hχ ↦
        (Arithmetic.norm_characterLogSum_half_le_primitive_add χ hx2).trans
          (add_le_add (hsource χ hχ) le_rfl))
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  have hsmall := mul_le_mul_of_nonneg_right hscalar (by linarith only [hx2] : 0 ≤ x)
  nlinarith only [hs, hsmall]

/-- Finite-height zero data for primitive characters modulo four supplies the
induced conductor-four budget. The cutoff uses the existing regularized
remainder coefficient and allows for the ambient level-change correction. -/
theorem inducedConductor4_halfSum_at_height {ε T η M R A : ℝ} (hε : 0 < ε) (hη₀ : 0 < η)
    (hη₁ : η ≤ 1) (hM₀ : 0 ≤ M)
    (hRε : R ≤ (ε / ((Fintype.card (DirichletCharacter ℂ 4) : ℝ) + 1)) / 6)
    (hgap :
      ∀ χ : DirichletCharacter ℂ 4,
        χ.IsPrimitive →
          χ ≠ 1 →
          ∀ ρ : ℂ,
            MeromorphicOn.divisor χ.completedLFunction Set.univ ρ ≠ 0 → |ρ.im| ≤ T → ρ.re ≤ 1 - η)
    (hM :
      ∀ χ : DirichletCharacter ℂ 4,
        χ.IsPrimitive →
          χ ≠ 1 →
          (∑' ρ : ℂ,
              (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ) ≤
            M)
    (hR :
      ∀ χ : DirichletCharacter ℂ 4,
        χ.IsPrimitive →
          χ ≠ 1 →
          (∑' ρ : ℂ,
              if T < |ρ.im| then
                (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ
              else 0) ≤
            R)
    (hA :
      ∀ χ : DirichletCharacter ℂ 4,
        χ.IsPrimitive →
          χ ≠ 1 →
          ‖(Real.log 2 : ℂ) * (logDeriv χ.completedLFunction 2 - logDeriv χ.completedLFunction 0)‖ ≤
            A) :
    InducedConductorFourBudget ε
      (max 4
        (fixedHalfErrorCutoff (ε / ((Fintype.card (DirichletCharacter ℂ 4) : ℝ) + 1)) η M A
          halfRemainderCoeff)) := by
  let δ := ε / ((Fintype.card (DirichletCharacter ℂ 4) : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
  have h₂₄ : (2 : ℝ) < 4 := by norm_num only
  apply inducedConductor4_halfSum_at hε (h₂₄.le.trans (le_max_left _ _))
  intro x hx χ hp hne
  have hx₄ := (le_max_left (4 : ℝ) (fixedHalfErrorCutoff δ η M A halfRemainderCoeff)).trans hx
  have hbound :=
    logWeighted_half_div_scale_at_cutoff (by decide : 2 ≤ 4) hp hne (inv_ne_one.mpr hne)
      (h₂₄.trans_le hx₄) hδ hη₀ hη₁ hM₀ regularizedHalfRemainder_at.1.le hRε
      ((le_max_right _ _).trans hx) (hgap χ hp hne) (hM χ hp hne) (hR χ hp hne) (hA χ hp hne)
      (regularizedHalfRemainder_at.2 4 χ hp hne x hx₄)
  have hx₀ := (zero_lt_two.trans h₂₄).trans_le hx₄
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx₀] at hbound
  exact (div_le_iff₀ hx₀).mp hbound

/-- For `H ≥ 2`, the explicit conductor-four tail is at most
`312 * localMultiplicityCoeff / sqrt (H+3)`. This coarser bound gives a
height test using a square and no logarithms. -/
theorem conductor4_tail_le_sqrt {H : ℕ} (hH : 2 ≤ H) :
    12 * localMultiplicityCoeff * Real.log 4 / ((H - 1 : ℕ) : ℝ) +
        96 * localMultiplicityCoeff * (Real.log ((H + 3 : ℕ) : ℝ) + 2) / (H + 3) ≤
      312 * localMultiplicityCoeff / Real.sqrt ((H + 3 : ℕ) : ℝ) := by
  let u : ℝ := (H + 3 : ℕ)
  let v : ℝ := (H - 1 : ℕ)
  have h₂ : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hv : 0 < v := Nat.cast_pos.mpr (show 0 < H - 1 by omega)
  have hu : 1 ≤ u := by
    dsimp only [u]
    rw [Nat.cast_add, Nat.cast_ofNat]
    linarith only [h₂]
  have huv : u ≤ 5 * v := by
    dsimp only [u, v]
    rw [Nat.cast_add, Nat.cast_sub (show 1 ≤ H by omega), Nat.cast_one, Nat.cast_ofNat]
    linarith only [h₂]
  have hs := Real.sqrt_pos.mpr (zero_lt_one.trans_le hu)
  have hsu : Real.sqrt u ≤ u := Real.sqrt_le_self_iff.mpr (Or.inr hu)
  have hK := localMultiplicity_at.1.le
  have hl₄ : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num only, Real.log_pow, Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  have hlog := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt (zero_le_one.trans hu)] at hlog
  have hlogu : Real.log u + 2 ≤ 2 * Real.sqrt u := by linarith only [hlog]
  have hfirst :
    12 * localMultiplicityCoeff * Real.log 4 / v ≤ 120 * localMultiplicityCoeff / Real.sqrt u := by
    rw [div_le_div_iff₀ hv hs]
    have h₁ := mul_le_mul_of_nonneg_right hl₄ hs.le
    have h₂ : 2 * Real.sqrt u ≤ 10 * v := by linarith only [hsu, huv]
    have h := mul_le_mul_of_nonneg_left (h₁.trans h₂) hK
    nlinarith only [h]
  have hsecond :
    96 * localMultiplicityCoeff * (Real.log u + 2) / u ≤
      192 * localMultiplicityCoeff / Real.sqrt u := by
    rw [div_le_div_iff₀ (zero_lt_one.trans_le hu) hs]
    have h := mul_le_mul_of_nonneg_right hlogu hs.le
    rw [show 2 * Real.sqrt u * Real.sqrt u = 2 * (Real.sqrt u) ^ 2 by ring,
      Real.sq_sqrt (zero_le_one.trans hu)] at h
    nlinarith only [mul_le_mul_of_nonneg_left h hK]
  change
    12 * localMultiplicityCoeff * Real.log 4 / v +
        96 * localMultiplicityCoeff * (Real.log u + 2) / ((H : ℝ) + 3) ≤
      312 * localMultiplicityCoeff / Real.sqrt u
  rw [show (H : ℝ) + 3 = u by simp only [u, Nat.cast_add, Nat.cast_ofNat]]
  exact (add_le_add hfirst hsecond).trans_eq (by ring)

/-- A square bound on the integer height suffices to fit the conductor-four
tail into one sixth of a positive per-character error allowance. -/
theorem conductor4_tail_le_of_height {H : ℕ} {δ : ℝ} (hH : 2 ≤ H) (hδ : 0 < δ)
    (hheight : (1872 * localMultiplicityCoeff / δ) ^ 2 ≤ ((H + 3 : ℕ) : ℝ)) :
    12 * localMultiplicityCoeff * Real.log 4 / ((H - 1 : ℕ) : ℝ) +
        96 * localMultiplicityCoeff * (Real.log ((H + 3 : ℕ) : ℝ) + 2) / (H + 3) ≤
      δ / 6 := by
  have hs := Real.sqrt_le_sqrt hheight
  rw [Real.sqrt_sq
      (div_nonneg (mul_nonneg (by norm_num only) localMultiplicity_at.1.le) hδ.le)] at hs
  have hu : (0 : ℝ) < ((H + 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine (conductor4_tail_le_sqrt hH).trans ((div_le_iff₀ (Real.sqrt_pos.mpr hu)).mpr ?_)
  have h := (div_le_iff₀ hδ).mp hs
  linarith only [h]

/-- The finite-height gap bounds the total mass for conductor four by
reflection and comparison with the shifted inverse-square mass. -/
noncomputable def conductor4_mass_bound (η : ℝ) : ℝ :=
  (1 + (3 / 2 : ℝ) / η) ^ 2 *
    (2 *
      (12 + LogFreeDensity.genusMassShift * (Real.log 4 + 1) + Real.log 4 +
        LogFreeDensity.genusMassCenter * (Real.log 4 + 1)))

/-- The conductor-four cutoff uses an integer height `H+1` and a scalar
inequality for the inverse-square tail. Reflecting the supplied zero gap
excludes a disk around zero and supplies the total mass and fixed correction. -/
theorem inducedConductor4_halfSum_at_bin {ε η : ℝ} {H : ℕ} (hε : 0 < ε) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hH : 2 ≤ H)
    (htail :
      12 * localMultiplicityCoeff * Real.log 4 / ((H - 1 : ℕ) : ℝ) +
          96 * localMultiplicityCoeff * (Real.log ((H + 3 : ℕ) : ℝ) + 2) / (H + 3) ≤
        (ε / ((Fintype.card (DirichletCharacter ℂ 4) : ℝ) + 1)) / 6)
    (hgap :
      ∀ χ : DirichletCharacter ℂ 4,
        χ.IsPrimitive →
          χ ≠ 1 → ∀ ρ : ℂ, χ.completedLFunction ρ = 0 → |ρ.im| ≤ ((H + 1 : ℕ) : ℝ) → ρ.re ≤ 1 - η) :
    let M := conductor4_mass_bound η
    InducedConductorFourBudget ε
      (max 4
        (fixedHalfErrorCutoff (ε / ((Fintype.card (DirichletCharacter ℂ 4) : ℝ) + 1)) η M
          (2 * Real.log 2 * M) halfRemainderCoeff)) := by
  have hl := Real.log_nonneg (by norm_num only : (1 : ℝ) ≤ 4)
  have hM₀ : 0 ≤ conductor4_mass_bound η := by
    unfold conductor4_mass_bound
    apply mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num only) _)
    linarith only [hl, mul_nonneg LogFreeDensity.genusMassShift_pos.le (add_nonneg hl zero_le_one),
      mul_nonneg LogFreeDensity.genusMassCenter_pos.le (add_nonneg hl zero_le_one)]
  have hM (χ : DirichletCharacter ℂ 4) (hp : χ.IsPrimitive) (hne : χ ≠ 1) :
    (∑' ρ : ℂ, (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ) ≤
      conductor4_mass_bound η := by
    have hinv := inv_ne_one.mpr hne
    apply inverseSquareMass_le_of_disk (by decide : 2 ≤ 4) hp hne hinv hη₀
    intro ρ hz
    by_cases hh : |ρ.im| ≤ ((H + 1 : ℕ) : ℝ)
    · have hz' :=
        completed_inv_zero_of_one_sub_zero hp (1 - ρ) (by simpa only [sub_sub_cancel] using hz)
      have hh' : |(1 - ρ).im| ≤ ((H + 1 : ℕ) : ℝ) := by
        simpa only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] using hh
      have hr := hgap χ⁻¹ (character_isPrimitive_inv hp) hinv (1 - ρ) hz' hh'
      rw [Complex.sub_re, Complex.one_re] at hr
      exact
        (show η ≤ ρ.re by linarith only [hr]).trans
          ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    · have hH' : (1 : ℝ) ≤ ((H + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ H + 1 by omega)
      exact (hη₁.trans hH').trans ((le_of_not_ge hh).trans (Complex.abs_im_le_norm _))
  exact
    inducedConductor4_halfSum_at_height hε hη₀ hη₁ hM₀ htail
      (fun χ hp hne ρ hd => hgap χ hp hne ρ (completed_zero_of_divisor_ne_zero hne hd)) hM
      (fun _ hp hne => inverseSquareTail_le (by decide : 2 ≤ 4) hp hne (inv_ne_one.mpr hne) hH)
      (fun χ hp hne =>
        halfGenusCorrection_le_mass (by decide : 2 ≤ 4) hp hne (inv_ne_one.mpr hne) (hM χ hp hne))

/-- For any positive error rate, one threshold works for every finite
nonprincipal family at any nonzero level whose primitive conductors are all four.
Its aggregate half-scale norm is at most the requested linear error plus the
explicit level-change correction. Injective primitive labels bound the number of
such characters by the fixed number modulo four; apply the fixed-modulus limit
at a correspondingly smaller error rate. The leading error is independent of the
ambient modulus and no quantitative zero-free region for conductor four is assumed. -/
theorem inducedConductor4_halfSum_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℝ,
      2 ≤ X ∧
        ∀ (q : ℕ) [NeZero q],
          ∀ S : Finset (DirichletCharacter ℂ q),
            (∀ χ ∈ S, χ ≠ 1) →
              (∀ χ ∈ S, χ.conductor = 4) →
              ∀ x : ℝ,
                X ≤ x →
                  (∑ χ ∈ S,
                      ‖Arithmetic.characterLogWeightedSum x χ -
                          Arithmetic.characterLogWeightedSum (x / 2) χ‖) ≤
                    ε * x + (S.card : ℝ) * ((q.primeFactors.card : ℝ) * (Real.log x) ^ 2) := by
  classical
  let N : ℝ := Fintype.card (DirichletCharacter ℂ 4)
  have hN : 0 < N + 1 := by
    dsimp only [N]
    linarith only [(Nat.cast_nonneg (Fintype.card (DirichletCharacter ℂ 4)) :
        (0 : ℝ) ≤ Fintype.card (DirichletCharacter ℂ 4))]
  let δ : ℝ := ε / (N + 1)
  have hδ : 0 < δ := div_pos hε hN
  obtain ⟨X, _, hfour⟩ := uniform_conductor_four_halfSum_bound hδ
  refine ⟨max 2 X, le_max_left _ _, inducedConductor4_halfSum_at hε (le_max_left _ _) ?_⟩
  intro x hx χ hp hne
  exact hfour x ((le_max_right _ _).trans hx) χ hp hne

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
