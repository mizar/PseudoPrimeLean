/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.UnconditionalRegularizedTruncation
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.UnconditionalLogRemainderBound

/-! # An unconditional truncated half-scale arithmetic budget -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

/-- Every completed zero in the natural-height rectangle has absolute ordinate
at most that height. Extract the imaginary coordinate interval. This applies to
finite lower-strip packets before the unconditional local counting estimate. -/
theorem completedZerosInRectangle_height_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) (σ : ℝ) (H : ℕ) {ρ : ℂ}
    (hρ :
      ρ ∈
        completedZerosInRectangle χ hne ((σ : ℂ) - (H : ℝ) * Complex.I)
          ((1 : ℂ) + (H : ℝ) * Complex.I)) :
    |ρ.im| ≤ H := by
  have hb := (mem_completedZerosInRectangle_iff.mp hρ).1
  rw [completedRectangleBox, Rectangle.rectangleClosedBox, Complex.mem_reProdIm] at hb
  have him := hb.2
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_one, zero_sub, Complex.add_im, Complex.one_im, zero_add, add_zero,
    Complex.ofReal_re] at him
  rw [Set.uIcc_of_le (by linarith only [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)] : -(H : ℝ) ≤ H)] at him
  exact abs_le.mpr him

/-- For a modulus, scale, natural cutoff, and local-count constant, collect the
proved original high-zero tail and the genus correction into one explicit real
bound. Its modulus dependence is logarithmic. The half-scale family budget uses
this expression while choosing its height independently of the arithmetic scale. -/
noncomputable def regularizedHighZeroTailMajorant (q : ℕ) (x : ℝ) (H : ℕ) (K : ℝ) : ℝ :=
  24 * x * K * Real.log q / ((H - 1 : ℕ) : ℝ) +
    192 * x * K * (Real.log ((H + 3 : ℕ) : ℝ) + 2) / (H + 3) +
    Real.log 2 *
      (32 *
        (12 + LogFreeDensity.genusMassShift * (Real.log 4 + 1) + Real.log q +
          LogFreeDensity.genusMassCenter * (Real.log 4 + 1)))

/-- In the half-scale arithmetic formula, retain the right half-strip
rectangle and charge only logarithmic height dependence to the finite
left half-strip. The original high-tail and arithmetic estimates are
unchanged. This permits a polynomial height without a linear height
factor multiplying the left-strip term. -/
theorem logWeighted_half_truncated_left_log {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {x : ℝ}
    (hx : 4 ≤ x) (H : ℕ) (hH : 2 ≤ H) :
    ‖Arithmetic.characterLogWeightedSum x χ - Arithmetic.characterLogWeightedSum (x / 2) χ‖ ≤
      (∑
          ρ ∈
            completedZerosInRectangle χ hne (((1 / 2 : ℝ) : ℂ) - ((H + 1 : ℕ) : ℝ) * Complex.I)
              ((1 : ℂ) + ((H + 1 : ℕ) : ℝ) * Complex.I),
          ‖regularizedLogHalfZeroTerm χ x ρ‖) +
        ((3 * localMultiplicityCoeff * (Real.log q + Real.log 5 + 1)) *
            regularizedLowHeightMajorant x (1 / 2) +
          (4 * Real.sqrt x + 4 * Real.log 2) *
            (48 * localMultiplicityCoeff * (Real.log q + Real.log (4 + ((H + 1 : ℕ) : ℝ)) + 1))) +
        regularizedHighZeroTailMajorant q x H localMultiplicityCoeff +
        halfRemainderCoeff * (Real.log x + 1) := by
  have hx₂ : 2 ≤ x := by linarith only [hx]
  have ha := logWeighted_half_regularized_at.2 q hq χ hp hne hinv x hx
  have hs := regularizedHalfTerm_truncated_bound hq hp hne hinv hx₂ (1 / 2) (H + 1)
  have hl :=
    regularized_left_sum_log_height hq hp hne hinv hx₂ (H + 1)
      ((completedZerosInRectangle χ hne ((0 : ℂ) - ((H + 1 : ℕ) : ℝ) * Complex.I)
            ((1 : ℂ) + ((H + 1 : ℕ) : ℝ) * Complex.I)).filter
        (fun ρ ↦ ρ.re ≤ 1 / 2))
      (fun ρ hρ ↦
        ⟨(rectangleZero_halfStrip_re_bounds hne (by norm_num only : (0 : ℝ) ≤ 1) (H + 1)
              (Finset.mem_filter.mp hρ).1).1,
          (Finset.mem_filter.mp hρ).2⟩)
      (fun ρ hρ ↦ completedZerosInRectangle_height_le hne 0 (H + 1) (Finset.mem_filter.mp hρ).1)
  have ht := regularizedHalfTerm_tail_at.2 q hq χ hp hne hinv x hx₂ H hH
  change _ ≤ regularizedHighZeroTailMajorant q x H localMultiplicityCoeff at ht
  linarith only [ha, hs, hl, ht]

/-- For any split in the right half-strip, keep the upper rectangle and
bound the intervening finite zero sum by its inverse-norm power weights.
The left half-strip, high tail, and arithmetic remainder keep their
separate bounds from the half-scale formula. -/
theorem logWeighted_half_split_right {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {x σ : ℝ} (hx : 4 ≤ x) (hσ₀ : 1 / 2 ≤ σ)
    (hσ₁ : σ ≤ 1) (H : ℕ) (hH : 2 ≤ H) :
    let T := H + 1
    let S :=
      completedZerosInRectangle χ hne (((1 / 2 : ℝ) : ℂ) - (T : ℝ) * Complex.I)
        ((1 : ℂ) + (T : ℝ) * Complex.I)
    ‖Arithmetic.characterLogWeightedSum x χ - Arithmetic.characterLogWeightedSum (x / 2) χ‖ ≤
      (∑
          ρ ∈
            completedZerosInRectangle χ hne ((σ : ℂ) - (T : ℝ) * Complex.I)
              ((1 : ℂ) + (T : ℝ) * Complex.I),
          ‖regularizedLogHalfZeroTerm χ x ρ‖) +
        24 *
          (∑ ρ ∈ S.filter (fun ρ ↦ ρ.re < σ),
            (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) * (x ^ ρ.re / ‖ρ‖)) +
        ((3 * localMultiplicityCoeff * (Real.log q + Real.log 5 + 1)) *
            regularizedLowHeightMajorant x (1 / 2) +
          (4 * Real.sqrt x + 4 * Real.log 2) *
            (48 * localMultiplicityCoeff * (Real.log q + Real.log (4 + (T : ℝ)) + 1))) +
        regularizedHighZeroTailMajorant q x H localMultiplicityCoeff +
        halfRemainderCoeff * (Real.log x + 1) := by
  classical
  dsimp only
  let T := H + 1
  let S :=
    completedZerosInRectangle χ hne (((1 / 2 : ℝ) : ℂ) - (T : ℝ) * Complex.I)
      ((1 : ℂ) + (T : ℝ) * Complex.I)
  let U :=
    completedZerosInRectangle χ hne ((σ : ℂ) - (T : ℝ) * Complex.I) ((1 : ℂ) + (T : ℝ) * Complex.I)
  let f (ρ : ℂ) := ‖regularizedLogHalfZeroTerm χ x ρ‖
  let p (ρ : ℂ) := ρ.re < σ
  have hx₂ : 2 ≤ x := by linarith only [hx]
  have hsub : S.filter (fun ρ ↦ ¬p ρ) = U := by
    apply Finset.Subset.antisymm
    · intro ρ hρ
      obtain ⟨hS, hr⟩ := Finset.mem_filter.mp hρ
      exact
        completed_zero_mem_rectangle_bounds hne (mem_completedZerosInRectangle_iff.mp hS).2
          (le_of_not_gt hr) (rectangleZero_halfStrip_re_bounds hne (by norm_num only) T hS).2 T
          (completedZerosInRectangle_height_le hne (1 / 2) T hS)
    · intro ρ hρ
      have hr := rectangleZero_halfStrip_re_bounds hne hσ₁ T hρ
      exact
        Finset.mem_filter.mpr
          ⟨completed_zero_mem_rectangle_bounds hne (mem_completedZerosInRectangle_iff.mp hρ).2
              (hσ₀.trans hr.1) hr.2 T (completedZerosInRectangle_height_le hne σ T hρ),
            not_lt_of_ge hr.1⟩
  have hmid :
    ∑ ρ ∈ S.filter p, f ρ ≤
      24 *
        ∑ ρ ∈ S.filter p,
          (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) * (x ^ ρ.re / ‖ρ‖) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ρ hρ
    have hr :=
      rectangleZero_halfStrip_re_bounds hne (by norm_num only : (1 / 2 : ℝ) ≤ 1) T
        (Finset.mem_filter.mp hρ).1
    exact regularizedHalfTerm_inv_norm_le hne hx₂ hr.1 hr.2
  have hf := Finset.sum_filter_add_sum_filter_not S p f
  rw [hsub] at hf
  have hformula := logWeighted_half_truncated_left_log hq hp hne hinv hx H hH
  change _ ≤ (∑ ρ ∈ S, f ρ) + _ + _ + _ at hformula
  change _ ≤ (∑ ρ ∈ U, f ρ) + 24 * (∑ ρ ∈ S.filter p, _) + _ + _ + _
  linarith only [hformula, hmid, hf]

/-- There are positive absolute remainder, local-count, and tail constants giving
the displayed half-scale arithmetic bound for every primitive nonprincipal
character with nonprincipal inverse, modulus at least two, scale at least four,
real threshold at most one, and integer cutoff at least two. Split the regularized
zero sum at height `H+1`, apply the below-threshold count and high-tail bounds,
and retain only the near-one finite norm sum as the density-controlled term.
All analytic estimates in this interface are unconditional. -/
theorem logWeighted_half_truncated_at :
    0 < halfRemainderCoeff ∧
      0 < localMultiplicityCoeff ∧
      0 < localMultiplicityCoeff ∧
      ∀ (q : ℕ) [NeZero q],
        2 ≤ q →
          ∀ (χ : DirichletCharacter ℂ q),
            χ.IsPrimitive →
              ∀ hne : χ ≠ 1,
                χ⁻¹ ≠ 1 →
                  ∀ (x σ : ℝ),
                    4 ≤ x →
                      σ ≤ 1 →
                      ∀ (H : ℕ),
                        2 ≤ H →
                          ‖Arithmetic.characterLogWeightedSum x χ -
                                Arithmetic.characterLogWeightedSum (x / 2) χ‖ ≤
                            (∑
                                ρ ∈
                                  completedZerosInRectangle χ hne
                                    ((σ : ℂ) - ((H + 1 : ℕ) : ℝ) * Complex.I)
                                    ((1 : ℂ) + ((H + 1 : ℕ) : ℝ) * Complex.I),
                                ‖regularizedLogHalfZeroTerm χ x ρ‖) +
                              ((2 * ((H + 1 : ℕ) : ℝ) + 1) * localMultiplicityCoeff *
                                  (Real.log q + Real.log (4 + ((H + 1 : ℕ) : ℝ)) + 1)) *
                                regularizedLowHeightMajorant x σ +
                              regularizedHighZeroTailMajorant q x H localMultiplicityCoeff +
                              halfRemainderCoeff * (Real.log x + 1) := by
  obtain ⟨hC, harith⟩ := logWeighted_half_regularized_at
  obtain ⟨hK, hlow⟩ := regularizedHalfTerm_low_at
  obtain ⟨_, htail⟩ := regularizedHalfTerm_tail_at
  refine ⟨hC, hK, hK, ?_⟩
  intro q inst hq χ hp hne hinv x σ hx hσ H hH
  have hx2 : 2 ≤ x := by linarith only [hx]
  have hb := harith q hq χ hp hne hinv x hx
  have hs := regularizedHalfTerm_truncated_bound hq hp hne hinv hx2 σ (H + 1)
  have hl :=
    hlow q hq χ hp hne hinv x σ hx2 hσ (H + 1)
      ((completedZerosInRectangle χ hne ((0 : ℂ) - ((H + 1 : ℕ) : ℝ) * Complex.I)
            ((1 : ℂ) + ((H + 1 : ℕ) : ℝ) * Complex.I)).filter
        (fun ρ ↦ ρ.re ≤ σ))
      (fun ρ hρ ↦ (Finset.mem_filter.mp hρ).2)
      (fun ρ hρ ↦ completedZerosInRectangle_height_le hne 0 (H + 1) (Finset.mem_filter.mp hρ).1)
  have ht := htail q hq χ hp hne hinv x hx2 H hH
  change _ ≤ regularizedHighZeroTailMajorant q x H localMultiplicityCoeff at ht
  linarith only [hb, hs, hl, ht]

/-- There are positive absolute remainder, local-count, and tail constants giving
the displayed half-scale arithmetic bound for every primitive nonprincipal
character with nonprincipal inverse, modulus at least two, scale at least four,
real threshold at most one, and integer cutoff at least two. Split the regularized
zero sum at height `H+1`, apply the below-threshold count and high-tail bounds,
and retain only the near-one finite norm sum as the density-controlled term.
All analytic estimates in this interface are unconditional. -/
theorem logWeighted_half_truncated_bound :
    ∃ C K T : ℝ,
      0 < C ∧
        0 < K ∧
        0 < T ∧
        ∀ (q : ℕ) [NeZero q],
          2 ≤ q →
            ∀ (χ : DirichletCharacter ℂ q),
              χ.IsPrimitive →
                ∀ hne : χ ≠ 1,
                  χ⁻¹ ≠ 1 →
                    ∀ (x σ : ℝ),
                      4 ≤ x →
                        σ ≤ 1 →
                        ∀ (H : ℕ),
                          2 ≤ H →
                            ‖Arithmetic.characterLogWeightedSum x χ -
                                  Arithmetic.characterLogWeightedSum (x / 2) χ‖ ≤
                              (∑
                                  ρ ∈
                                    completedZerosInRectangle χ hne
                                      ((σ : ℂ) - ((H + 1 : ℕ) : ℝ) * Complex.I)
                                      ((1 : ℂ) + ((H + 1 : ℕ) : ℝ) * Complex.I),
                                  ‖regularizedLogHalfZeroTerm χ x ρ‖) +
                                ((2 * ((H + 1 : ℕ) : ℝ) + 1) * K *
                                    (Real.log q + Real.log (4 + ((H + 1 : ℕ) : ℝ)) + 1)) *
                                  regularizedLowHeightMajorant x σ +
                                regularizedHighZeroTailMajorant q x H T +
                                C * (Real.log x + 1) := by
  obtain ⟨hC, hK, hT, hbound⟩ := logWeighted_half_truncated_at
  exact ⟨_, _, _, hC, hK, hT, hbound⟩

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
