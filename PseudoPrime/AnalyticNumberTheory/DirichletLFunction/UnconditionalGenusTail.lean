/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.UnconditionalGenusTailKernel

/-! # Uniform unconditional high-genus correction bounds -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

/-- For a primitive nonprincipal character of modulus at least two and with
nonprincipal inverse, the shifted inverse-square mass at three halves has the
explicit logarithmic modulus bound displayed below. Specialize the existing
unconditional genus estimate to shift one half and height zero. Both constants
are fixed independently of the modulus. -/
theorem completed_genusMass_3_2_bound {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) :
    (∑' ρ : ℂ,
        (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) *
          ‖(((3 / 2 : ℝ) : ℂ) - ρ)⁻¹‖ ^ 2) ≤
      2 *
        (12 + LogFreeDensity.genusMassShift * (Real.log 4 + 1) + Real.log q +
          LogFreeDensity.genusMassCenter * (Real.log 4 + 1)) := by
  obtain ⟨A, B, hA, hB, _, _, hb⟩ :=
    LogFreeDensity.exists_genusMassBound hq hne hp hinv (η := 1 / 2) (by norm_num only) le_rfl 0
  rw [hA, hB] at hb
  norm_num only [Complex.ofReal_zero, mul_zero, add_zero, abs_zero] at hb
  linarith only [hb]

/-- For a primitive nonprincipal character with nonprincipal inverse and modulus
at least two, any genus tail starting at absolute height at least one is bounded
by sixteen times the full shifted mass. Bound finite sums pointwise and use
summability of the nonnegative shifted mass. This retains actual multiplicities
and applies without RH or quantitative zero exclusion. -/
theorem completed_genusTail_le_shiftedMass {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {R : ℝ}
    (hR : 1 ≤ R) :
    (∑' ρ : ℂ,
        if R ≤ |ρ.im| then
          ‖(MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℂ) *
              (1 / ((2 : ℂ) - ρ) + 1 / ρ)‖
        else 0) ≤
      16 *
        ∑' ρ : ℂ,
          (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) *
            ‖(((3 / 2 : ℝ) : ℂ) - ρ)⁻¹‖ ^ 2 := by
  have hAn : AnalyticOnNhd ℂ χ.completedLFunction Set.univ := fun z _ ↦
    (χ.differentiable_completedLFunction hne).analyticAt z
  have hn (ρ : ℂ) :
    0 ≤
      (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) *
        ‖(((3 / 2 : ℝ) : ℂ) - ρ)⁻¹‖ ^ 2 :=
    mul_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hAn ρ) (sq_nonneg _)
  have hs :=
    LogFreeDensity.summable_genusInvSq hq hne hp hinv (s := ((3 / 2 : ℝ) : ℂ))
      (by norm_num only [Complex.ofReal_re])
  apply Real.tsum_le_of_sum_le (fun ρ ↦ ite_nonneg (norm_nonneg _) le_rfl)
  intro S
  have hf := hs.sum_le_tsum S (fun ρ _ ↦ hn ρ)
  have ht :
    (∑ ρ ∈ S,
        if R ≤ |ρ.im| then
          ‖(MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℂ) *
              (1 / ((2 : ℂ) - ρ) + 1 / ρ)‖
        else 0) ≤
      16 *
        ∑ ρ ∈ S,
          (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) *
            ‖(((3 / 2 : ℝ) : ℂ) - ρ)⁻¹‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ρ _
    by_cases hh : R ≤ |ρ.im|
    · rw [ite_eq_left hh]
      simpa only [mul_assoc] using completed_genusTerm_shiftedMass_le hp hne hinv (hR.trans hh)
    · rw [ite_eq_right hh]
      exact mul_nonneg (by norm_num only) (hn ρ)
  exact ht.trans (mul_le_mul_of_nonneg_left hf (by norm_num only))

/-- For a primitive nonprincipal character with nonprincipal inverse and modulus
at least two, every high genus tail has a uniform bound of size `O(log q)` with
the two fixed constants displayed below. Combine the tail-to-mass comparison
with the explicit shifted bound. The bound is independent of the tail cutoff
and supplies the correction term in the regularized explicit-formula budget. -/
theorem completed_genusTail_uniform_bound {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {R : ℝ}
    (hR : 1 ≤ R) :
    (∑' ρ : ℂ,
        if R ≤ |ρ.im| then
          ‖(MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℂ) *
              (1 / ((2 : ℂ) - ρ) + 1 / ρ)‖
        else 0) ≤
      32 *
        (12 + LogFreeDensity.genusMassShift * (Real.log 4 + 1) + Real.log q +
          LogFreeDensity.genusMassCenter * (Real.log 4 + 1)) := by
  have ht := completed_genusTail_le_shiftedMass hq hp hne hinv hR
  have hm := completed_genusMass_3_2_bound hq hp hne hinv
  linarith only [ht, hm]

/-- A zero-free disk of radius `η > 0` converts the shifted inverse-square
mass at `3/2` into an upper bound on the inverse-square mass at the origin. -/
theorem inverseSquareMass_le_of_disk {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {η : ℝ} (hη : 0 < η)
    (hdisk : ∀ ρ : ℂ, χ.completedLFunction ρ = 0 → η ≤ ‖ρ‖) :
    (∑' ρ : ℂ, (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ) ≤
      (1 + (3 / 2 : ℝ) / η) ^ 2 *
        (2 *
          (12 + LogFreeDensity.genusMassShift * (Real.log 4 + 1) + Real.log q +
            LogFreeDensity.genusMassCenter * (Real.log 4 + 1))) := by
  let d (ρ : ℂ) : ℝ := MeromorphicOn.divisor χ.completedLFunction Set.univ ρ
  let a : ℂ := ((3 / 2 : ℝ) : ℂ)
  let B : ℝ := (1 + (3 / 2 : ℝ) / η) ^ 2
  have hs :=
    LogFreeDensity.summable_genusInvSq hq hne hp hinv (s := a)
      (by norm_num only [a, Complex.ofReal_re])
  have hpoint (ρ : ℂ) : d ρ / Complex.normSq ρ ≤ B * (d ρ * ‖(a - ρ)⁻¹‖ ^ 2) := by
    by_cases hd : MeromorphicOn.divisor χ.completedLFunction Set.univ ρ = 0
    · simp only [d, hd, Int.cast_zero, zero_div, zero_mul, mul_zero, le_refl]
    have hz := completed_zero_of_divisor_ne_zero hne hd
    have hr := completedLFunction_zero_re_lt_one hne hz
    have hρ := hη.trans_le (hdisk ρ hz)
    have ha : a - ρ ≠ 0 := by
      intro h
      have he := congrArg Complex.re (sub_eq_zero.mp h)
      simp only [a, Complex.ofReal_re] at he
      linarith only [he, hr]
    have hshift : ‖a - ρ‖ ≤ (1 + (3 / 2 : ℝ) / η) * ‖ρ‖ := by
      have h := norm_sub_le a ρ
      simp only [a, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 3 / 2)] at h
      have hm :=
        mul_le_mul_of_nonneg_left (hdisk ρ hz)
          (div_nonneg (by norm_num only : (0 : ℝ) ≤ 3 / 2) hη.le)
      rw [div_mul_cancel₀ _ hη.ne'] at hm
      nlinarith only [h, hm]
    have hsquare := pow_le_pow_left₀ (norm_nonneg _) hshift 2
    rw [mul_pow] at hsquare
    have hAn : AnalyticOnNhd ℂ χ.completedLFunction Set.univ := fun z _ =>
      (χ.differentiable_completedLFunction hne).analyticAt z
    have hd₀ : 0 ≤ d ρ := by
      dsimp only [d]
      exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hAn ρ
    rw [Complex.normSq_eq_norm_sq, norm_inv, inv_pow, ← div_eq_mul_inv, ← mul_div_assoc,
      div_le_div_iff₀ (pow_pos hρ _) (pow_pos (norm_pos_iff.mpr ha) _)]
    calc
      _ ≤ d ρ * (B * ‖ρ‖ ^ 2) := mul_le_mul_of_nonneg_left hsquare hd₀
      _ = _ := by ring
  exact
    ((summable_invNormSq_unconditional hq hp hne hinv).tsum_le_tsum hpoint (hs.mul_left B)).trans
      (by
        rw [tsum_mul_left]
        exact
          mul_le_mul_of_nonneg_left (completed_genusMass_3_2_bound hq hp hne hinv) (sq_nonneg _))

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
