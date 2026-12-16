/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.ExponentialMeanSquareSchur
public import PseudoPrime.AnalyticNumberTheory.General.PoissonZeroMass

/-!
# Mean squares of actual multiplicity-weighted zero sums

The reflected logarithmic derivative controls every Gram row and hence the energy
of finite height prefixes. Neither RH nor pair correlation is required for the
general entire-completion statements.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.General

/-- A nonnegative multiplicity times the Gram kernel is at most nine times its
Poisson profile with denominator nine. This matches the existing zero-mass theorem. -/
theorem multiplicity_gram_le_poisson {m : ℝ} (hm : 0 ≤ m) (x : ℝ) :
    m * PseudoPrime.Analysis.ExponentialMeanSquare.gramKernel x ≤ 9 * (m / (9 + x ^ 2)) := by
  have h :=
    mul_le_mul_of_nonneg_left (PseudoPrime.Analysis.ExponentialMeanSquare.gramKernel_le_poisson x)
      hm
  convert h using 1
  ring

/-- For an entire order-one completion with conjugate functional equation, right
half-plane nonvanishing, and nonzero value at zero, every finite multiplicity-weighted
Gram row is at most nine times the real logarithmic derivative at 3+iT.
Compare with the summable actual Poisson zero mass; no zero-spacing hypothesis is used. -/
theorem finite_zero_gram_row_le {F : ℂ → ℂ} {ε : ℂ} (hε : ε ≠ 0)
    (hfe : ∀ z, F z = ε * star (F (1 - star z))) (hright : ∀ s, 1 < s.re → F s ≠ 0)
    (hF : Differentiable ℂ F) (h0 : F 0 ≠ 0) (horder : HasOrderAtMostOne F) (S : Finset ℂ) (T : ℝ) :
    ∑ ρ ∈ S,
        (analyticOrderNatAt F ρ : ℝ) *
          PseudoPrime.Analysis.ExponentialMeanSquare.gramKernel (T - ρ.im) ≤
      9 * (logDeriv F (((3 : ℝ) : ℂ) + T * Complex.I)).re := by
  have hp := poissonZeroMass_bound_of_orderAtMostOne hε hfe hright hF h0 horder T
  have hs :=
    Summable.sum_le_tsum S
      (fun ρ hρ ↦
        div_nonneg (Nat.cast_nonneg (analyticOrderNatAt F ρ))
          (by nlinarith only [sq_nonneg (T - ρ.im)] : 0 ≤ 9 + (T - ρ.im) ^ 2))
      hp.1
  have hc :=
    Finset.sum_le_sum (s := S)
      (fun ρ hρ ↦
        multiplicity_gram_le_poisson (Nat.cast_nonneg (analyticOrderNatAt F ρ)) (T - ρ.im))
  rw [← Finset.mul_sum] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (hs.trans hp.2) (by norm_num only))

/-- The sum of both reflected resolvents dominates four fifths of the
Gram kernel at every zero in the closed strip. The horizontal distances
to the two lines sum to five and are each at least two. -/
theorem gram_le_reflected_pair {T : ℝ} {ρ : ℂ} (hlo : 0 ≤ ρ.re) (hhi : ρ.re ≤ 1) :
    (4 / 5 : ℝ) * PseudoPrime.Analysis.ExponentialMeanSquare.gramKernel (T - ρ.im) ≤
      stripResolventPair T ρ := by
  let x := (T - ρ.im) ^ 2
  have hx : 0 ≤ x := sq_nonneg _
  have hden : 0 < 4 + x := add_pos_of_pos_of_nonneg (by norm_num only) hx
  have hfrac (a : ℝ) (ha : 2 ≤ a) : (1 / a) * (4 / (4 + x)) ≤ a / (a ^ 2 + x) := by
    rw [show 1 / a * (4 / (4 + x)) = 4 / (a * (4 + x))
        by
        simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
        ring]
    have ha0 := zero_lt_two.trans_le ha
    rw [div_le_div_iff₀ (mul_pos ha0 hden) (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha0) hx)]
    nlinarith only [mul_nonneg (show 0 ≤ a ^ 2 - 4 by nlinarith only [ha]) hx]
  have ha : 0 < 3 - ρ.re := by linarith only [hhi]
  have hb : 0 < 2 + ρ.re := by linarith only [hlo]
  have hrec : (4 / 5 : ℝ) ≤ 1 / (3 - ρ.re) + 1 / (2 + ρ.re) := by
    rw [div_add_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by norm_num only) (mul_pos ha hb)]
    nlinarith only [sq_nonneg (ρ.re - 1 / 2)]
  have ht := mul_le_mul_of_nonneg_right hrec (div_nonneg (by norm_num only : (0 : ℝ) ≤ 4) hden.le)
  have h :=
    add_le_add (hfrac (3 - ρ.re) (by linarith only [hhi]))
      (hfrac (2 + ρ.re) (by linarith only [hlo]))
  rw [add_mul] at ht
  rw [stripResolventPair, Complex.sub_re, resolvent_re, resolvent_re]
  change _ ≤ (3 - ρ.re) / ((3 - ρ.re) ^ 2 + x) - (-2 - ρ.re) / ((-2 - ρ.re) ^ 2 + x)
  rw [show -2 - ρ.re = -(2 + ρ.re) by ring, neg_sq, neg_div, sub_neg_eq_add]
  exact ht.trans h

/-- Summing the two-sided comparison gives a Gram row bound with
coefficient five halves against the reflected logarithmic derivative. -/
theorem finite_zero_gram_row_le_sharp {F : ℂ → ℂ} {ε : ℂ} (hε : ε ≠ 0)
    (hfe : ∀ z, F z = ε * star (F (1 - star z))) (hright : ∀ s, 1 < s.re → F s ≠ 0)
    (hF : Differentiable ℂ F) (h0 : F 0 ≠ 0) (horder : HasOrderAtMostOne F) (S : Finset ℂ) (T : ℝ) :
    ∑ ρ ∈ S,
        (analyticOrderNatAt F ρ : ℝ) *
          PseudoPrime.Analysis.ExponentialMeanSquare.gramKernel (T - ρ.im) ≤
      (5 / 2) * (logDeriv F (((3 : ℝ) : ℂ) + T * Complex.I)).re := by
  obtain ⟨C, hC, hg⟩ :=
    exists_exp_bound_of_orderAtMostOne hF.continuous horder (r := 3 / 2) (by norm_num only)
  have hs : F (((3 : ℝ) : ℂ) + T * Complex.I) ≠ 0 := by
    apply hright
    norm_num only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero]
  have hpoint (ρ : ℂ) :
    (4 / 5 : ℝ) *
        ((analyticOrderNatAt F ρ : ℝ) *
          PseudoPrime.Analysis.ExponentialMeanSquare.gramKernel (T - ρ.im)) ≤
      (analyticOrderNatAt F ρ : ℝ) * stripResolventPair T ρ := by
    by_cases hz : F ρ = 0
    · obtain ⟨hl, hu⟩ := zero_re_mem_Icc_of_functionalEquation hε hfe hright hz
      rw [mul_comm (4 / 5 : ℝ), mul_assoc, mul_comm _ (4 / 5 : ℝ)]
      exact mul_le_mul_of_nonneg_left (gram_le_reflected_pair hl hu) (Nat.cast_nonneg _)
    · have ho : analyticOrderNatAt F ρ = 0 := by
        rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hz), ENat.toNat_zero]
      simp only [ho, Nat.cast_zero, zero_mul, mul_zero, le_refl]
  have hsum := Finset.sum_le_sum (s := S) (fun ρ _ ↦ hpoint ρ)
  rw [← Finset.mul_sum] at hsum
  have hmass := summable_stripResolventPair hF h0 hC (by norm_num only) (by norm_num only) hg T
  have hn (ρ : ℂ) :=
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt F ρ))
      (PseudoPrime.Analysis.ExponentialMeanSquare.gramKernel_nonneg (T - ρ.im))
  have hle :=
    hsum.trans
      (hmass.sum_le_tsum S (fun ρ _ ↦ (mul_nonneg (by norm_num only) (hn ρ)).trans (hpoint ρ)))
  rw [tsum_stripResolventPair_eq hε hfe hF h0 hC (by norm_num only) (by norm_num only) hg T
      hs] at hle
  linarith only [hle]

/-- If every zero of the completion lies on the critical line, the
width-two Gram mass at height `T` is exactly twice the real logarithmic
derivative at `5/2 + iT`. Both reflected resolvents have horizontal distance two. -/
theorem critical_gram_mass_eq_logDeriv {F : ℂ → ℂ} {ε : ℂ} (hε : ε ≠ 0)
    (hfe : ∀ z, F z = ε * star (F (1 - star z))) (hright : ∀ s, 1 < s.re → F s ≠ 0)
    (hF : Differentiable ℂ F) (h0 : F 0 ≠ 0) (horder : HasOrderAtMostOne F)
    (hcrit : ∀ ρ, F ρ = 0 → ρ.re = 1 / 2) (T : ℝ) :
    let g := fun ρ : ℂ ↦
      (analyticOrderNatAt F ρ : ℝ) *
        PseudoPrime.Analysis.ExponentialMeanSquare.gramKernel (T - ρ.im)
    Summable g ∧ (∑' ρ, g ρ) = 2 * (logDeriv F (((5 / 2 : ℝ) : ℂ) + T * Complex.I)).re := by
  intro g
  let s : ℂ := ((5 / 2 : ℝ) : ℂ) + T * Complex.I
  have hs : F s ≠ 0 := by
    apply hright
    norm_num only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero]
  have ht : F (1 - star s) ≠ 0 := (zero_iff_reflected_zero hε hfe _).not.mp hs
  have href : 1 - star s = ((-3 / 2 : ℝ) : ℂ) + T * Complex.I := by
    apply Complex.ext
    · norm_num only [s, Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, sub_zero, add_zero]
    · simp only [s, Complex.sub_im, Complex.one_im, Complex.star_def, Complex.conj_im,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
        Complex.I_im, mul_one, mul_zero, add_zero, zero_add, sub_neg_eq_add]
  obtain ⟨C, hC, hg⟩ :=
    exists_exp_bound_of_orderAtMostOne hF.continuous horder (r := 3 / 2) (by norm_num only)
  have h₁ := summable_genusTerms_of_entireGrowth hF h0 hC (by norm_num only) (by norm_num only) hg s
  have h₂ :=
    summable_genusTerms_of_entireGrowth hF h0 hC (by norm_num only) (by norm_num only) hg
      (1 - star s)
  let f := fun ρ : ℂ ↦ (analyticOrderNatAt F ρ : ℂ) * (1 / (s - ρ) - 1 / (1 - star s - ρ))
  have hf : Summable f :=
    (h₁.sub h₂).congr
      (fun ρ ↦ by
        dsimp only [f]; ring)
  have heq (ρ : ℂ) : (f ρ).re = g ρ := by
    simp only [f, g, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    by_cases hz : F ρ = 0
    · congr 1
      rw [href, Complex.sub_re, show s = _ from rfl, resolvent_re, resolvent_re, hcrit ρ hz]
      norm_num only [PseudoPrime.Analysis.ExponentialMeanSquare.gramKernel]
      ring
    · have ho : analyticOrderNatAt F ρ = 0 := by
        rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hz), ENat.toNat_zero]
      simp only [ho, Nat.cast_zero, zero_mul]
  refine ⟨(Complex.reCLM.summable hf).congr heq, ?_⟩
  exact
    (tsum_congr heq).symm.trans
      (two_re_logDeriv_eq_reflectedResolventSum hε hfe hF h0 hC (by norm_num only)
          (by norm_num only) hg hs ht).symm

/-- A uniform upper bound R for the actual reflected logarithmic derivative at the
finite zero heights gives energy at most 9R times the multiplicity-weighted coefficient
l2 mass. Supply the actual Gram rows to Schur, without assuming an energy estimate. -/
theorem finite_zero_energy_le {F : ℂ → ℂ} {ε : ℂ} (hε : ε ≠ 0)
    (hfe : ∀ z, F z = ε * star (F (1 - star z))) (hright : ∀ s, 1 < s.re → F s ≠ 0)
    (hF : Differentiable ℂ F) (h0 : F 0 ≠ 0) (horder : HasOrderAtMostOne F) (S : Finset ℂ)
    (a : ℂ → ℂ) {R : ℝ} (hR : ∀ ρ ∈ S, (logDeriv F (((3 : ℝ) : ℂ) + ρ.im * Complex.I)).re ≤ R) :
    PseudoPrime.Analysis.ExponentialMeanSquare.energy
        (PseudoPrime.Analysis.ExponentialMeanSquare.exponentialSum S Complex.im
          (fun ρ ↦ ((analyticOrderNatAt F ρ : ℝ) : ℂ) * a ρ)) ≤
      (9 * R) * ∑ ρ ∈ S, (analyticOrderNatAt F ρ : ℝ) * ‖a ρ‖ ^ 2 := by
  apply
    PseudoPrime.Analysis.ExponentialMeanSquare.energy_le_weighted_rows S Complex.im
      (fun ρ ↦ (analyticOrderNatAt F ρ : ℝ)) a (fun ρ hρ ↦ Nat.cast_nonneg _)
  intro ρ hρ
  exact
    (finite_zero_gram_row_le hε hfe hright hF h0 horder S ρ.im).trans
      (mul_le_mul_of_nonneg_left (hR ρ hρ) (by norm_num only))

/-- The two-sided reflected row estimate gives an energy coefficient of
five halves times the uniform logarithmic derivative bound. -/
theorem finite_zero_energy_le_sharp {F : ℂ → ℂ} {ε : ℂ} (hε : ε ≠ 0)
    (hfe : ∀ z, F z = ε * star (F (1 - star z))) (hright : ∀ s, 1 < s.re → F s ≠ 0)
    (hF : Differentiable ℂ F) (h0 : F 0 ≠ 0) (horder : HasOrderAtMostOne F) (S : Finset ℂ)
    (a : ℂ → ℂ) {R : ℝ} (hR : ∀ ρ ∈ S, (logDeriv F (((3 : ℝ) : ℂ) + ρ.im * Complex.I)).re ≤ R) :
    PseudoPrime.Analysis.ExponentialMeanSquare.energy
        (PseudoPrime.Analysis.ExponentialMeanSquare.exponentialSum S Complex.im
          (fun ρ ↦ ((analyticOrderNatAt F ρ : ℝ) : ℂ) * a ρ)) ≤
      ((5 / 2) * R) * ∑ ρ ∈ S, (analyticOrderNatAt F ρ : ℝ) * ‖a ρ‖ ^ 2 := by
  apply
    PseudoPrime.Analysis.ExponentialMeanSquare.energy_le_weighted_rows S Complex.im
      (fun ρ ↦ (analyticOrderNatAt F ρ : ℝ)) a (fun ρ hρ ↦ Nat.cast_nonneg _)
  intro ρ hρ
  exact
    (finite_zero_gram_row_le_sharp hε hfe hright hF h0 horder S ρ.im).trans
      (mul_le_mul_of_nonneg_left (hR ρ hρ) (by norm_num only))

/-- The same logarithmic-derivative bound controls every actual finite height prefix.
The coefficient cutoff is handled by the proved Schur prefix theorem, rather than
an unjustified monotonicity assertion for zero-sum energies. -/
theorem finite_zero_prefix_energy_le {F : ℂ → ℂ} {ε : ℂ} (hε : ε ≠ 0)
    (hfe : ∀ z, F z = ε * star (F (1 - star z))) (hright : ∀ s, 1 < s.re → F s ≠ 0)
    (hF : Differentiable ℂ F) (h0 : F 0 ≠ 0) (horder : HasOrderAtMostOne F) (S : Finset ℂ)
    (a : ℂ → ℂ) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ ρ ∈ S, (logDeriv F (((3 : ℝ) : ℂ) + ρ.im * Complex.I)).re ≤ R) (t : ℝ) :
    PseudoPrime.Analysis.ExponentialMeanSquare.energy
        (PseudoPrime.Analysis.ExponentialMeanSquare.exponentialSum S Complex.im
          (PseudoPrime.Analysis.ExponentialMeanSquare.heightCoefficients Complex.im
            (fun ρ ↦ ((analyticOrderNatAt F ρ : ℝ) : ℂ) * a ρ) t)) ≤
      (9 * R) * ∑ ρ ∈ S, (analyticOrderNatAt F ρ : ℝ) * ‖a ρ‖ ^ 2 := by
  apply
    PseudoPrime.Analysis.ExponentialMeanSquare.energy_prefix_le_weighted_rows S Complex.im
      (fun ρ ↦ (analyticOrderNatAt F ρ : ℝ)) a (mul_nonneg (by norm_num only) hR0)
      (fun ρ hρ ↦ Nat.cast_nonneg _)
  intro ρ hρ
  exact
    (finite_zero_gram_row_le hε hfe hright hF h0 horder S ρ.im).trans
      (mul_le_mul_of_nonneg_left (hR ρ hρ) (by norm_num only))

/-- The two-sided row bound controls each actual height prefix with
coefficient five halves times the uniform logarithmic derivative bound. -/
theorem finite_zero_prefix_energy_le_sharp {F : ℂ → ℂ} {ε : ℂ} (hε : ε ≠ 0)
    (hfe : ∀ z, F z = ε * star (F (1 - star z))) (hright : ∀ s, 1 < s.re → F s ≠ 0)
    (hF : Differentiable ℂ F) (h0 : F 0 ≠ 0) (horder : HasOrderAtMostOne F) (S : Finset ℂ)
    (a : ℂ → ℂ) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ ρ ∈ S, (logDeriv F (((3 : ℝ) : ℂ) + ρ.im * Complex.I)).re ≤ R) (t : ℝ) :
    PseudoPrime.Analysis.ExponentialMeanSquare.energy
        (PseudoPrime.Analysis.ExponentialMeanSquare.exponentialSum S Complex.im
          (PseudoPrime.Analysis.ExponentialMeanSquare.heightCoefficients Complex.im
            (fun ρ ↦ ((analyticOrderNatAt F ρ : ℝ) : ℂ) * a ρ) t)) ≤
      ((5 / 2) * R) * ∑ ρ ∈ S, (analyticOrderNatAt F ρ : ℝ) * ‖a ρ‖ ^ 2 := by
  apply
    PseudoPrime.Analysis.ExponentialMeanSquare.energy_prefix_le_weighted_rows S Complex.im
      (fun ρ ↦ (analyticOrderNatAt F ρ : ℝ)) a (mul_nonneg (by norm_num only) hR0)
      (fun ρ hρ ↦ Nat.cast_nonneg _)
  intro ρ hρ
  exact
    (finite_zero_gram_row_le_sharp hε hfe hright hF h0 horder S ρ.im).trans
      (mul_le_mul_of_nonneg_left (hR ρ hρ) (by norm_num only))

/-- On the critical line a uniform bound for the logarithmic derivative
at `5/2 + i Im ρ` bounds every finite height prefix with coefficient twice
that bound. The finite Gram row is bounded by its nonnegative complete sum. -/
theorem critical_zero_prefix_energy_le {F : ℂ → ℂ} {ε : ℂ} (hε : ε ≠ 0)
    (hfe : ∀ z, F z = ε * star (F (1 - star z))) (hright : ∀ s, 1 < s.re → F s ≠ 0)
    (hF : Differentiable ℂ F) (h0 : F 0 ≠ 0) (horder : HasOrderAtMostOne F)
    (hcrit : ∀ ρ, F ρ = 0 → ρ.re = 1 / 2) (S : Finset ℂ) (a : ℂ → ℂ) {R : ℝ} (hR₀ : 0 ≤ R)
    (hR : ∀ ρ ∈ S, (logDeriv F (((5 / 2 : ℝ) : ℂ) + ρ.im * Complex.I)).re ≤ R) (t : ℝ) :
    PseudoPrime.Analysis.ExponentialMeanSquare.energy
        (PseudoPrime.Analysis.ExponentialMeanSquare.exponentialSum S Complex.im
          (PseudoPrime.Analysis.ExponentialMeanSquare.heightCoefficients Complex.im
            (fun ρ ↦ ((analyticOrderNatAt F ρ : ℝ) : ℂ) * a ρ) t)) ≤
      (2 * R) * ∑ ρ ∈ S, (analyticOrderNatAt F ρ : ℝ) * ‖a ρ‖ ^ 2 := by
  apply
    PseudoPrime.Analysis.ExponentialMeanSquare.energy_prefix_le_weighted_rows S Complex.im
      (fun ρ ↦ (analyticOrderNatAt F ρ : ℝ)) a (mul_nonneg zero_le_two hR₀)
      (fun _ _ ↦ Nat.cast_nonneg _)
  intro ρ hρ
  obtain ⟨hs, he⟩ := critical_gram_mass_eq_logDeriv hε hfe hright hF h0 horder hcrit ρ.im
  have hsum :=
    hs.sum_le_tsum S
      (fun z _ ↦
        mul_nonneg (Nat.cast_nonneg _)
          (PseudoPrime.Analysis.ExponentialMeanSquare.gramKernel_nonneg (ρ.im - z.im)))
  exact hsum.trans (he.le.trans (mul_le_mul_of_nonneg_left (hR ρ hρ) zero_le_two))

/-- The same actual reflected rows supply the Abel block point bound for zero-height
prefixes, with no independent prefix-energy or derivative-energy assumptions. -/
theorem finite_zero_block_point_le {F : ℂ → ℂ} {ε : ℂ} (hε : ε ≠ 0)
    (hfe : ∀ z, F z = ε * star (F (1 - star z))) (hright : ∀ s, 1 < s.re → F s ≠ 0)
    (hF : Differentiable ℂ F) (h0 : F 0 ≠ 0) (horder : HasOrderAtMostOne F) (S : Finset ℂ)
    (a : ℂ → ℂ) {U T R : ℝ} (hU : 0 ≤ U) (hUT : U ≤ T) (hR0 : 0 ≤ R)
    (hR : ∀ ρ ∈ S, (logDeriv F (((3 : ℝ) : ℂ) + ρ.im * Complex.I)).re ≤ R) :
    ‖PseudoPrime.Analysis.ExponentialMeanSquare.exponentialSum S Complex.im
              (PseudoPrime.Analysis.ExponentialMeanSquare.heightCoefficients Complex.im
                (fun ρ ↦ ((analyticOrderNatAt F ρ : ℝ) : ℂ) * a ρ) T)
              0 -
            PseudoPrime.Analysis.ExponentialMeanSquare.exponentialSum S Complex.im
              (PseudoPrime.Analysis.ExponentialMeanSquare.heightCoefficients Complex.im
                (fun ρ ↦ ((analyticOrderNatAt F ρ : ℝ) : ℂ) * a ρ) U)
              0‖ ^
        2 ≤
      4 * (1 + 2 * T - U) * ((9 * R) * ∑ ρ ∈ S, (analyticOrderNatAt F ρ : ℝ) * ‖a ρ‖ ^ 2) := by
  apply
    PseudoPrime.Analysis.ExponentialMeanSquare.block_point_le_weighted_rows S Complex.im
      (fun ρ ↦ (analyticOrderNatAt F ρ : ℝ)) a hU hUT (mul_nonneg (by norm_num only) hR0)
      (fun ρ hρ ↦ Nat.cast_nonneg _)
  intro ρ hρ
  exact
    (finite_zero_gram_row_le hε hfe hright hF h0 horder S ρ.im).trans
      (mul_le_mul_of_nonneg_left (hR ρ hρ) (by norm_num only))

end PseudoPrime.AnalyticNumberTheory.General
