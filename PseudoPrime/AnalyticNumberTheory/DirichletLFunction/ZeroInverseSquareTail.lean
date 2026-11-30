/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.PoissonMassFiveHalves
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.PoissonZeroSum
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.GammaFactorMultiplicityBridge
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.GammaFactorVerticalGrowth
public import PseudoPrime.AnalyticNumberTheory.GRH.Definition
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Analysis.Meromorphic.Divisor

/-! # Explicit inverse-square tail for Dirichlet zeros -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

/-- If `H > 0` and `|y| > H`, an inverse square is at most `2 / H` times the
Poisson weight at height `H`. Compare positive denominators using `H² ≤ y²`.
This transfers full Poisson mass bounds to high-zero tails. -/
theorem inv_sq_le_poisson {H y : ℝ} (hH : 0 < H) (hy : H < |y|) :
    1 / y ^ 2 ≤ (2 / H) * (H / (H ^ 2 + y ^ 2)) := by
  have hy0 : 0 < y ^ 2 :=
    sq_pos_of_ne_zero
      (by
        intro e
        rw [e, abs_zero] at hy
        linarith only [hH, hy])
  have hden : 0 < H ^ 2 + y ^ 2 := add_pos (sq_pos_of_pos hH) hy0
  have hsq : H ^ 2 ≤ y ^ 2 := by
    have ha := sq_abs y
    have hb := sq_nonneg (|y| - H)
    nlinarith only [ha, hb, hy, hH]
  have he : (2 / H) * (H / (H ^ 2 + y ^ 2)) = 2 / (H ^ 2 + y ^ 2) := by
    rw [div_mul_div_comm, mul_comm H (H ^ 2 + y ^ 2), mul_div_mul_right _ _ (ne_of_gt hH)]
  rw [he, div_le_div_iff₀ hy0 hden]
  nlinarith only [hsq]

/-- Under individual GRH, the divisor-weighted Poisson term at a real parameter is
the same as the expression in the ordinate alone. A nonzero divisor is supported
on the critical line; a zero divisor makes both expressions vanish. This allows
the height-tail comparison without assuming conjugate symmetry of the zeros. -/
theorem poisson_term_eq_ordinate {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hRH : GRH.DirichletRiemannHypothesis χ) (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1)
    (ρ : ℂ) (H : ℝ) :
    (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) *
        (H / Complex.normSq ((((H + 1 / 2 : ℝ) : ℂ)) - ρ)) =
      (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) * (H / (H ^ 2 + ρ.im ^ 2)) := by
  by_cases hd : MeromorphicOn.divisor χ.completedLFunction Set.univ ρ = 0
  · simp only [hd, Int.cast_zero, zero_mul]
  · have hr :=
      completed_zero_re_eq_half_of_RH hRH hp hinv (completed_zero_of_divisor_ne_zero hne hd)
    congr 2
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, hr, zero_sub]
    ring

/-- Under the hypotheses of the inverse-square tail bound, the multiplicity-weighted
high-zero series is summable. Dominate it by the summable full Poisson mass.
This allows kernel-weighted tails and finite-to-infinite zero-sum transfers. -/
theorem summable_completed_invSq_tail {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hRH : GRH.DirichletRiemannHypothesis χ) (hp : χ.IsPrimitive) (hne : χ ≠ 1) {H : ℝ}
    (hH : 2 ≤ H) :
    Summable
      (fun ρ : ℂ ↦
        if H < |ρ.im| then (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / ρ.im ^ 2
        else 0) := by
  have hinv : χ⁻¹ ≠ 1 := inv_ne_one.mpr hne
  have hH0 : 0 < H := by linarith only [hH]
  let D : ℂ → ℝ := fun ρ ↦ (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ)
  let P : ℂ → ℝ := fun ρ ↦ D ρ * (H / Complex.normSq ((((H + 1 / 2 : ℝ) : ℂ)) - ρ))
  let T : ℂ → ℝ := fun ρ ↦ if H < |ρ.im| then D ρ / ρ.im ^ 2 else 0
  have ha : AnalyticOnNhd ℂ χ.completedLFunction Set.univ := fun z _ ↦
    (DirichletCharacter.differentiable_completedLFunction hne).analyticAt z
  have hd (ρ : ℂ) : 0 ≤ D ρ := by
    dsimp only [D]
    exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha ρ
  have hp0 (ρ : ℂ) : 0 ≤ P ρ := by
    exact mul_nonneg (hd ρ) (div_nonneg hH0.le (Complex.normSq_nonneg _))
  have ht0 (ρ : ℂ) : 0 ≤ T ρ := by
    dsimp only [T]
    split_ifs
    · exact div_nonneg (hd ρ) (sq_nonneg ρ.im)
    · exact le_refl 0
  have hcmp (ρ : ℂ) : T ρ ≤ (2 / H) * P ρ := by
    dsimp only [T]
    split_ifs with hρ
    · have hc := inv_sq_le_poisson hH0 hρ
      have hh := mul_le_mul_of_nonneg_left hc (hd ρ)
      dsimp only [P]
      rw [poisson_term_eq_ordinate hRH hp hne hinv ρ H]
      change D ρ / ρ.im ^ 2 ≤ (2 / H) * (D ρ * (H / (H ^ 2 + ρ.im ^ 2)))
      simpa only [div_eq_mul_inv, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm] using hh
    · exact mul_nonneg (div_nonneg (by norm_num only) hH0.le) (hp0 ρ)
  have hs : Summable P := by
    have h :=
      summable_completed_poisson_terms hq hRH hp hne hinv (s := (((H + 1 / 2 : ℝ) : ℂ)))
        (by
          simp only [Complex.ofReal_re]
          linarith only [hH])
    simpa only [Complex.ofReal_re, add_sub_cancel_right] using h
  have ht : Summable T := Summable.of_nonneg_of_le ht0 hcmp (hs.mul_left (2 / H))
  exact ht

/-- For a primitive nonprincipal character satisfying individual GRH and real `H ≥ 2`,
the divisor-weighted sum of `1 / ρ.im²` over completed zeros with `|ρ.im| > H` is
strictly less than `log (q * H) / H`. The divisor retains multiplicity, both signs
of the ordinate are included, and a central zero contributes nothing to the tail.
The proof compares each tail term with the full Poisson mass and uses its explicit bound. -/
theorem completed_zero_invSq_tail_lt {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hRH : GRH.DirichletRiemannHypothesis χ) (hp : χ.IsPrimitive) (hne : χ ≠ 1) {H : ℝ}
    (hH : 2 ≤ H) :
    (∑' ρ : ℂ,
        if H < |ρ.im| then (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / ρ.im ^ 2
        else 0) <
      Real.log ((q : ℝ) * H) / H := by
  have hinv : χ⁻¹ ≠ 1 := inv_ne_one.mpr hne
  have hH0 : 0 < H := by linarith only [hH]
  let D : ℂ → ℝ := fun ρ ↦ (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ)
  let P : ℂ → ℝ := fun ρ ↦ D ρ * (H / Complex.normSq ((((H + 1 / 2 : ℝ) : ℂ)) - ρ))
  let T : ℂ → ℝ := fun ρ ↦ if H < |ρ.im| then D ρ / ρ.im ^ 2 else 0
  have ha : AnalyticOnNhd ℂ χ.completedLFunction Set.univ := fun z _ ↦
    (DirichletCharacter.differentiable_completedLFunction hne).analyticAt z
  have hd (ρ : ℂ) : 0 ≤ D ρ := by
    dsimp only [D]
    exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha ρ
  have hp0 (ρ : ℂ) : 0 ≤ P ρ := by
    exact mul_nonneg (hd ρ) (div_nonneg hH0.le (Complex.normSq_nonneg _))
  have ht0 (ρ : ℂ) : 0 ≤ T ρ := by
    dsimp only [T]
    split_ifs
    · exact div_nonneg (hd ρ) (sq_nonneg ρ.im)
    · exact le_refl 0
  have hcmp (ρ : ℂ) : T ρ ≤ (2 / H) * P ρ := by
    dsimp only [T]
    split_ifs with hρ
    · have hc := inv_sq_le_poisson hH0 hρ
      have hh := mul_le_mul_of_nonneg_left hc (hd ρ)
      dsimp only [P]
      rw [poisson_term_eq_ordinate hRH hp hne hinv ρ H]
      change D ρ / ρ.im ^ 2 ≤ (2 / H) * (D ρ * (H / (H ^ 2 + ρ.im ^ 2)))
      simpa only [div_eq_mul_inv, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm] using hh
    · exact mul_nonneg (div_nonneg (by norm_num only) hH0.le) (hp0 ρ)
  have hs : Summable P := by
    have h :=
      summable_completed_poisson_terms hq hRH hp hne hinv (s := (((H + 1 / 2 : ℝ) : ℂ)))
        (by
          simp only [Complex.ofReal_re]
          linarith only [hH])
    simpa only [Complex.ofReal_re, add_sub_cancel_right] using h
  have ht : Summable T := Summable.of_nonneg_of_le ht0 hcmp (hs.mul_left (2 / H))
  have hsum := Summable.tsum_le_tsum hcmp ht (hs.mul_left (2 / H))
  rw [tsum_mul_left] at hsum
  have hm := completed_poissonMass_lt_log hq hRH hp hne hinv hH
  change (∑' ρ : ℂ, P ρ) < _ at hm
  have hc : 0 < 2 / H := div_pos (by norm_num only) hH0
  have hm' := mul_lt_mul_of_pos_left hm hc
  have he : (2 / H) * (Real.log ((q : ℝ) * H) / 2) = Real.log ((q : ℝ) * H) / H := by ring
  change (∑' ρ : ℂ, T ρ) < _
  rw [← he]
  exact hsum.trans_lt hm'

/-- For a primitive nonprincipal character satisfying individual GRH and `H ≥ 2`,
the inverse-square tail of the nontrivial zeros of the ordinary Dirichlet L-function
is strictly below `log (q * H) / H`. The analytic order counts multiplicity and
the critical-line filter includes both signs of the ordinate. The nonvanishing gamma
factor identifies ordinary and completed multiplicities on the critical line. -/
theorem L_zero_invSq_tail_lt {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hRH : GRH.DirichletRiemannHypothesis χ) (hp : χ.IsPrimitive) (hne : χ ≠ 1) {H : ℝ}
    (hH : 2 ≤ H) :
    (∑' ρ : ℂ,
        if ρ.re = 1 / 2 ∧ H < |ρ.im| then (analyticOrderNatAt χ.LFunction ρ : ℝ) / ρ.im ^ 2
        else 0) <
      Real.log ((q : ℝ) * H) / H := by
  have hinv : χ⁻¹ ≠ 1 := inv_ne_one.mpr hne
  have heq (ρ : ℂ) :
    (if ρ.re = 1 / 2 ∧ H < |ρ.im| then (analyticOrderNatAt χ.LFunction ρ : ℝ) / ρ.im ^ 2 else 0) =
      (if H < |ρ.im| then (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / ρ.im ^ 2
      else 0) := by
    by_cases ht : H < |ρ.im|
    · by_cases hr : ρ.re = 1 / 2
      · have hg :=
          gammaFactor_ne_zero_of_re_pos χ (s := ρ)
            (by
              rw [hr]; norm_num only)
        have hm := zeroMultiplicity_divisor_gamma_ne hne hg
        have hm' :
          (analyticOrderNatAt χ.LFunction ρ : ℝ) =
            (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) := by
          exact_mod_cast hm
        simp only [hr, ht, and_self, ↓reduceIte, hm']
      · have hd : MeromorphicOn.divisor χ.completedLFunction Set.univ ρ = 0 := by
          by_contra hn
          exact
            hr
              (completed_zero_re_eq_half_of_RH hRH hp hinv
                (completed_zero_of_divisor_ne_zero hne hn))
        simp only [hr, ht, false_and, ↓reduceIte, hd, Int.cast_zero, zero_div]
    · simp only [ht, and_false, ↓reduceIte]
  rw [tsum_congr heq]
  exact completed_zero_invSq_tail_lt hq hRH hp hne hH

/-- A kernel bounded by `B / ρ.im²` above height `H ≥ 2` has a completed-zero tail
of norm at most `B * log (q * H) / H`, for `B ≥ 0`. The zeros are counted with
multiplicity. Domination by the inverse-square tail supplies summability and the
triangle inequality. This is the one-character interface for joint zero sums. -/
theorem norm_completed_zero_tail_le {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hRH : GRH.DirichletRiemannHypothesis χ) (hp : χ.IsPrimitive) (hne : χ ≠ 1) {H B : ℝ}
    (hH : 2 ≤ H) (hB : 0 ≤ B) (K : ℂ → ℂ) (hK : ∀ ρ : ℂ, H < |ρ.im| → ‖K ρ‖ ≤ B / ρ.im ^ 2) :
    ‖∑' ρ : ℂ,
          if H < |ρ.im| then (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℂ) * K ρ
          else 0‖ ≤
      B * (Real.log ((q : ℝ) * H) / H) := by
  let D : ℂ → ℝ := fun ρ ↦ (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ)
  let T : ℂ → ℝ := fun ρ ↦ if H < |ρ.im| then D ρ / ρ.im ^ 2 else 0
  let W : ℂ → ℂ := fun ρ ↦
    if H < |ρ.im| then (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℂ) * K ρ else 0
  have ha : AnalyticOnNhd ℂ χ.completedLFunction Set.univ := fun z _ ↦
    (DirichletCharacter.differentiable_completedLFunction hne).analyticAt z
  have hd (ρ : ℂ) : 0 ≤ D ρ := by
    dsimp only [D]
    exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha ρ
  have hcmp (ρ : ℂ) : ‖W ρ‖ ≤ B * T ρ := by
    dsimp only [W, T]
    split_ifs with hρ
    · rw [norm_mul, ← Complex.ofReal_intCast, Complex.norm_of_nonneg (hd ρ)]
      have hk := mul_le_mul_of_nonneg_left (hK ρ hρ) (hd ρ)
      simpa only [D, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hk
    · simp only [norm_zero, mul_zero, le_refl]
  have ht : Summable T := summable_completed_invSq_tail hq hRH hp hne hH
  have hb : Summable (fun ρ ↦ B * T ρ) := ht.mul_left B
  have hw : Summable W := Summable.of_norm_bounded hb hcmp
  have hh := (norm_tsum_le_tsum_norm hw.norm).trans (Summable.tsum_le_tsum hcmp hw.norm hb)
  rw [tsum_mul_left] at hh
  have htbound := completed_zero_invSq_tail_lt hq hRH hp hne hH
  change (∑' ρ : ℂ, T ρ) < _ at htbound
  exact hh.trans (mul_le_mul_of_nonneg_left htbound.le hB)

/-- For a finite family of primitive nonprincipal characters, individual GRH and a
`B i / ρ.im²` bound for each kernel give the sum of the explicit one-character tail
budgets. The moduli and kernels may vary with the index. Apply the finite triangle
inequality and the one-character inverse-square tail estimate term by term.
This is the finite-family interface for joint zero-sum truncation. -/
theorem norm_joint_completed_zero_tail_le {ι : Type*} (S : Finset ι) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (χ : ∀ i, DirichletCharacter ℂ (q i)) (hq : ∀ i ∈ S, 2 ≤ q i)
    (hRH : ∀ i, GRH.DirichletRiemannHypothesis (χ i)) (hp : ∀ i, (χ i).IsPrimitive)
    (hne : ∀ i, χ i ≠ 1) {H : ℝ} (hH : 2 ≤ H) (B : ι → ℝ) (hB : ∀ i ∈ S, 0 ≤ B i) (u : ι → ℝ)
    (K : ι → ℂ → ℂ) (hK : ∀ i ∈ S, ∀ ρ : ℂ, H < |ρ.im| → ‖K i ρ‖ ≤ B i / ρ.im ^ 2) :
    ‖∑ i ∈ S,
          (u i : ℂ) *
            (∑' ρ : ℂ,
              if H < |ρ.im| then
                (MeromorphicOn.divisor (χ i).completedLFunction Set.univ ρ : ℂ) * K i ρ
              else 0)‖ ≤
      ∑ i ∈ S, |u i| * (B i * (Real.log ((q i : ℝ) * H) / H)) := by
  apply (norm_sum_le S _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact
    mul_le_mul_of_nonneg_left
      (norm_completed_zero_tail_le (hq i hi) (hRH i) (hp i) (hne i) hH (hB i hi) (K i) (hK i hi))
      (abs_nonneg (u i))

/-- The Poisson tail also bounds the actual inverse-square norm weight
in the logarithmic interval formula, since `|Im ρ| ≤ ‖ρ‖`. -/
theorem completed_normSq_tail_lt {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hg : GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive) (hne : χ ≠ 1) {H : ℝ}
    (hH : 2 ≤ H) :
    (∑' ρ : ℂ,
        if H < |ρ.im| then
          (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ
        else 0) <
      Real.log ((q : ℝ) * H) / H := by
  have hs := summable_completed_invSq_tail hq (hg q χ hp) hp hne hH
  have hAn : AnalyticOnNhd ℂ χ.completedLFunction Set.univ := fun z _ ↦
    (χ.differentiable_completedLFunction hne).analyticAt z
  let f (ρ : ℂ) :=
    if H < |ρ.im| then
      (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ
    else 0
  have hcmp (ρ : ℂ) :
    f ρ ≤
      if H < |ρ.im| then (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / ρ.im ^ 2
      else 0 := by
    dsimp only [f]
    split
    · rename_i ht
      have hi : 0 < |ρ.im| := (by linarith only [hH] : 0 < H).trans ht
      apply div_le_div_of_nonneg_left
      · exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hAn ρ
      · simpa only [sq_abs] using sq_pos_of_pos hi
      · rw [Complex.normSq_apply]
        nlinarith only [sq_nonneg ρ.re]
    · exact le_rfl
  have hf : Summable f :=
    Summable.of_nonneg_of_le
      (fun ρ ↦
        ite_nonneg
          (div_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hAn ρ)
            (Complex.normSq_nonneg ρ))
          le_rfl)
      hcmp hs
  exact (hf.tsum_le_tsum hcmp hs).trans_lt (completed_zero_invSq_tail_lt hq (hg q χ hp) hp hne hH)

/-- A single dyadic ordinate band contributes at most `5/4 * log(q * H)`
to the inverse-first-power mass under GRH. On the band the inverse norm
is bounded by `5/2` times the Poisson weight at scale `H`. -/
theorem completed_invNorm_dyadic_le {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hg : GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive) (hne : χ ≠ 1) {H : ℝ}
    (hH : 2 ≤ H) :
    (∑' ρ : ℂ,
        if H < |ρ.im| ∧ |ρ.im| ≤ 2 * H then
          ((MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ) * ‖ρ‖
        else 0) ≤
      (5 / 4) * Real.log ((q : ℝ) * H) := by
  have hi := inv_ne_one.mpr hne
  have hH₀ : 0 < H := by linarith only [hH]
  let d (ρ : ℂ) : ℝ := MeromorphicOn.divisor χ.completedLFunction Set.univ ρ
  let p (ρ : ℂ) := d ρ * (H / Complex.normSq (((H + 1 / 2 : ℝ) : ℂ) - ρ))
  let f (ρ : ℂ) := if H < |ρ.im| ∧ |ρ.im| ≤ 2 * H then d ρ / Complex.normSq ρ * ‖ρ‖ else 0
  have hAn : AnalyticOnNhd ℂ χ.completedLFunction Set.univ := fun z _ ↦
    (χ.differentiable_completedLFunction hne).analyticAt z
  have hd (ρ : ℂ) : 0 ≤ d ρ := by
    dsimp only [d]
    exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hAn ρ
  have hcmp (ρ : ℂ) : f ρ ≤ (5 / 2 : ℝ) * p ρ := by
    dsimp only [f, p]
    split
    · rename_i ht
      let t := |ρ.im|
      have ht₀ : 0 < t := hH₀.trans ht.1
      have htn := Complex.abs_im_le_norm ρ
      have hn := ht₀.trans_le htn
      have hratio : 1 / t ≤ (5 / 2 : ℝ) * (H / (H ^ 2 + ρ.im ^ 2)) := by
        rw [← mul_div_assoc,
          div_le_div_iff₀ ht₀ (add_pos_of_pos_of_nonneg (sq_pos_of_pos hH₀) (sq_nonneg _)), one_mul,
          ← sq_abs ρ.im]
        have hprod := mul_nonneg (sub_nonneg.mpr ht.1.le) (sub_nonneg.mpr ht.2)
        have hlin := mul_le_mul_of_nonneg_left ht.2 hH₀.le
        change H ^ 2 + t ^ 2 ≤ _
        change 0 ≤ (t - H) * (2 * H - t) at hprod
        change H * t ≤ H * (2 * H) at hlin
        nlinarith only [hprod, hlin]
      rw [poisson_term_eq_ordinate (hg q χ hp) hp hne hi]
      change d ρ / Complex.normSq ρ * ‖ρ‖ ≤ 5 / 2 * (d ρ * (H / (H ^ 2 + ρ.im ^ 2)))
      rw [Complex.normSq_eq_norm_sq, pow_two, ← div_div, div_mul_cancel₀ _ hn.ne']
      have h :=
        (div_le_div_of_nonneg_left (hd ρ) ht₀ htn).trans
          (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hratio (hd ρ))
      exact h.trans_eq (by ring)
    · exact
        mul_nonneg (by norm_num only)
          (mul_nonneg (hd ρ) (div_nonneg hH₀.le (Complex.normSq_nonneg _)))
  have hs : Summable p := by
    have h :=
      summable_completed_poisson_terms hq (hg q χ hp) hp hne hi (s := (((H + 1 / 2 : ℝ) : ℂ)))
        (by
          simp only [Complex.ofReal_re]
          linarith only [hH])
    simpa only [Complex.ofReal_re, add_sub_cancel_right] using h
  have hf : Summable f :=
    Summable.of_nonneg_of_le
      (fun ρ ↦
        ite_nonneg (mul_nonneg (div_nonneg (hd ρ) (Complex.normSq_nonneg _)) (norm_nonneg _))
          le_rfl)
      hcmp (hs.mul_left (5 / 2))
  have h := hf.tsum_le_tsum hcmp (hs.mul_left (5 / 2))
  rw [tsum_mul_left] at h
  have hP := (completed_poissonMass_lt_log hq (hg q χ hp) hp hne hi hH).le
  exact h.trans ((mul_le_mul_of_nonneg_left hP (by norm_num only)).trans_eq (by ring))

/-- The inverse-first-power mass up to ordinate two is at most
`2 * log(2*q)`. Compare with the Poisson mass at scale two, using the
critical-line real part to handle ordinates near zero. -/
theorem completed_invNorm_low_two_le {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hg : GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive) (hne : χ ≠ 1) :
    (∑' ρ : ℂ,
        if |ρ.im| ≤ 2 then
          ((MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ) * ‖ρ‖
        else 0) ≤
      2 * Real.log ((q : ℝ) * 2) := by
  have hi := inv_ne_one.mpr hne
  let d (ρ : ℂ) : ℝ := MeromorphicOn.divisor χ.completedLFunction Set.univ ρ
  let p (ρ : ℂ) := d ρ * (2 / Complex.normSq (((2 + 1 / 2 : ℝ) : ℂ) - ρ))
  let f (ρ : ℂ) := if |ρ.im| ≤ 2 then d ρ / Complex.normSq ρ * ‖ρ‖ else 0
  have hAn : AnalyticOnNhd ℂ χ.completedLFunction Set.univ := fun z _ ↦
    (χ.differentiable_completedLFunction hne).analyticAt z
  have hd₀ (ρ : ℂ) : 0 ≤ d ρ := by
    dsimp only [d]
    exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hAn ρ
  have hcmp (ρ : ℂ) : f ρ ≤ 4 * p ρ := by
    dsimp only [f, p]
    split
    · rename_i ht
      rw [poisson_term_eq_ordinate (hg q χ hp) hp hne hi]
      change d ρ / Complex.normSq ρ * ‖ρ‖ ≤ 4 * (d ρ * (2 / (2 ^ 2 + ρ.im ^ 2)))
      by_cases hd : MeromorphicOn.divisor χ.completedLFunction Set.univ ρ = 0
      · simp only [d, hd, Int.cast_zero, zero_div, zero_mul, mul_zero, le_rfl]
      have hr :=
        completedLFunction_zero_re_eq_half hg hp hne hi (completed_zero_of_divisor_ne_zero hne hd)
      have hl : (1 / 2 : ℝ) ≤ ‖ρ‖ := by
        have h := Complex.abs_re_le_norm ρ
        rwa [hr, abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 1 / 2)] at h
      have hu : ‖ρ‖ ≤ 5 / 2 := by
        have h := Complex.norm_le_abs_re_add_abs_im ρ
        rw [hr, abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 1 / 2)] at h
        linarith only [h, ht]
      have hpos : 0 < ‖ρ‖ := (by norm_num only : (0 : ℝ) < 1 / 2).trans_le hl
      have hsq : ‖ρ‖ ^ 2 = 1 / 4 + ρ.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hr]
        ring
      have hratio : 1 / ‖ρ‖ ≤ 8 / (2 ^ 2 + ρ.im ^ 2) := by
        rw [div_le_div_iff₀ hpos (by nlinarith only [sq_nonneg ρ.im]), one_mul]
        nlinarith only [hsq,
          mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 15 / 2 - ‖ρ‖ by linarith only [hu])]
      rw [Complex.normSq_eq_norm_sq, pow_two, ← div_div, div_mul_cancel₀ _ hpos.ne']
      have h := mul_le_mul_of_nonneg_left hratio (hd₀ ρ)
      rw [mul_one_div] at h
      exact h.trans_eq (by ring)
    · exact
        mul_nonneg (by norm_num only)
          (mul_nonneg (hd₀ ρ) (div_nonneg (by norm_num only) (Complex.normSq_nonneg _)))
  have hs : Summable p := by
    have h :=
      summable_completed_poisson_terms hq (hg q χ hp) hp hne hi (s := (((2 + 1 / 2 : ℝ) : ℂ)))
        (by norm_num only [Complex.ofReal_re])
    simpa only [Complex.ofReal_re, add_sub_cancel_right] using h
  have hf : Summable f :=
    Summable.of_nonneg_of_le
      (fun ρ ↦
        ite_nonneg (mul_nonneg (div_nonneg (hd₀ ρ) (Complex.normSq_nonneg _)) (norm_nonneg _))
          le_rfl)
      hcmp (hs.mul_left 4)
  have h := hf.tsum_le_tsum hcmp (hs.mul_left 4)
  rw [tsum_mul_left] at h
  have hP := (completed_poissonMass_lt_log hq (hg q χ hp) hp hne hi (H := 2) le_rfl).le
  exact h.trans ((mul_le_mul_of_nonneg_left hP (by norm_num only)).trans_eq (by ring))

/-- The inverse-norm mass up to any nonnegative ordinate cutoff is summable.
On its support the critical-line norm is at most the cutoff plus one half. -/
private theorem summable_invNorm_below {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hg : GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive) (hne : χ ≠ 1) {T : ℝ}
    (hT : 0 ≤ T) :
    Summable
      (fun ρ : ℂ ↦
        if |ρ.im| ≤ T then
          ((MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ) * ‖ρ‖
        else 0) := by
  let w (ρ : ℂ) := (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ
  have hAn : AnalyticOnNhd ℂ χ.completedLFunction Set.univ := fun z _ ↦
    (χ.differentiable_completedLFunction hne).analyticAt z
  have hw (ρ : ℂ) : 0 ≤ w ρ :=
    div_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hAn ρ)
      (Complex.normSq_nonneg _)
  have hs : Summable w := summable_divisor_div_normSq hq hg hp hne (inv_ne_one.mpr hne)
  refine
    Summable.of_nonneg_of_le (fun ρ ↦ ite_nonneg (mul_nonneg (hw ρ) (norm_nonneg _)) le_rfl) ?_
      (hs.mul_right (1 / 2 + T))
  intro ρ
  split
  · rename_i ht
    by_cases hd : MeromorphicOn.divisor χ.completedLFunction Set.univ ρ = 0
    · simp only [w, hd, Int.cast_zero, zero_div, zero_mul, le_rfl]
    have hr :=
      completedLFunction_zero_re_eq_half hg hp hne (inv_ne_one.mpr hne)
        (completed_zero_of_divisor_ne_zero hne hd)
    apply mul_le_mul_of_nonneg_left _ (hw ρ)
    exact
      (Complex.norm_le_abs_re_add_abs_im _).trans
        (by
          rw [hr, abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 1 / 2)]
          exact add_le_add_right ht _)
  · exact mul_nonneg (hw ρ) (add_nonneg (by norm_num only) hT)

/-- Add all dyadic bands above two. The bound keeps the arithmetic sum of
logarithmic heights, with the central band counted exactly once. -/
theorem completed_invNorm_le_dyadic_sum {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hg : GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive) (hne : χ ≠ 1) (n : ℕ) :
    (∑' ρ : ℂ,
        if |ρ.im| ≤ 2 * (2 : ℝ) ^ n then
          ((MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ) * ‖ρ‖
        else 0) ≤
      2 * Real.log ((q : ℝ) * 2) +
        (5 / 4 : ℝ) * ((n : ℝ) * Real.log ((q : ℝ) * 2) + Real.log 2 * n * ((n : ℝ) - 1) / 2) := by
  induction n with
  | zero =>
    simpa only [pow_zero, mul_one, Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero] using
      completed_invNorm_low_two_le hq hg hp hne
  | succ n ih =>
    let H : ℝ := 2 * (2 : ℝ) ^ n
    let u (ρ : ℂ) :=
      ((MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / Complex.normSq ρ) * ‖ρ‖
    let f (ρ : ℂ) := if |ρ.im| ≤ H then u ρ else 0
    let g (ρ : ℂ) := if |ρ.im| ≤ 2 * H then u ρ else 0
    let v (ρ : ℂ) := if H < |ρ.im| ∧ |ρ.im| ≤ 2 * H then u ρ else 0
    have hH : 2 ≤ H :=
      le_mul_of_one_le_right (by norm_num only) (one_le_pow₀ (by norm_num only : (1 : ℝ) ≤ 2))
    have hH₂ : H ≤ 2 * H := by linarith only [hH]
    have hv (ρ : ℂ) : g ρ - f ρ = v ρ := by
      dsimp only [g, f, v]
      by_cases ha : |ρ.im| ≤ H
      · rw [ite_eq_left ha, ite_eq_left (ha.trans hH₂),
          ite_eq_right (fun h ↦ (not_lt_of_ge ha) h.1), sub_self]
      · by_cases hb : |ρ.im| ≤ 2 * H
        · rw [ite_eq_right ha, ite_eq_left hb, ite_eq_left ⟨lt_of_not_ge ha, hb⟩, sub_zero]
        · rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right (fun h ↦ hb h.2), sub_zero]
    have hs : Summable f := summable_invNorm_below hq hg hp hne (by linarith only [hH])
    have ht : Summable g := summable_invNorm_below hq hg hp hne (by linarith only [hH])
    have hband := completed_invNorm_dyadic_le hq hg hp hne hH
    change (∑' ρ : ℂ, v ρ) ≤ _ at hband
    simp only [← hv, ht.tsum_sub hs] at hband
    have hscale : (2 : ℝ) * 2 ^ (n + 1) = 2 * H := by
      rw [pow_succ]; dsimp only [H]; ring
    rw [hscale]
    change (∑' ρ : ℂ, g ρ) ≤ _
    change (∑' ρ : ℂ, f ρ) ≤ _ at ih
    have hq₀ : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
    have hlog : Real.log ((q : ℝ) * H) = Real.log ((q : ℝ) * 2) + n * Real.log 2 := by
      dsimp only [H]
      rw [← mul_assoc,
        Real.log_mul (mul_pos hq₀ (by norm_num only)).ne'
          (pow_pos (by norm_num only : (0 : ℝ) < 2) _).ne',
        Real.log_pow]
    rw [hlog] at hband
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith only [ih, hband]

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
