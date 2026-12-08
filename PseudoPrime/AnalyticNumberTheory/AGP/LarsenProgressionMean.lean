/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.LarsenConductorMean
public import PseudoPrime.AnalyticNumberTheory.AGP.ProgressionPrimitiveMean
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ReciprocalTotientMean
import PseudoPrime.AnalyticNumberTheory.Arithmetic.CharacterFamilyCardinality

/-! # The Mangoldt progression mean with Larsen's conductor exception -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- The contribution of primitive characters at divisors of `q` greater than one
to the progression error at `y`, with the totient of the ambient modulus. -/
@[expose] public noncomputable def primitiveDivisorError (q : ℕ) (y : ℝ) : ℝ :=
  (∑ d ∈ q.divisors.erase 1, ∑ χ ∈ DirichletLFunction.LogFreeDensity.primitiveCharacters d,
    ‖Arithmetic.characterMangoldtSum y χ‖) / (q.totient : ℝ)

/-- For each primitive character choose a common endpoint from `[1,X]` that
maximizes the norm among the given endpoints at ambient multiples of its conductor. -/
private theorem exists_endpoint_majorant {S : Finset ℕ} {X : ℝ}
    (hX : 1 ≤ X) (y : ℕ → ℝ) (hy : ∀ q ∈ S, 1 ≤ y q ∧ y q ≤ X)
    (d : ℕ) (χ : DirichletCharacter ℂ d) :
    ∃ z : ℝ, (1 ≤ z ∧ z ≤ X) ∧
      ∀ q ∈ S, d ∣ q → ‖Arithmetic.characterMangoldtSum (y q) χ‖ ≤
        ‖Arithmetic.characterMangoldtSum z χ‖ := by
  let F := S.filter (fun q ↦ d ∣ q)
  by_cases hF : F.Nonempty
  · obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image F
      (fun q ↦ ‖Arithmetic.characterMangoldtSum (y q) χ‖) hF
    exact ⟨y q, hy q (Finset.mem_filter.mp hq).1,
      fun r hr hd ↦ hmax r (Finset.mem_filter.mpr ⟨hr, hd⟩)⟩
  · exact ⟨1, ⟨le_rfl, hX⟩, fun q hq hd ↦
      (hF ⟨q, Finset.mem_filter.mpr ⟨hq, hd⟩⟩).elim⟩

/-- Bound the nonprincipal contribution summed over ambient moduli up to `X^(2/5)`.
Each allowed modulus can have its own endpoint in `[1,X]`. Choose one maximizing
endpoint per primitive character and sum first over conductors. The reciprocal
totient mass of the ambient multiples costs at most `4 * (1 + log Q)`. -/
public theorem larsen_divisor_mean :
    ∀ᶠ X : ℕ in Filter.atTop,
      let T := larsenPageCutoff (X : ℝ)
      let E := DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight T T
        (1 - (1 / 65536 : ℝ) / Real.log T)
      ∀ {Q : ℕ} (S : Finset ℕ),
        (Q : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) →
        (∀ q ∈ S, 0 < q ∧ q ≤ Q ∧ ∀ e ∈ E, ¬e ∣ q) →
        ∀ y : ℕ → ℝ, (∀ q ∈ S, 1 ≤ y q ∧ y q ≤ X) →
          (∑ q ∈ S, primitiveDivisorError q (y q)) ≤
            4 * (1 + Real.log Q) * ((X : ℝ) * Real.exp (-(1 / 4194304 : ℝ) *
              Real.sqrt (Real.log X))) := by
  refine (larsen_primitive_conductor_mean.and (Filter.eventually_ge_atTop (1 : ℕ))).mono ?_
  intro X ⟨hL, hX⟩ T E Q S hQ hS y hy
  classical
  let D := (Finset.Icc 2 Q).filter (fun d ↦ ∃ q ∈ S, d ∣ q)
  let P := DirichletLFunction.LogFreeDensity.primitiveCharacters
  choose z hz using exists_endpoint_majorant (Nat.one_le_cast.mpr hX) y hy
  let F d := ∑ χ ∈ P d, ‖Arithmetic.characterMangoldtSum (z d χ) χ‖
  have hD (d : ℕ) (hd : d ∈ D) : 1 < d ∧ d ≤ Q ∧ ∀ e ∈ E, ¬e ∣ d := by
    obtain ⟨hdI, q, hq, hdq⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd₂, hdQ⟩ := Finset.mem_Icc.mp hdI
    exact ⟨hd₂, hdQ, fun e he h ↦ (hS q hq).2.2 e he (h.trans hdq)⟩
  have hχ (d : ℕ) (hd : d ∈ D) (χ : DirichletCharacter ℂ d) (hm : χ ∈ P d) :
      χ.IsPrimitive ∧ χ ≠ 1 := by
    have hp : χ.IsPrimitive := (Finset.mem_filter.mp hm).2
    have hd₁ := (hD d hd).1
    let : NeZero d := ⟨hd₁.pos.ne'⟩
    refine ⟨hp, fun he ↦ hd₁.ne' ?_⟩
    exact ((DirichletCharacter.isPrimitive_def _).mp hp).symm.trans
      (he ▸ DirichletCharacter.conductor_one)
  have hmean := hL D P hQ hD hχ z (fun d _ χ _ ↦ (hz d χ).1)
  have hdiv (q : ℕ) (hq : q ∈ S) : q.divisors.erase 1 = D.filter (fun d ↦ d ∣ q) := by
    ext d
    simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc, D]
    constructor
    · intro ⟨hd₁, hdq, _⟩
      have hp := Nat.pos_of_dvd_of_pos hdq (hS q hq).1
      exact ⟨⟨⟨Nat.lt_of_le_of_ne hp (Ne.symm hd₁), (Nat.le_of_dvd (hS q hq).1 hdq).trans
        (hS q hq).2.1⟩, q, hq, hdq⟩, hdq⟩
    · intro ⟨⟨⟨hd₂, _⟩, _⟩, hdq⟩
      exact ⟨(Nat.lt_of_succ_le hd₂).ne', hdq, (hS q hq).1.ne'⟩
  have hw (d : ℕ) (hd : d ∈ D) :
      (∑ q ∈ S.filter (fun q ↦ d ∣ q), 1 / (q.totient : ℝ)) ≤
        4 * (1 + Real.log Q) / (d.totient : ℝ) := by
    refine le_trans ?_ (Arithmetic.inv_totient_multiples_le (hD d hd).1.pos)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg _))
    intro q hq
    obtain ⟨hqS, hdq⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hS q hqS).1, (hS q hqS).2.1⟩, hdq⟩
  calc
    _ ≤ ∑ q ∈ S, ∑ d ∈ D.filter (fun d ↦ d ∣ q), F d / (q.totient : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      rw [primitiveDivisorError, hdiv q hq, ← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum fun d hd ↦
        Finset.sum_le_sum fun χ _ ↦ (hz d χ).2 q hq (Finset.mem_filter.mp hd).2
    _ = ∑ d ∈ D, F d * ∑ q ∈ S.filter (fun q ↦ d ∣ q), 1 / (q.totient : ℝ) := by
      simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero, mul_one_div]
      exact Finset.sum_comm
    _ ≤ ∑ d ∈ D, 4 * (1 + Real.log Q) * (F d / (d.totient : ℝ)) := by
      refine Finset.sum_le_sum fun d hd ↦ (mul_le_mul_of_nonneg_left (hw d hd)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hmean
        (mul_nonneg (by norm_num only) (add_nonneg zero_le_one (Real.log_natCast_nonneg _)))

/-- Bound the sum of the missing Euler-factor corrections by `Q^2 * log X`.
There are at most `Q` levels and each level has at most `Q` distinct prime factors. -/
private theorem euler_correction_mean_le {S : Finset ℕ} {Q X : ℕ}
    (hS : ∀ q ∈ S, 0 < q ∧ q ≤ Q) (y : ℕ → ℝ)
    (hy : ∀ q ∈ S, 1 ≤ y q ∧ y q ≤ X) :
    (∑ q ∈ S, (q.primeFactors.card : ℝ) * Real.log (y q)) ≤
      (Q : ℝ) ^ 2 * Real.log X := by
  have hc : S.card ≤ Q := by
    have hcard : (Finset.Icc 1 Q).card = Q := by
      simpa only [Nat.add_sub_cancel] using Nat.card_Icc 1 Q
    rw [← hcard]
    exact Finset.card_le_card fun q hq ↦ Finset.mem_Icc.mpr (hS q hq)
  calc
    _ ≤ ∑ q ∈ S, (Q : ℝ) * Real.log X := by
      apply Finset.sum_le_sum
      intro q hq
      exact mul_le_mul
        (Nat.cast_le.mpr ((Arithmetic.card_primeFactors_le_level (hS q hq).1.ne').trans
          (hS q hq).2))
        (Real.log_le_log (zero_lt_one.trans_le (hy q hq).1) (hy q hq).2)
        (Real.log_nonneg (hy q hq).1) (Nat.cast_nonneg _)
    _ = (S.card : ℝ) * ((Q : ℝ) * Real.log X) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))).trans_eq (by ring)

/-- Sum the unsmoothed Mangoldt errors at independently selected reduced residue
classes and endpoints up to `X`. Exclude multiples of any Landau–Page exceptional
conductor and take the ambient cap at most `X^(2/5)`. The bound retains the principal
error explicitly and controls the nonprincipal and missing Euler-factor contributions. -/
public theorem larsen_progression_mean :
    ∀ᶠ X : ℕ in Filter.atTop,
      let T := larsenPageCutoff (X : ℝ)
      let E := DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight T T
        (1 - (1 / 65536 : ℝ) / Real.log T)
      ∀ {Q : ℕ} (S : Finset ℕ),
        (Q : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) →
        (∀ q ∈ S, 0 < q ∧ q ≤ Q ∧ ∀ e ∈ E, ¬e ∣ q) →
        ∀ (y : ℕ → ℝ) (a : ℕ → ℕ),
          (∀ q ∈ S, (1 ≤ y q ∧ y q ≤ X) ∧ (a q).Coprime q) →
          (∑ q ∈ S, |psiInProgression (y q) q (a q) - y q / (q.totient : ℝ)|) ≤
            (∑ q ∈ S, ‖Arithmetic.characterMangoldtSum (y q)
              (1 : DirichletCharacter ℂ 1) - (y q : ℂ)‖ / (q.totient : ℝ)) +
            (Q : ℝ) ^ 2 * Real.log X +
            4 * (1 + Real.log Q) * ((X : ℝ) * Real.exp (-(1 / 4194304 : ℝ) *
              Real.sqrt (Real.log X))) := by
  refine larsen_divisor_mean.mono ?_
  intro X h T E Q S hQ hS y a hy
  let G q := ‖Arithmetic.characterMangoldtSum (y q) (1 : DirichletCharacter ℂ 1) -
    (y q : ℂ)‖ / (q.totient : ℝ)
  let B q := (q.primeFactors.card : ℝ) * Real.log (y q)
  calc
    _ ≤ ∑ q ∈ S, ((G q + primitiveDivisorError q (y q)) + B q) := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      simpa only [G, primitiveDivisorError, B, add_div] using
        psi_error_le_primitive_divisor_mean (hS q hq).1 (hy q hq).2 (hy q hq).1.1
    _ = ((∑ q ∈ S, G q) + ∑ q ∈ S, B q) + ∑ q ∈ S, primitiveDivisorError q (y q) := by
      simp only [Finset.sum_add_distrib]
      ring
    _ ≤ _ := add_le_add (add_le_add_right
      (euler_correction_mean_le (fun q hq ↦ ⟨(hS q hq).1, (hS q hq).2.1⟩) y
        (fun q hq ↦ (hy q hq).1)) _) (h S hQ hS y (fun q hq ↦ (hy q hq).1))

end PseudoPrime.AnalyticNumberTheory.AGP
