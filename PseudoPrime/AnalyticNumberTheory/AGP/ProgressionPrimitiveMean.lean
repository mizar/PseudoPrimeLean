/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.ProgressionTheta
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.CharacterLogIntegral
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.LargeSieve
import PseudoPrime.AnalyticNumberTheory.Arithmetic.LogWeightedDifferences
import PseudoPrime.AnalyticNumberTheory.Arithmetic.CharacterProgressionSums
import PseudoPrime.AnalyticNumberTheory.Arithmetic.PrimitiveCharacterLabels

/-! # Transfer primitive character means to progression errors -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- On a reduced residue class, orthogonality bounds the progression error by
the full character mean. Subtract the main term in the principal character and
apply the triangle inequality before dividing by the totient. -/
private theorem psi_error_character_mean {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) (y m : ℝ)
    [DecidableEq (DirichletCharacter ℂ q)] :
    |psiInProgression y q a - m / (q.totient : ℝ)| ≤
      (∑ χ : DirichletCharacter ℂ q,
          ‖Arithmetic.characterMangoldtSum y χ - (if χ = 1 then (m : ℂ) else 0)‖) /
        q.totient := by
  let : NeZero q := ⟨hq.ne'⟩
  let u := ZMod.unitOfCoprime a ha
  let w (χ : DirichletCharacter ℂ q) : ℂ := χ (↑(u⁻¹) : ZMod q)
  have hfilter :
    (Finset.Ioc 0 ⌊y⌋₊).filter (fun n : ℕ ↦ (u : ZMod q) = (n : ZMod q)) =
      (Finset.Ioc 0 ⌊y⌋₊).filter (fun n ↦ n % q = a % q) := by
    ext n
    simp only [u, Finset.mem_filter, ZMod.coe_unitOfCoprime, ZMod.natCast_eq_natCast_iff']
    exact and_congr_right (fun _ ↦ eq_comm)
  have hsum :
    (∑ χ, w χ * Arithmetic.characterMangoldtSum y χ) =
      (q.totient : ℂ) * (psiInProgression y q a : ℂ) := by
    have hs :=
      Arithmetic.sum_character_weighted_eq_progression u (Finset.Ioc 0 ⌊y⌋₊)
        (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ))
    rw [hfilter] at hs
    simpa only [w, Arithmetic.characterMangoldtSum, psiInProgression, Complex.ofReal_sum] using hs
  have hmain : (∑ χ, w χ * (if χ = 1 then (m : ℂ) else 0)) = (m : ℂ) := by
    rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ q)]
    · simp only [w, MulChar.one_apply (Units.isUnit (u⁻¹)), one_mul, ite_true]
    · exact fun χ _ hχ ↦ by rw [ite_eq_right hχ, mul_zero]
    · exact fun hn ↦ (hn (Finset.mem_univ _)).elim
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have heq :
    (q.totient : ℂ) * (psiInProgression y q a : ℂ) - (m : ℂ) =
      ((q.totient : ℝ) * (psiInProgression y q a - m / (q.totient : ℝ)) : ℝ) := by
    rw [mul_sub, mul_comm (q.totient : ℝ) (m / (q.totient : ℝ)), div_mul_cancel₀ _ hφ.ne']
    push_cast only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hn :
    ‖(q.totient : ℂ) * (psiInProgression y q a : ℂ) - (m : ℂ)‖ =
      |psiInProgression y q a - m / (q.totient : ℝ)| * (q.totient : ℝ) := by
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hφ, mul_comm]
  apply (le_div_iff₀ hφ).mpr
  conv_lhs => rw [← hn, ← hsum, ← hmain, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ ↦ ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)

/-- Assign every nonprincipal character its primitive label at a divisor of the ambient level.
The labels are injective, and a nonprincipal character has conductor greater than one. -/
private theorem primitive_nonprincipal_sum_le {q : ℕ} (hq : 0 < q) (y : ℝ)
    [DecidableEq (DirichletCharacter ℂ q)] :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        ‖Arithmetic.characterMangoldtSum y χ.primitiveCharacter‖ ≤
      ∑ d ∈ q.divisors.erase 1,
        ∑ χ ∈ DirichletLFunction.LogFreeDensity.primitiveCharacters d,
          ‖Arithmetic.characterMangoldtSum y χ‖ := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  let S := (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1
  let L := (q.divisors.erase 1).sigma DirichletLFunction.LogFreeDensity.primitiveCharacters
  have hsub : S.image Arithmetic.primitiveCharacterLabel ⊆ L := by
    intro p hp
    obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hp
    have hc := (Finset.mem_erase.mp hχ).1
    refine
      Finset.mem_sigma.mpr
        ⟨Finset.mem_erase.mpr ⟨?_, Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, hq.ne'⟩⟩, ?_⟩
    · exact fun h ↦ hc (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, χ.primitiveCharacter_isPrimitive⟩
  let F (p : Σ d : ℕ, DirichletCharacter ℂ d) := ‖Arithmetic.characterMangoldtSum y p.2‖
  rw [Finset.sum_sigma']
  calc
    _ = ∑ p ∈ S.image Arithmetic.primitiveCharacterLabel, F p :=
      (Finset.sum_image (Arithmetic.primitiveCharacterLabel_injective q).injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ norm_nonneg _)

/-- Center the character expansion at a real reference value before dividing by the totient. -/
private theorem psi_error_primitive_mean_at {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) {y : ℝ}
    (hy : 1 ≤ y) (m : ℝ) :
    |psiInProgression y q a - m / (q.totient : ℝ)| ≤
      (‖Arithmetic.characterMangoldtSum y (1 : DirichletCharacter ℂ 1) - (m : ℂ)‖ +
            ∑ d ∈ q.divisors.erase 1,
              ∑ χ ∈ DirichletLFunction.LogFreeDensity.primitiveCharacters d,
                ‖Arithmetic.characterMangoldtSum y χ‖) /
          (q.totient : ℝ) +
        (q.primeFactors.card : ℝ) * Real.log y := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  let E := (q.primeFactors.card : ℝ) * Real.log y
  let S := (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1
  let F (χ : DirichletCharacter ℂ q) :=
    ‖Arithmetic.characterMangoldtSum y χ.primitiveCharacter - (if χ = 1 then (m : ℂ) else 0)‖
  have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hpoint (χ : DirichletCharacter ℂ q) :
    ‖Arithmetic.characterMangoldtSum y χ - (if χ = 1 then (m : ℂ) else 0)‖ ≤ F χ + E :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (Arithmetic.norm_characterMangoldt_sub_primitive hq.ne' χ hy) le_rfl |>.trans_eq
        (add_comm _ _))
  have hf :
    (∑ χ, F χ) ≤
      ‖Arithmetic.characterMangoldtSum y (1 : DirichletCharacter ℂ 1) - (m : ℂ)‖ +
        ∑ d ∈ q.divisors.erase 1,
          ∑ χ ∈ DirichletLFunction.LogFreeDensity.primitiveCharacters d,
            ‖Arithmetic.characterMangoldtSum y χ‖ := by
    have hS : (∑ χ ∈ S, F χ) = ∑ χ ∈ S, ‖Arithmetic.characterMangoldtSum y χ.primitiveCharacter‖ :=
      Finset.sum_congr rfl fun χ hχ ↦ by
        dsimp only [F]
        rw [ite_eq_right (Finset.mem_erase.mp hχ).1, sub_zero]
    rw [← Finset.sum_erase_add Finset.univ F (Finset.mem_univ 1), add_comm]
    change F 1 + (∑ χ ∈ S, F χ) ≤ _
    rw [hS]
    have hmain :
      F 1 = ‖Arithmetic.characterMangoldtSum y (1 : DirichletCharacter ℂ 1) - (m : ℂ)‖ := by
      simp only [F, DirichletCharacter.primitiveCharacter_one, ite_true]
      exact
        congrArg
          (fun d : ℕ ↦ ‖Arithmetic.characterMangoldtSum y (1 : DirichletCharacter ℂ d) - (m : ℂ)‖)
          (DirichletCharacter.conductor_one (n := q))
    rw [hmain]
    exact add_le_add_right (primitive_nonprincipal_sum_le hq y) _
  refine
    (psi_error_character_mean hq ha y m).trans
      ((div_le_div_of_nonneg_right (Finset.sum_le_sum fun χ _ ↦ hpoint χ) hφ.le).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ←
    Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q,
    add_div, mul_div_cancel_left₀ E hφ.ne']
  exact add_le_add (div_le_div_of_nonneg_right hf hφ.le) le_rfl

/-- Bound the unsmoothed Mangoldt error in a reduced residue class at `y ≥ 1`.
The principal error and the sum over primitive characters at nontrivial divisors
are divided by the ambient totient. The missing Euler factors contribute at most
the number of distinct prime factors of the level times `log y`. -/
public theorem psi_error_le_primitive_divisor_mean {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) {y : ℝ}
    (hy : 1 ≤ y) :
    |psiInProgression y q a - y / (q.totient : ℝ)| ≤
      (‖Arithmetic.characterMangoldtSum y (1 : DirichletCharacter ℂ 1) - (y : ℂ)‖ +
            ∑ d ∈ q.divisors.erase 1,
              ∑ χ ∈ DirichletLFunction.LogFreeDensity.primitiveCharacters d,
                ‖Arithmetic.characterMangoldtSum y χ‖) /
          (q.totient : ℝ) +
        (q.primeFactors.card : ℝ) * Real.log y :=
  psi_error_primitive_mean_at hq ha hy y

/-- At level one every integer has character value one, so the principal
Mangoldt sum equals the ordinary Chebyshev sum. -/
public theorem mangoldt_one_level_one (y : ℝ) :
    Arithmetic.characterMangoldtSum y (1 : DirichletCharacter ℂ 1) = (Chebyshev.psi y : ℂ) := by
  rw [Arithmetic.characterMangoldtSum, Arithmetic.psi_eq_positive_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n _
  have hn : (n : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [hn, map_one, mul_one]

/-- Center the progression Mangoldt sum at the ordinary Chebyshev sum divided by
the ambient totient. The principal term cancels and the remaining error is bounded
by the primitive nonprincipal divisor mean and the missing Euler factors. -/
public theorem psi_error_relative_le {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) {y : ℝ}
    (hy : 1 ≤ y) :
    |psiInProgression y q a - Chebyshev.psi y / (q.totient : ℝ)| ≤
      (∑ d ∈ q.divisors.erase 1,
            ∑ χ ∈ DirichletLFunction.LogFreeDensity.primitiveCharacters d,
              ‖Arithmetic.characterMangoldtSum y χ‖) /
          (q.totient : ℝ) +
        (q.primeFactors.card : ℝ) * Real.log y := by
  simpa only [mangoldt_one_level_one, sub_self, norm_zero, zero_add] using
    psi_error_primitive_mean_at hq ha hy (Chebyshev.psi y)

end PseudoPrime.AnalyticNumberTheory.AGP
