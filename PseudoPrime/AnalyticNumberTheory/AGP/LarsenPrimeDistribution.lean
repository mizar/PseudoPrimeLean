/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.LarsenDistribution
public import PseudoPrime.AnalyticNumberTheory.AGP.ProgressionPrimeAbel

/-! # Unweighted prime counts in Larsen's progression distribution -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- For each fixed natural `n`, bound the total prime-count error by `C*X/(log X)^n`
for all sufficiently large `X`. The moduli are at most `X^(2/5)` outside the multiples
of the exception set, with one reduced residue and subinterval of `[2,X]` per modulus.
Use the logarithmic integral on each interval as its main term. -/
public theorem larsen_prime_interval_distribution (n : ℕ) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ᶠ X : ℕ in Filter.atTop,
          let T := larsenPageCutoff (X : ℝ)
          let E :=
            DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight T T
              (1 - (1 / 65536 : ℝ) / Real.log T)
          ∀ {Q : ℕ} (S : Finset ℕ),
            (Q : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) →
              (∀ q ∈ S, 0 < q ∧ q ≤ Q ∧ ∀ e ∈ E, ¬e ∣ q) →
              ∀ (u v : ℕ → ℝ) (a : ℕ → ℕ),
                (∀ q ∈ S, 2 ≤ u q ∧ u q ≤ v q ∧ v q ≤ X ∧ (a q).Coprime q) →
                  (∑ q ∈ S,
                      |(primeCountInProgression ⌊v q⌋₊ q (a q) : ℝ) -
                          (primeCountInProgression ⌊u q⌋₊ q (a q) : ℝ) -
                          (∫ t in u q..v q, (Real.log t)⁻¹) / (q.totient : ℝ)|) ≤
                    C * (X : ℝ) / Real.log X ^ n := by
  obtain ⟨C, hC, hθ⟩ := larsen_theta_distribution_log_power n
  refine
    ⟨6 * C, mul_nonneg (by norm_num only) hC, (hθ.and (Filter.eventually_ge_atTop (2 : ℕ))).mono ?_⟩
  intro X ⟨hθX, hX⟩ T E Q S hQ hS u v a h
  have hB : 0 ≤ C * (X : ℝ) / Real.log X ^ n :=
    div_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (pow_nonneg (Real.log_natCast_nonneg _) _)
  refine
    (prime_interval_mean_le (by exact_mod_cast hX) hB u v _
          (fun q t ↦ thetaInProgressionReal t q (a q) - t / (q.totient : ℝ))
          (fun q hq ↦ ⟨(h q hq).1, (h q hq).2.1, (h q hq).2.2.1⟩)
          (fun q ↦ kernel_error_integrable le_rfl (by exact_mod_cast hX) q (a q))
          (fun q hq ↦ prime_count_interval_error_eq (h q hq).1 (h q hq).2.1 q (a q))
          (fun y hy ↦
            hθX S hQ hS y a
              (fun q hq ↦
                ⟨⟨(by norm_num only : (1 : ℝ) ≤ 2).trans (hy q hq).1, (hy q hq).2⟩,
                  (h q hq).2.2.2⟩))).trans_eq
      ?_
  ring

/-- For one positive-slope affine form, average the prime-count errors over
parameter moduli `d` with `A*d ≤ Q ≤ X^(2/5)` and one admissible residue per modulus.
The affine image lies in `[2,X]` and its ambient moduli avoid the exception set.
The errors from the logarithmic-integral main terms sum to `C*X/(log X)^n` for
any fixed natural `n` and sufficiently large `X`. -/
public theorem larsen_affine_prime_distribution (n : ℕ) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ᶠ X : ℕ in Filter.atTop,
          let T := larsenPageCutoff (X : ℝ)
          let E :=
            DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight T T
              (1 - (1 / 65536 : ℝ) / Real.log T)
          ∀ {A B L U Q : ℕ} (D : Finset ℕ),
            0 < A →
              L ≤ U →
              2 ≤ A * L + B →
              A * U + B ≤ X →
              (Q : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) →
              (∀ d ∈ D, 0 < d ∧ A * d ≤ Q ∧ ∀ e ∈ E, ¬e ∣ A * d) →
              ∀ r : ℕ → ℕ,
                (∀ d ∈ D, (A * r d + B).Coprime (A * d)) →
                  (∑ d ∈ D,
                      |(((Finset.Ioc L U).filter
                                (fun t ↦ (A * t + B).Prime ∧ t % d = r d % d)).card :
                            ℝ) -
                          (∫ t in (A * L + B : ℕ)..(A * U + B : ℕ), (Real.log t)⁻¹) /
                            ((A * d).totient : ℝ)|) ≤
                    C * (X : ℝ) / Real.log X ^ n := by
  obtain ⟨C, hC, h⟩ := larsen_prime_interval_distribution n
  refine ⟨C, hC, h.mono ?_⟩
  intro X hX T E A B L U Q D hA hLU hL hU hQ hD r hr
  let S := D.image (fun d ↦ A * d)
  let a (q : ℕ) := A * r (q / A) + B
  have hS (q : ℕ) (hq : q ∈ S) : 0 < q ∧ q ≤ Q ∧ ∀ e ∈ E, ¬e ∣ q := by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨Nat.mul_pos hA (hD d hd).1, (hD d hd).2⟩
  have ha (q : ℕ) (hq : q ∈ S) : (a q).Coprime q := by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
    dsimp only [a]
    rw [Nat.mul_div_cancel_left _ hA]
    exact hr d hd
  have hθ :=
    hX S hQ hS (fun _ ↦ (A * L + B : ℕ)) (fun _ ↦ (A * U + B : ℕ)) a
      (fun q hq ↦
        ⟨by exact_mod_cast hL, Nat.cast_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_left A hLU) B),
          Nat.cast_le.mpr hU, ha q hq⟩)
  dsimp only [S] at hθ
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hA h)] at hθ
  simp only [Nat.floor_natCast, a, Nat.mul_div_cancel_left _ hA] at hθ
  refine (le_of_eq (Finset.sum_congr rfl fun d _ ↦ ?_)).trans hθ
  rw [affine_prime_interval_count_eq hA hLU]

/-- Bound the total interval count error relative to the actual prime counts
divided by the totients. Keep the exponential nonprincipal saving and the Euler-factor
and prime-power corrections at the ambient modulus cap. The intervals and reduced
residues may vary by modulus. -/
public theorem larsen_prime_interval_relative_mean :
    ∀ᶠ X : ℕ in Filter.atTop,
      let T := larsenPageCutoff (X : ℝ)
      let E :=
        DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight T T
          (1 - (1 / 65536 : ℝ) / Real.log T)
      ∀ {Q : ℕ} (S : Finset ℕ),
        (Q : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) →
          (∀ q ∈ S, 0 < q ∧ q ≤ Q ∧ ∀ e ∈ E, ¬e ∣ q) →
          ∀ (u v : ℕ → ℝ) (a : ℕ → ℕ),
            (∀ q ∈ S, 2 ≤ u q ∧ u q ≤ v q ∧ v q ≤ X ∧ (a q).Coprime q) →
              (∑ q ∈ S,
                  |(primeCountInProgression ⌊v q⌋₊ q (a q) : ℝ) -
                      (primeCountInProgression ⌊u q⌋₊ q (a q) : ℝ) -
                      ((primeCountInProgression ⌊v q⌋₊ 1 0 : ℝ) -
                          (primeCountInProgression ⌊u q⌋₊ 1 0 : ℝ)) /
                        (q.totient : ℝ)|) ≤
                6 *
                  ((Q : ℝ) ^ 2 * Real.log X + 36 * (Q : ℝ) * Real.sqrt X +
                    4 * (1 + Real.log Q) *
                      ((X : ℝ) * Real.exp (-(1 / 4194304 : ℝ) * Real.sqrt (Real.log X)))) := by
  refine (larsen_theta_relative_mean.and (Filter.eventually_ge_atTop (2 : ℕ))).mono ?_
  intro X ⟨hθ, hX⟩ T E Q S hQ hS u v a h
  have hreal : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hB :
    0 ≤
      (Q : ℝ) ^ 2 * Real.log X + 36 * (Q : ℝ) * Real.sqrt X +
        4 * (1 + Real.log Q) * ((X : ℝ) * Real.exp (-(1 / 4194304 : ℝ) * Real.sqrt (Real.log X))) :=
    add_nonneg
      (add_nonneg (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)))
      (mul_nonneg
        (mul_nonneg (by norm_num only) (add_nonneg zero_le_one (Real.log_natCast_nonneg _)))
        (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le))
  refine
    prime_interval_mean_le hreal hB u v _
      (fun q t ↦ thetaInProgressionReal t q (a q) - thetaInProgressionReal t 1 0 / (q.totient : ℝ))
      (fun q hq ↦ ⟨(h q hq).1, (h q hq).2.1, (h q hq).2.2.1⟩) ?_
      (fun q hq ↦ prime_count_relative_error_eq (h q hq).1 (h q hq).2.1 q (a q)) ?_
  · intro q
    simp only [mul_sub, ← mul_div_assoc]
    exact
      (theta_kernel_integrable le_rfl hreal q (a q)).sub
        ((theta_kernel_integrable le_rfl hreal 1 0).div_const _)
  · exact fun y hy ↦
      hθ S hQ hS y a
        (fun q hq ↦
          ⟨⟨(by norm_num only : (1 : ℝ) ≤ 2).trans (hy q hq).1, (hy q hq).2⟩, (h q hq).2.2.2⟩)

/-- Average the relative errors of prime values of a positive-slope affine form.
Reindex the parameter moduli `d` by `A*d`. The reference is the actual prime count
between the affine endpoints divided by the totient of the ambient modulus.
The exceptions and the exponential nonprincipal rate are preserved. -/
public theorem larsen_affine_prime_relative_mean :
    ∀ᶠ X : ℕ in Filter.atTop,
      let T := larsenPageCutoff (X : ℝ)
      let E :=
        DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight T T
          (1 - (1 / 65536 : ℝ) / Real.log T)
      ∀ {A B L U Q : ℕ} (D : Finset ℕ),
        0 < A →
          L ≤ U →
          2 ≤ A * L + B →
          A * U + B ≤ X →
          (Q : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) →
          (∀ d ∈ D, 0 < d ∧ A * d ≤ Q ∧ ∀ e ∈ E, ¬e ∣ A * d) →
          ∀ r : ℕ → ℕ,
            (∀ d ∈ D, (A * r d + B).Coprime (A * d)) →
              (∑ d ∈ D,
                  |(((Finset.Ioc L U).filter (fun t ↦ (A * t + B).Prime ∧ t % d = r d % d)).card :
                        ℝ) -
                      ((primeCountInProgression (A * U + B) 1 0 : ℝ) -
                          (primeCountInProgression (A * L + B) 1 0 : ℝ)) /
                        ((A * d).totient : ℝ)|) ≤
                6 *
                  ((Q : ℝ) ^ 2 * Real.log X + 36 * (Q : ℝ) * Real.sqrt X +
                    4 * (1 + Real.log Q) *
                      ((X : ℝ) * Real.exp (-(1 / 4194304 : ℝ) * Real.sqrt (Real.log X)))) := by
  refine larsen_prime_interval_relative_mean.mono ?_
  intro X hX T E A B L U Q D hA hLU hL hU hQ hD r hr
  let S := D.image (fun d ↦ A * d)
  let a (q : ℕ) := A * r (q / A) + B
  have hS (q : ℕ) (hq : q ∈ S) : 0 < q ∧ q ≤ Q ∧ ∀ e ∈ E, ¬e ∣ q := by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨Nat.mul_pos hA (hD d hd).1, (hD d hd).2⟩
  have ha (q : ℕ) (hq : q ∈ S) : (a q).Coprime q := by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
    dsimp only [a]
    rw [Nat.mul_div_cancel_left _ hA]
    exact hr d hd
  have hθ :=
    hX S hQ hS (fun _ ↦ (A * L + B : ℕ)) (fun _ ↦ (A * U + B : ℕ)) a
      (fun q hq ↦
        ⟨by exact_mod_cast hL, Nat.cast_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_left A hLU) B),
          Nat.cast_le.mpr hU, ha q hq⟩)
  dsimp only [S] at hθ
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hA h)] at hθ
  simp only [Nat.floor_natCast, a, Nat.mul_div_cancel_left _ hA] at hθ
  refine (le_of_eq (Finset.sum_congr rfl fun d _ ↦ ?_)).trans hθ
  rw [affine_prime_interval_count_eq hA hLU]

end PseudoPrime.AnalyticNumberTheory.AGP
