/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.ScalarThetaBudget

/-! # Unconditional theta supply above a polynomial height scale -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- A polynomial time bound of exponent eight times the cutoff exponent puts the cutoff
below the eighth root of time and above the height parameter. -/
theorem polynomial_cutoff_le_eighth_root {R x : ℝ} (hR : 1 ≤ R) {b : ℕ} (hb : 1 ≤ b)
    (hx : R ^ (8 * b) ≤ x) : R ≤ R ^ b ∧ R ^ b ≤ x ^ (1 / 8 : ℝ) := by
  have hp := Real.rpow_le_rpow_of_exponent_le hR (by exact_mod_cast hb : (1 : ℝ) ≤ (b : ℝ))
  rw [Real.rpow_one, Real.rpow_natCast] at hp
  refine ⟨hp, ?_⟩
  have hnonneg : 0 ≤ R := zero_le_one.trans hR
  have hr := Real.rpow_le_rpow (pow_nonneg hnonneg (8 * b)) hx (by norm_num only : (0 : ℝ) ≤ 1 / 8)
  have he : (R ^ (8 * b)) ^ (1 / 8 : ℝ) = R ^ b := by
    rw [← Real.rpow_natCast R (8 * b), ← Real.rpow_natCast R b, ← Real.rpow_mul hnonneg]
    congr 1
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring
  exact he ▸ hr

/-- For time at least four, its eighth root is below four fifths of time. Compare with
the square root and use its defining square identity. -/
theorem eighth_root_le_four_fifths {x : ℝ} (hx : 4 ≤ x) : x ^ (1 / 8 : ℝ) ≤ 4 * x / 5 := by
  have hxone : 1 ≤ x := by linarith only [hx]
  have hxp : 0 ≤ x := by linarith only [hx]
  have hp := Real.rpow_le_rpow_of_exponent_le hxone (by norm_num only : (1 / 8 : ℝ) ≤ 1 / 2)
  rw [← Real.sqrt_eq_rpow] at hp
  have hs := Real.sq_sqrt hxp
  have hspos := Real.sqrt_nonneg x
  have hstwo : 2 ≤ Real.sqrt x := by nlinarith only [hs, hspos, hx]
  have hm := mul_nonneg hspos (sub_nonneg.mpr hstwo)
  nlinarith only [hp, hs, hm]

/-- The progression theta lower bound for moduli at most the square root of
the height, outside exceptional conductors, at a polynomial time scale. -/
abbrev PolynomialThetaSupply (b : ℕ) (R₀ X : ℝ) : Prop :=
  ∀ H : ℕ,
    3 ≤ H →
      R₀ ≤ ((H + 1 : ℕ) : ℝ) →
      ∀ q a : ℕ,
        ∀ [NeZero q],
          Nat.Coprime a q →
            q ≤ H + 1 →
            (q : ℝ) ≤ Real.sqrt ((H + 1 : ℕ) : ℝ) →
            (∀
              e ∈
                DirichletLFunction.LogFreeDensity.exceptionalExceptFour (H + 1)
                  (1 - 1 / Real.log ((H + 1 : ℕ) : ℝ)),
              ¬e ∣ q) →
            ∀ x : ℝ,
              X ≤ x →
                ((H + 1 : ℕ) : ℝ) ^ (8 * b) ≤ x →
                x / (2 * (q.totient : ℝ)) ≤ thetaInProgressionReal x q a

/-- Convert uniform half-scale control at the stated tolerance into progression
theta supply. From time `2^64`, both the principal lower bound and the
scalar error budget hold at the required eighth-root cutoff. -/
theorem polynomialTheta_of_uniformHalf {b : ℕ} {R₀ : ℝ} (hb : 1 ≤ b) (hR₀ : 4 ≤ R₀)
    (hhalf :
      DirichletLFunction.LogFreeDensity.UniformHalfScaleBudget (Real.log (5 / 4) / 512) b R₀) :
    PolynomialThetaSupply b R₀ ((2 : ℝ) ^ 64) := by
  classical
  intro H hH hR q a inst ha hq hsqrt havoid x hx hpow
  have hx4 : 4 ≤ x := (by norm_num only : (4 : ℝ) ≤ 2 ^ 64).trans hx
  have hxprincipal : 50000 ≤ x := (by norm_num only : (50000 : ℝ) ≤ 2 ^ 64).trans hx
  have hε : 0 ≤ Real.log (5 / 4) / 512 :=
    div_nonneg (Real.log_nonneg (by norm_num only)) (by norm_num only)
  have hRone : (1 : ℝ) ≤ ((H + 1 : ℕ) : ℝ) := by linarith only [hR₀.trans hR]
  have hp := polynomial_cutoff_le_eighth_root hRone hb hpow
  have hqsmall : (q : ℝ) ≤ x ^ (1 / 8 : ℝ) := (Nat.cast_le.mpr hq).trans (hp.1.trans hp.2)
  apply
    theta_at_of_halfScale q a ha _ (((H + 1 : ℕ) : ℝ) ^ b) x hε (one_le_pow₀ hRone) hxprincipal
      (hp.2.trans (eighth_root_le_four_fifths hx4))
  · intro t ht
    apply hhalf H hH hR q hq hsqrt _ _ havoid t ht
    exact fun _ hχ ↦ (Finset.mem_erase.mp hχ).1
  · exact scalar_theta_budget_at q _ x hx (one_le_pow₀ hRone) hqsmall hp.2

/-- An absolute polynomial exponent and thresholds give unconditional progression theta
supply for levels below the square root of the height and avoiding its exceptional conductors.
All thresholds precede the modulus and residue; no scalar error budget remains as an input.
The proof joins the actual family half-scale estimate with uniform scalar error absorption. -/
theorem exists_uniform_polynomial_theta_supply :
    ∃ b : ℕ, 1 ≤ b ∧ ∃ R₀ X : ℝ, 4 ≤ R₀ ∧ 4 ≤ X ∧ PolynomialThetaSupply b R₀ X := by
  have hε : 0 < Real.log (5 / 4) / 512 :=
    div_pos (Real.log_pos (by norm_num only)) (by norm_num only)
  obtain ⟨b, hb, R₀, hR₀, hhalf⟩ :=
    DirichletLFunction.LogFreeDensity.exists_uniformHalf (Real.log (5 / 4) / 512) hε
  exact
    ⟨b, hb, R₀, (2 : ℝ) ^ 64, hR₀, by norm_num only, polynomialTheta_of_uniformHalf hb hR₀ hhalf⟩

end PseudoPrime.AnalyticNumberTheory.AGP
