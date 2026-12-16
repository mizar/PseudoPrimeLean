/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletL.HalfScaleBudgetUniformMajorant

/-! # Uniform absorption above polynomial scales -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletL

/-- The logarithmic height weight tends to zero. This separates height decay from time decay. -/
theorem tendsto_height_log_div_sqrt :
    Filter.Tendsto (fun R : ℝ ↦ (Real.log 2 + Real.log R + 2) / Real.sqrt R) Filter.atTop
      (nhds 0) := by
  have hδ : (0 : ℝ) < 1 / 2 := by norm_num only
  have h1 : Filter.Tendsto (fun R : ℝ ↦ Real.log R / R ^ (1 / 2 : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [pow_one] using tendsto_log_pow_div_rpow hδ 1
  have h0 : Filter.Tendsto (fun R : ℝ ↦ 1 / R ^ (1 / 2 : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [pow_zero] using tendsto_log_pow_div_rpow hδ 0
  have hc := h1.add (h0.const_mul (Real.log 2 + 2))
  simp only [mul_zero, add_zero] at hc
  convert hc using 1
  funext R
  rw [Real.sqrt_eq_rpow]
  ring

/-- A real power threshold makes the normalized majorant `M / x^α`
at most `ε`. The maximum keeps its base positive even when `M = 0`. -/
private theorem div_rpow_le_at {M ε α x : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hx : (max 1 (M / ε)) ^ (1 / α) ≤ x) : M / x ^ α ≤ ε := by
  have hm : 0 < max 1 (M / ε) := zero_lt_one.trans_le (le_max_left _ _)
  have hx₀ := (Real.rpow_pos_of_pos hm _).trans_le hx
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg hm.le _) hx hα.le
  rw [← Real.rpow_mul hm.le, one_div_mul_cancel hα.ne', Real.rpow_one] at hp
  exact
    (div_le_iff₀ (Real.rpow_pos_of_pos hx₀ _)).2
      (by simpa only [mul_comm ε] using (div_le_iff₀ hε).1 ((le_max_right _ _).trans hp))

/-- At heights at least one, the normalized height term is at most
`1680 * T / R^(1/4)`. Bound the logarithm by a quarter power. -/
private theorem height_majorant_le {R T : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T) :
    240 * T * ((Real.log 2 + Real.log R + 2) / Real.sqrt R) ≤ (1680 * T) / R ^ (1 / 4 : ℝ) := by
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hp : 1 ≤ R ^ (1 / 4 : ℝ) := Real.one_le_rpow hR (by norm_num only)
  have hlog := Real.log_le_rpow_div hR₀.le (by norm_num only : (0 : ℝ) < 1 / 4)
  have hlog₂ := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)
  have hm : Real.log 2 + Real.log R + 2 ≤ 7 * R ^ (1 / 4 : ℝ) := by linarith only [hp, hlog, hlog₂]
  have hpow : Real.sqrt R = R ^ (1 / 4 : ℝ) * R ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hR₀]
    norm_num only
  calc
    _ ≤ 240 * T * (7 * R ^ (1 / 4 : ℝ) / Real.sqrt R) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm (Real.sqrt_nonneg _))
        (mul_nonneg (by norm_num only) hT)
    _ = _ := by
      rw [hpow, mul_div_mul_right _ _ (Real.rpow_pos_of_pos hR₀ (1 / 4)).ne', ← mul_div_assoc]
      ring

/-- At times at least one, bound the cubic logarithmic term by a power
with exponent `δ/2`, leaving another power of the same size in the denominator. -/
private theorem time_majorant_le {x δ M : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) (hM : 0 ≤ M) :
    M * ((Real.log x + 1) ^ 3 / x ^ δ) ≤ (M * (1 + 6 / δ) ^ 3) / x ^ (δ / 2) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hδ₆ : 0 < δ / 6 := div_pos hδ (by norm_num only)
  have hp : 1 ≤ x ^ (δ / 6) := Real.one_le_rpow hx hδ₆.le
  have hlog := Real.log_le_rpow_div hx₀.le hδ₆
  have hbound : Real.log x + 1 ≤ (1 + 6 / δ) * x ^ (δ / 6) := by
    have hform : x ^ (δ / 6) / (δ / 6) = (6 / δ) * x ^ (δ / 6) := by
      rw [div_div_eq_mul_div, mul_comm _ (6 : ℝ), ← div_mul_eq_mul_div]
    rw [hform] at hlog
    nlinarith only [hlog, hp]
  have hc := pow_le_pow_left₀ (add_nonneg (Real.log_nonneg hx) zero_le_one) hbound 3
  rw [mul_pow, ← Real.rpow_mul_natCast hx₀.le] at hc
  have he : (δ / 6) * (3 : ℕ) = δ / 2 := by
    norm_num only [Nat.cast_ofNat]; ring
  rw [he] at hc
  have hpow : x ^ δ = x ^ (δ / 2) * x ^ (δ / 2) := by
    rw [← Real.rpow_add hx₀]
    congr 1
    ring
  calc
    _ ≤ M * (((1 + 6 / δ) ^ 3 * x ^ (δ / 2)) / x ^ δ) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc (Real.rpow_nonneg hx₀.le _)) hM
    _ = _ := by
      rw [hpow, mul_div_mul_right _ _ (Real.rpow_pos_of_pos hx₀ (δ / 2)).ne', mul_div_assoc]

/-- Height and time cutoffs for the two normalized remainder terms. The time
cutoff uses half the decay exponent to absorb the cubic logarithm. -/
noncomputable def remainderAbsorptionThreshold (δ C K T ε : ℝ) : ℝ :=
  max 4
    (max ((max 1 (1680 * T / (ε / 2))) ^ (1 / (1 / 4 : ℝ)))
      ((max 1 (halfScaleTimeBudgetConstant C K * (1 + 6 / δ) ^ 3 / (ε / 2))) ^ (1 / (δ / 2))))

/-- Absorb the normalized height and time remainders at the explicit
threshold, using reciprocal-power bounds for both terms. -/
theorem remainder_absorption_at {σ δ C K T ε : ℝ} (hσ : 1 / 2 ≤ σ) (hδ : 0 < δ)
    (hbalance : σ + 2 * δ ≤ 1) (hC : 0 ≤ C) (hK : 0 ≤ K) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∀ (H : ℕ),
      3 ≤ H →
        remainderAbsorptionThreshold δ C K T ε ≤ ((H + 1 : ℕ) : ℝ) →
        ∀ (q : ℕ),
          1 ≤ q →
            q ≤ H + 1 →
            (q : ℝ) ≤ Real.sqrt ((H + 1 : ℕ) : ℝ) →
            ∀ x : ℝ,
              4 ≤ x →
                ((H + 1 : ℕ) : ℝ) ≤ x →
                ((H + 1 : ℕ) : ℝ) ^ 2 ≤ x ^ δ →
                (q : ℝ) * primitiveHalfScaleRemainderBudget q x σ H C K T +
                    (q : ℝ) ^ 2 * (Real.log x) ^ 2 ≤
                  ε * x := by
  intro H hH hR q hq hqr hsqrt x hx hRx hpow
  let R₁ : ℝ := (max 1 (1680 * T / (ε / 2))) ^ (1 / (1 / 4 : ℝ))
  let X₁ : ℝ :=
    (max 1 (halfScaleTimeBudgetConstant C K * (1 + 6 / δ) ^ 3 / (ε / 2))) ^ (1 / (δ / 2))
  change max 4 (max R₁ X₁) ≤ _ at hR
  have hR₄ := (le_max_left 4 (max R₁ X₁)).trans hR
  have hR₁ := ((le_max_left R₁ X₁).trans (le_max_right 4 (max R₁ X₁))).trans hR
  have hX₁ := (((le_max_right R₁ X₁).trans (le_max_right 4 (max R₁ X₁))).trans hR).trans hRx
  have hr :=
    (height_majorant_le ((by norm_num only : (1 : ℝ) ≤ 4).trans hR₄) hT).trans
      (div_rpow_le_at (half_pos hε) (by norm_num only : (0 : ℝ) < 1 / 4) hR₁)
  have hM := (halfScaleTimeBudgetConstant_pos hC hK).le
  have ht :=
    (time_majorant_le ((by norm_num only : (1 : ℝ) ≤ 4).trans hx) hδ hM).trans
      (div_rpow_le_at (half_pos hε) (half_pos hδ) hX₁)
  have hb := weightedRemainder_normalized_bound hq hH hqr hsqrt hx hRx hpow hσ hbalance hC hK hT
  have hm := mul_le_mul_of_nonneg_left (add_le_add hr ht) (by linarith only [hx] : 0 ≤ x)
  nlinarith only [hb, hm]

/-- For positive decay exponent and nonnegative budget constants, a height threshold absorbs the
remainder uniformly under the stated power balance. The proof combines two vanishing weights. -/
theorem exists_uniform_remainder_absorption {σ δ C K T ε : ℝ} (hσ : 1 / 2 ≤ σ) (hδ : 0 < δ)
    (hbalance : σ + 2 * δ ≤ 1) (hC : 0 ≤ C) (hK : 0 ≤ K) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ R₀ : ℝ,
      4 ≤ R₀ ∧
        ∀ (H : ℕ),
          3 ≤ H →
            R₀ ≤ ((H + 1 : ℕ) : ℝ) →
            ∀ (q : ℕ),
              1 ≤ q →
                q ≤ H + 1 →
                (q : ℝ) ≤ Real.sqrt ((H + 1 : ℕ) : ℝ) →
                ∀ x : ℝ,
                  4 ≤ x →
                    ((H + 1 : ℕ) : ℝ) ≤ x →
                    ((H + 1 : ℕ) : ℝ) ^ 2 ≤ x ^ δ →
                    (q : ℝ) * primitiveHalfScaleRemainderBudget q x σ H C K T +
                        (q : ℝ) ^ 2 * (Real.log x) ^ 2 ≤
                      ε * x := by
  exact
    ⟨remainderAbsorptionThreshold δ C K T ε, le_max_left _ _,
      remainder_absorption_at hσ hδ hbalance hC hK hT hε⟩

/-- A polynomial lower bound on time implies both power-balance inequalities when the
polynomial exponent times the decay exponent is at least two. -/
theorem polynomial_scale_gives_power_balance {R x δ : ℝ} (hR : 1 ≤ R) (hδ : 0 ≤ δ) {b : ℕ}
    (hb : 1 ≤ b) (hbδ : 2 ≤ (b : ℝ) * δ) (hx : R ^ b ≤ x) : R ≤ x ∧ R ^ 2 ≤ x ^ δ := by
  have hrpow : R ≤ R ^ b := by
    have hp := Real.rpow_le_rpow_of_exponent_le hR (by exact_mod_cast hb : (1 : ℝ) ≤ b)
    simpa only [Real.rpow_one, Real.rpow_natCast] using hp
  have hnonneg : 0 ≤ R := zero_le_one.trans hR
  have hbase : R ^ 2 ≤ (R ^ b) ^ δ := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_natCast R b, ← Real.rpow_mul hnonneg]
    exact Real.rpow_le_rpow_of_exponent_le hR hbδ
  exact ⟨hrpow.trans hx, hbase.trans (Real.rpow_le_rpow (pow_nonneg hnonneg b) hx hδ)⟩

/-- A polynomial time scale absorbs the remainders at the explicit height
threshold once its exponent times the decay exponent is at least two. -/
theorem remainder_absorption_polynomial {σ C K T ε : ℝ} (hσlo : 1 / 2 ≤ σ) (hσhi : σ < 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hT : 0 ≤ T) (hε : 0 < ε) {b : ℕ} (hb : 1 ≤ b)
    (hbδ : 2 ≤ (b : ℝ) * ((1 - σ) / 2)) :
    ∀ (H : ℕ),
      3 ≤ H →
        remainderAbsorptionThreshold ((1 - σ) / 2) C K T ε ≤ ((H + 1 : ℕ) : ℝ) →
        ∀ (q : ℕ),
          1 ≤ q →
            q ≤ H + 1 →
            (q : ℝ) ≤ Real.sqrt ((H + 1 : ℕ) : ℝ) →
            ∀ x : ℝ,
              (((H + 1 : ℕ) : ℝ) ^ b) ≤ x →
                (q : ℝ) * primitiveHalfScaleRemainderBudget q x σ H C K T +
                    (q : ℝ) ^ 2 * (Real.log x) ^ 2 ≤
                  ε * x := by
  intro H hH hR q hq hqr hsqrt x hx
  let δ := (1 - σ) / 2
  have hδ : 0 < δ := by
    dsimp only [δ]; linarith only [hσhi]
  have hbalance : σ + 2 * δ ≤ 1 := by
    dsimp only [δ]; linarith only []
  have hR₀ : 4 ≤ remainderAbsorptionThreshold δ C K T ε := le_max_left _ _
  have hRone : 1 ≤ ((H + 1 : ℕ) : ℝ) := by linarith only [hR₀.trans hR]
  have hp := polynomial_scale_gives_power_balance hRone hδ.le hb hbδ hx
  exact
    remainder_absorption_at hσlo hδ hbalance hC hK hT hε H hH hR q hq hqr hsqrt x
      ((hR₀.trans hR).trans hp.1) hp.1 hp.2

/-- For a fixed strip strictly below one and nonnegative budget constants, choose the exponent
and height threshold before the modulus and time. Every larger polynomial exponent absorbs
the arithmetic remainder into the prescribed positive multiple of time. -/
theorem uniform_remainder_absorption {σ C K T ε : ℝ} (hσlo : 1 / 2 ≤ σ) (hσhi : σ < 1) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ b₀ : ℕ,
      1 ≤ b₀ ∧
        ∃ R₀ : ℝ,
          4 ≤ R₀ ∧
            ∀ (b : ℕ),
              b₀ ≤ b →
                ∀ (H : ℕ),
                  3 ≤ H →
                    R₀ ≤ ((H + 1 : ℕ) : ℝ) →
                    ∀ (q : ℕ),
                      1 ≤ q →
                        q ≤ H + 1 →
                        (q : ℝ) ≤ Real.sqrt ((H + 1 : ℕ) : ℝ) →
                        ∀ x : ℝ,
                          (((H + 1 : ℕ) : ℝ) ^ b) ≤ x →
                            (q : ℝ) * primitiveHalfScaleRemainderBudget q x σ H C K T +
                                (q : ℝ) ^ 2 * (Real.log x) ^ 2 ≤
                              ε * x := by
  let δ := (1 - σ) / 2
  have hδ : 0 < δ := by
    dsimp only [δ]; linarith only [hσhi]
  obtain ⟨b₀, hb₀⟩ := exists_nat_gt (max 1 (2 / δ))
  have hbpos : 1 ≤ b₀ := by exact_mod_cast (le_max_left 1 (2 / δ)).trans hb₀.le
  have hbδ : 2 ≤ (b₀ : ℝ) * δ := (div_le_iff₀ hδ).mp ((le_max_right 1 (2 / δ)).trans hb₀.le)
  refine ⟨b₀, hbpos, remainderAbsorptionThreshold δ C K T ε, le_max_left _ _, ?_⟩
  intro b hb
  exact
    remainder_absorption_polynomial hσlo hσhi hC hK hT hε (hbpos.trans hb)
      (hbδ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) hδ.le))

end PseudoPrime.AnalyticNumberTheory.DirichletL
