/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.FamilyWeightedZeros
public import PseudoPrime.Analysis.FiniteExponentialDensityWeights

/-! # Power-weighted primitive-family density with an explicit zero gap -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity

/-- A bound for the reciprocal-norm sum of zeros of one progression
level transfers to the explicit-formula power sum whenever the density
growth rate lies strictly below the logarithmic cutoff. -/
theorem level_zero_sum_of_density {R : ℕ} (S : Finset (FamilyZeroOccurrence R)) {y Z C σ₀ η δ : ℝ}
    (hy : 1 < y) (hZ : 0 ≤ Z) (hδ : 0 < δ) (hrate : Z ≤ (1 - δ) * Real.log y) (hC : 0 ≤ C)
    (hσ₀ : σ₀ ≤ 1) (hη : 0 ≤ η) (hlo : ∀ o ∈ S, σ₀ ≤ (occurrenceValue o).re)
    (hhi : ∀ o ∈ S, (occurrenceValue o).re ≤ 1 - η)
    (hdensity :
      ∀ σ : ℝ,
        σ₀ ≤ σ →
          σ ≤ 1 →
          ∑ o ∈ S.filter (fun o ↦ σ ≤ (occurrenceValue o).re), 1 / ‖occurrenceValue o‖ ≤
            C * Real.exp (Z * (1 - σ))) :
    ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
      C * (Real.exp 1 / (1 - Real.exp (-δ))) * y * Real.exp (-δ * (η * Real.log y)) := by
  have h :=
    Analysis.sum_rpow_weighted_density_of_rate S (fun o ↦ (occurrenceValue o).re)
      (fun o ↦ 1 / ‖occurrenceValue o‖) hy hZ hδ hrate hC hσ₀ hη
      (fun o _ ↦ div_nonneg zero_le_one (norm_nonneg (occurrenceValue o))) hlo hhi hdensity
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using h

/-- For a zero of real part at least one half, its norm controls both
half a unit and the absolute ordinate. This bounds its reciprocal norm. -/
private theorem inv_norm_le_height {ρ : ℂ} (hre : 1 / 2 ≤ ρ.re) :
    1 / ‖ρ‖ ≤ 3 * (1 / (1 + |ρ.im|)) := by
  have hn := hre.trans (Complex.re_le_norm ρ)
  have hi := Complex.abs_im_le_norm ρ
  rw [mul_one_div,
    div_le_div_iff₀ (lt_of_lt_of_le (by norm_num only) hn)
      (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _))]
  linarith only [hn, hi]

/-- A cumulative dyadic count bound implies the reciprocal-norm density
bound for zeros with real part at least one half. Each reciprocal norm
is at most three times the inverse linear ordinate weight. -/
theorem level_reciprocal_norm_le {R : ℕ} (S : Finset (FamilyZeroOccurrence R)) {C r : ℝ}
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hr₂ : r < 2) (hre : ∀ o ∈ S, 1 / 2 ≤ (occurrenceValue o).re)
    (hcount :
      ∀ j : ℕ,
        ((S.filter (fun o ↦ |(occurrenceValue o).im| ≤ (2 ^ (j + 1) : ℕ))).card : ℝ) ≤ C * r ^ j) :
    ∑ o ∈ S, 1 / ‖occurrenceValue o‖ ≤ 3 * (C / (1 - r * (1 / 2 : ℝ))) := by
  have h :=
    Analysis.sum_inverse_height_of_dyadic_count S (fun o ↦ (occurrenceValue o).im) hC hr hr₂ hcount
  calc
    _ ≤ ∑ o ∈ S, 3 * (1 / (1 + |(occurrenceValue o).im|)) := by
      apply Finset.sum_le_sum
      intro o ho
      exact inv_norm_le_height (hre o ho)
    _ = 3 * (∑ o ∈ S, 1 / (1 + |(occurrenceValue o).im|)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num only)

/-- A level-wise zero-count density bound at dyadic heights supplies the
weighted power sum on a strip to the left of `1-η`. The height exponent
is strictly below one, and the conductor rate must leave logarithmic slack. -/
theorem level_zero_sum_of_dyadic_density {R : ℕ} (S : Finset (FamilyZeroOccurrence R))
    {y Z C A σ₀ η δ : ℝ} (hy : 1 < y) (hZ : 0 ≤ Z) (hδ : 0 < δ) (hrate : Z ≤ (1 - δ) * Real.log y)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hhalf : 1 / 2 ≤ σ₀) (hσ₀ : σ₀ ≤ 1) (hstrip : A * (1 - σ₀) < 1)
    (hη : 0 ≤ η) (hlo : ∀ o ∈ S, σ₀ ≤ (occurrenceValue o).re)
    (hhi : ∀ o ∈ S, (occurrenceValue o).re ≤ 1 - η)
    (hcount :
      ∀ σ : ℝ,
        σ₀ ≤ σ →
          σ ≤ 1 →
          ∀ j : ℕ,
            (((S.filter (fun o ↦ σ ≤ (occurrenceValue o).re)).filter
                    (fun o ↦ |(occurrenceValue o).im| ≤ (2 ^ (j + 1) : ℕ))).card :
                ℝ) ≤
              C * Real.exp (Z * (1 - σ)) * ((2 ^ (j + 1) : ℕ) : ℝ) ^ (A * (1 - σ))) :
    ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
      (6 * C / (1 - (2 : ℝ) ^ (A * (1 - σ₀)) * (1 / 2 : ℝ))) * (Real.exp 1 / (1 - Real.exp (-δ))) *
        y *
        Real.exp (-δ * (η * Real.log y)) := by
  let d := A * (1 - σ₀)
  let r := (2 : ℝ) ^ d
  have hr : 0 ≤ r := Real.rpow_nonneg (by norm_num only) _
  have hr₂ : r < 2 := by
    calc
      r < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num only) hstrip
      _ = 2 := Real.rpow_one _
  have hden : 0 ≤ 1 - r * (1 / 2 : ℝ) := by linarith only [hr₂]
  apply
    level_zero_sum_of_density S hy hZ hδ hrate (div_nonneg (mul_nonneg (by norm_num only) hC) hden)
      hσ₀ hη hlo hhi
  intro σ hσ hσ₁
  let Cσ := C * Real.exp (Z * (1 - σ))
  have hCσ : 0 ≤ Cσ := mul_nonneg hC (Real.exp_pos _).le
  have hd : A * (1 - σ) ≤ d := mul_le_mul_of_nonneg_left (sub_le_sub_left hσ 1) hA
  have h :=
    level_reciprocal_norm_le (S.filter (fun o ↦ σ ≤ (occurrenceValue o).re)) (C := 2 * Cσ)
      (mul_nonneg (by norm_num only) hCσ) hr hr₂
      (fun o ho ↦ hhalf.trans (hlo o (Finset.mem_filter.mp ho).1))
      (fun j ↦ by
        refine (hcount σ hσ hσ₁ j).trans ?_
        have hj : (1 : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by
          exact_mod_cast one_le_pow₀ (by norm_num only : (1 : ℕ) ≤ 2)
        refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hj hd) hCσ).trans ?_
        have he : (((2 ^ (j + 1) : ℕ) : ℝ) ^ d) = r ^ (j + 1) := by
          rw [← Real.rpow_eq_pow, dyadic_height_rpow_eq, Real.rpow_eq_pow,
            Real.rpow_mul (by norm_num only), Real.rpow_natCast]
        rw [he, pow_succ]
        calc
          _ ≤ Cσ * (r ^ j * 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr₂.le (pow_nonneg hr j)) hCσ
          _ = _ := by ring)
  exact
    h.trans_eq
      (by
        dsimp only [Cσ]; simp only [div_eq_mul_inv]; ring)

/-- For a packet with real parts in `[1/2, σ]`, a linear cumulative
height-count bound gives a power-weighted sum bounded by `3*C*J*y^σ`,
where `J` is the number of dyadic height bins. -/
theorem left_zero_sum_of_linear_count {R : ℕ} (S : Finset (FamilyZeroOccurrence R)) (J : ℕ)
    {y C σ : ℝ} (hy : 1 ≤ y) (hlo : ∀ o ∈ S, 1 / 2 ≤ (occurrenceValue o).re)
    (hhi : ∀ o ∈ S, (occurrenceValue o).re ≤ σ)
    (hJ : ∀ o ∈ S, Analysis.quadraticHeightBin (occurrenceValue o).im < J)
    (hcount :
      ∀ j < J,
        ((S.filter (fun o ↦ |(occurrenceValue o).im| ≤ (2 ^ (j + 1) : ℕ))).card : ℝ) ≤
          C * (2 : ℝ) ^ j) :
    ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤ 3 * C * J * y ^ σ := by
  have h :=
    Analysis.sum_inverse_height_of_linear_count S (fun o ↦ (occurrenceValue o).im) J hJ hcount
  have hyσ := Real.rpow_nonneg (zero_le_one.trans hy) σ
  calc
    _ ≤ ∑ o ∈ S, (3 * y ^ σ) * (1 / (1 + |(occurrenceValue o).im|)) := by
      apply Finset.sum_le_sum
      intro o ho
      rw [div_eq_mul_inv, ← one_div]
      exact
        (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hy (hhi o ho)) (inv_norm_le_height (hlo o ho))
              (div_nonneg zero_le_one (norm_nonneg _)) hyσ).trans_eq
          (by ring)
    _ = (3 * y ^ σ) * (∑ o ∈ S, 1 / (1 + |(occurrenceValue o).im|)) := by rw [Finset.mul_sum]
    _ ≤ (3 * y ^ σ) * (C * J) := mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num only) hyσ)
    _ = _ := by ring

/-- At distribution exponent `83/200`, a level-density exponent of
`2401/1000` leaves at least `3/1000` of the logarithmic decay rate.
This is the rate hypothesis for the weighted zero-sum transfer. -/
theorem level_log_rate_231 {y q : ℝ} (hy : 1 ≤ y) (hq : 0 < q) (hmod : q ≤ y ^ (83 / 200 : ℝ)) :
    (2401 / 1000 : ℝ) * Real.log q ≤ (1 - 3 / 1000 : ℝ) * Real.log y := by
  have h := Real.log_le_log hq hmod
  rw [Real.log_rpow (zero_lt_one.trans_le hy)] at h
  linarith only [h, Real.log_nonneg hy]

/-- At the split `σ = 73/125`, the left-strip power saving is positive
for level exponent `83/200`, and the putative density exponent `2401/1000`
gives a summable inverse-height weight on the right. Both checks are rational. -/
theorem level_strip_split_231 :
    (1 / 2 : ℝ) ≤ 73 / 125 ∧
      (83 / 200 : ℝ) + 73 / 125 < 1 ∧ (2401 / 1000 : ℝ) * (1 - 73 / 125) < 1 := by
  exact ⟨by norm_num only, by norm_num only, by norm_num only⟩

/-- For q ≤ y^θ, a dyadic density estimate of exponent A above τ gives exponential
decay in the gap parameter b. The height sum requires A(1-τ) < 1, and the level
contributes a decay rate δ whenever Aθ ≤ 1-δ. -/
theorem level_middle_zero_sum {R : ℕ} (S : Finset (FamilyZeroOccurrence R)) {y q C b θ A τ δ : ℝ}
    (hy : 1 < y) (hq : 1 ≤ q) (hmod : q ≤ y ^ θ)
    (hA : 0 ≤ A) (hδ : 0 < δ) (hsave : A * θ ≤ 1 - δ)
    (hhalf : 1 / 2 ≤ τ) (ht : τ ≤ 1) (hs : A * (1 - τ) < 1) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hlo : ∀ o ∈ S, τ ≤ (occurrenceValue o).re)
    (hhi : ∀ o ∈ S, (occurrenceValue o).re ≤ 1 - b / Real.log y)
    (hcount :
      ∀ σ : ℝ,
        τ ≤ σ →
          σ ≤ 1 →
          ∀ j : ℕ,
            (((S.filter (fun o ↦ σ ≤ (occurrenceValue o).re)).filter
                    (fun o ↦ |(occurrenceValue o).im| ≤ (2 ^ (j + 1) : ℕ))).card :
                ℝ) ≤
              C * Real.exp (A * Real.log q * (1 - σ)) *
                ((2 ^ (j + 1) : ℕ) : ℝ) ^ (A * (1 - σ))) :
    ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
      (6 * C / (1 - (2 : ℝ) ^ (A * (1 - τ)) * (1 / 2))) *
        (Real.exp 1 / (1 - Real.exp (-δ))) *
        y *
        Real.exp (-δ * b) := by
  have hlog := Real.log_pos hy
  have hqlog := Real.log_le_log (zero_lt_one.trans_le hq) hmod
  rw [Real.log_rpow (zero_lt_one.trans hy)] at hqlog
  have hr := (mul_le_mul_of_nonneg_left hqlog hA).trans
    (mul_assoc A θ (Real.log y) ▸ mul_le_mul_of_nonneg_right hsave hlog.le)
  have h := level_zero_sum_of_dyadic_density S hy (mul_nonneg hA (Real.log_nonneg hq)) hδ
    hr hC hA hhalf ht hs (div_nonneg hb hlog.le) hlo hhi hcount
  rwa [div_mul_cancel₀ b (ne_of_gt hlog)] at h

/-- For the level exponent used in the coefficient `2.31` construction,
a dyadic log-free density estimate with exponent `2401/1000` bounds the
weighted sum between `73/125` and `1 - b/log y`. The saving is exponential
in `b`, with an absolute prefactor times the density constant. -/
theorem level_middle_zero_sum_231 {R : ℕ} (S : Finset (FamilyZeroOccurrence R)) {y q C b : ℝ}
    (hy : 1 < y) (hq : 1 ≤ q) (hmod : q ≤ y ^ (83 / 200 : ℝ)) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hlo : ∀ o ∈ S, (73 / 125 : ℝ) ≤ (occurrenceValue o).re)
    (hhi : ∀ o ∈ S, (occurrenceValue o).re ≤ 1 - b / Real.log y)
    (hcount :
      ∀ σ : ℝ,
        73 / 125 ≤ σ →
          σ ≤ 1 →
          ∀ j : ℕ,
            (((S.filter (fun o ↦ σ ≤ (occurrenceValue o).re)).filter
                    (fun o ↦ |(occurrenceValue o).im| ≤ (2 ^ (j + 1) : ℕ))).card :
                ℝ) ≤
              C * Real.exp ((2401 / 1000) * Real.log q * (1 - σ)) *
                ((2 ^ (j + 1) : ℕ) : ℝ) ^ ((2401 / 1000 : ℝ) * (1 - σ))) :
    ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
      (6 * C / (1 - (2 : ℝ) ^ ((2401 / 1000 : ℝ) * (1 - 73 / 125)) * (1 / 2))) *
        (Real.exp 1 / (1 - Real.exp (-(3 / 1000)))) *
        y *
        Real.exp (-(3 / 1000) * b) := by
  exact level_middle_zero_sum S hy hq hmod (by norm_num only) (by norm_num only)
    (by norm_num only) level_strip_split_231.1 (by norm_num only) level_strip_split_231.2.2
    hC hb hlo hhi hcount

/-- Positive absolute constants bound the actual finite family sum of
`x^Re ρ/(1+Im ρ²)` by `C x exp(-η log x/2)` for packets below `1-η` in the
near-one strip. The conductor scale satisfies `log x ≥ 2A log(Q+1)` and the lower
strip threshold has density exponent at most one half. Apply the unconditional
inverse-quadratic family density to every real-part threshold and use the finite
exponential weighting lemma. The zero-gap condition remains explicit; neither
RH nor an unproved density hypothesis is used. All analytic multiplicities are
represented by their original occurrence indices. -/
theorem family_inverseGap_at :
    let A := familyDensityExponent
    let C := 16 * familyDensityCoeff * Analysis.exponentialHalfTailConstant
    0 < A ∧
      0 < C ∧
      ∀ (Q H : ℕ) (x σ₀ η : ℝ),
        1 < x →
          (1 / 2 : ℝ) ≤ σ₀ →
          σ₀ ≤ 1 →
          A * (1 - σ₀) ≤ 1 / 2 →
          0 ≤ η →
          2 * A * Real.log ((Q + 1 : ℕ) : ℝ) ≤ Real.log x →
          ∀ S : Finset (FamilyZeroOccurrence Q),
            S ⊆ occurrenceLedger Q (1 / 2) H →
              (∀ o ∈ S, σ₀ ≤ (occurrenceValue o).re) →
              (∀ o ∈ S, (occurrenceValue o).re ≤ 1 - η) →
              ∑ o ∈ S, x ^ (occurrenceValue o).re / (1 + (occurrenceValue o).im ^ 2) ≤
                C * x * Real.exp (-η * Real.log x / 2) := by
  let A := familyDensityExponent
  let C := 16 * familyDensityCoeff
  obtain ⟨hA, hC, hweighted⟩ := family_inverseDensity_at
  refine ⟨hA, mul_pos hC Analysis.exponentialHalfTailConstant_pos, ?_⟩
  intro Q H x σ₀ η hx hσ₀lo hσ₀hi hδ hη hscale S hS hβlo hβhi
  let Z := A * Real.log ((Q + 1 : ℕ) : ℝ)
  have hQone : (1 : ℝ) ≤ ((Q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le Q)
  have hZ : 0 ≤ Z := mul_nonneg hA.le (Real.log_nonneg hQone)
  have hZx : 2 * Z ≤ Real.log x := by
    dsimp only [Z]
    nlinarith only [hscale]
  have hdensity (σ : ℝ) (hσlo : σ₀ ≤ σ) (hσhi : σ ≤ 1) :
    ∑ o ∈ S.filter (fun o ↦ σ ≤ (occurrenceValue o).re), 1 / (1 + (occurrenceValue o).im ^ 2) ≤
      C * Real.exp (Z * (1 - σ)) := by
    have hδσ : A * (1 - σ) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (by linarith only [hσlo]) hA.le).trans hδ
    have hb := hweighted Q H σ (hσ₀lo.trans hσlo) hσhi hδσ S hS
    have he : Real.rpow ((Q + 1 : ℕ) : ℝ) (A * (1 - σ)) = Real.exp (Z * (1 - σ)) := by
      rw [Real.rpow_eq_pow, Real.rpow_def_of_pos (zero_lt_one.trans_le hQone)]
      congr 1
      dsimp only [Z]
      ring
    change _ ≤ C * Real.rpow ((Q + 1 : ℕ) : ℝ) (A * (1 - σ)) at hb
    rwa [he] at hb
  have hb :=
    Analysis.sum_rpow_of_realpart_weighted_density S (fun o ↦ (occurrenceValue o).re)
      (fun o ↦ 1 / (1 + (occurrenceValue o).im ^ 2)) hx hZ hZx hC.le hσ₀hi hη
      (fun o _ ↦ one_div_nonneg.mpr (add_nonneg zero_le_one (sq_nonneg _))) hβlo hβhi hdensity
  convert hb using 1
  exact Finset.sum_congr rfl (fun o _ ↦ by ring)

/-- Positive absolute constants bound the actual finite family sum of
`x^Re ρ/(1+Im ρ²)` by `C x exp(-η log x/2)` for packets below `1-η` in the
near-one strip. The conductor scale satisfies `log x ≥ 2A log(Q+1)` and the lower
strip threshold has density exponent at most one half. Apply the unconditional
inverse-quadratic family density to every real-part threshold and use the finite
exponential weighting lemma. The zero-gap condition remains explicit; neither
RH nor an unproved density hypothesis is used. All analytic multiplicities are
represented by their original occurrence indices. -/
theorem family_inverseGap_le :
    ∃ A C : ℝ,
      0 < A ∧
        0 < C ∧
        ∀ (Q H : ℕ) (x σ₀ η : ℝ),
          1 < x →
            (1 / 2 : ℝ) ≤ σ₀ →
            σ₀ ≤ 1 →
            A * (1 - σ₀) ≤ 1 / 2 →
            0 ≤ η →
            2 * A * Real.log ((Q + 1 : ℕ) : ℝ) ≤ Real.log x →
            ∀ S : Finset (FamilyZeroOccurrence Q),
              S ⊆ occurrenceLedger Q (1 / 2) H →
                (∀ o ∈ S, σ₀ ≤ (occurrenceValue o).re) →
                (∀ o ∈ S, (occurrenceValue o).re ≤ 1 - η) →
                ∑ o ∈ S, x ^ (occurrenceValue o).re / (1 + (occurrenceValue o).im ^ 2) ≤
                  C * x * Real.exp (-η * Real.log x / 2) := by
  obtain ⟨hA, hC, hbound⟩ := family_inverseGap_at
  exact ⟨_, _, hA, hC, hbound⟩

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity
