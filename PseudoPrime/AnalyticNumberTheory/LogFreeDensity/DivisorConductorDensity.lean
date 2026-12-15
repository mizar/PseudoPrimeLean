/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.FamilyExceptionalWeightedGap
public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.FixedLevelZeroDetection
public import PseudoPrime.NumberTheory.Heilbronn.HeightRatioPowerBounds

/-!
# Density bounds over divisor conductors

The exponent margin on the initial strip absorbs both logarithmic losses and the number
of possible primitive conductors dividing a common modulus.
-/

public section

namespace PseudoPrime.AnalyticNumberTheory.LogFreeDensity

/-- The third density slope in CGL (12.6) is at most 30/13 precisely when
the normalized divisor-height logarithm is at least 37/39. -/
private theorem cgl_third_slope_iff {β : ℝ} (hβ : 1 / 2 ≤ β) :
    (37 + 3 * β - Real.sqrt (9 * β ^ 2 + 222 * β - 71)) / 12 ≤ 30 / 13 ↔ 37 / 39 ≤ β := by
  have hlin : 0 ≤ 121 / 13 + 3 * β := by linarith only [hβ]
  have hdisc : 0 ≤ 9 * β ^ 2 + 222 * β - 71 := by linarith only [hβ, sq_nonneg β]
  calc
    _ ↔ 121 / 13 + 3 * β ≤ Real.sqrt (9 * β ^ 2 + 222 * β - 71) := by
      constructor <;> intro h <;> linarith only [h]
    _ ↔ (121 / 13 + 3 * β) ^ 2 ≤ 9 * β ^ 2 + 222 * β - 71 := Real.le_sqrt hlin hdisc
    _ ↔ 37 / 39 ≤ β := by constructor <;> intro h <;> linarith only [h]

/-- Characterize when the first three normalized slopes of CGL (12.6) are
all at most 30/13. Here `a` is the divisor logarithm and `u` the height logarithm,
both divided by the logarithm of modulus times height. -/
theorem cgl_density_slopes_iff {a u : ℝ} (hβ : 1 / 2 ≤ a + u) :
    (2 + a / 3 ≤ 30 / 13 ∧
        3 - 3 * (a + u) / 4 ≤ 30 / 13 ∧
        (37 + 3 * (a + u) - Real.sqrt (9 * (a + u) ^ 2 + 222 * (a + u) - 71)) / 12 ≤ 30 / 13) ↔
      a ≤ 12 / 13 ∧ 37 / 39 ≤ a + u := by
  rw [cgl_third_slope_iff hβ]
  constructor
  · exact fun ⟨ha, _, hb⟩ ↦ ⟨by linarith only [ha], hb⟩
  · exact fun ⟨ha, hb⟩ ↦ ⟨by linarith only [ha], by linarith only [hb], hb⟩

/-- A four-term density estimate with normalized slopes at most 30/13
retains its uniform constant up to the factor four and its given power loss. -/
theorem cgl_density_sum_le {Q σ ε C N a u : ℝ} (hQ : 1 ≤ Q) (hσ : σ ≤ 1) (hC : 0 ≤ C)
    (ha : a ≤ 12 / 13) (hb : 37 / 39 ≤ a + u)
    (hN :
      N ≤
        C *
          (Q ^ ((2 + a / 3) * (1 - σ) + ε) + Q ^ ((3 - 3 * (a + u) / 4) * (1 - σ) + ε) +
            Q ^
              (((37 + 3 * (a + u) - Real.sqrt (9 * (a + u) ^ 2 + 222 * (a + u) - 71)) / 12) *
                  (1 - σ) +
                ε) +
            Q ^ ((30 / 13) * (1 - σ) + ε))) :
    N ≤ (4 * C) * Q ^ ((30 / 13) * (1 - σ) + ε) := by
  obtain ⟨h₁, h₂, h₃⟩ := (cgl_density_slopes_iff (by linarith only [hb])).2 ⟨ha, hb⟩
  have hpow {b : ℝ} (h : b ≤ 30 / 13) : Q ^ (b * (1 - σ) + ε) ≤ Q ^ ((30 / 13) * (1 - σ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hQ
      (add_le_add (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hσ)) le_rfl)
  calc
    N ≤ _ := hN
    _ ≤ C * (4 * Q ^ ((30 / 13) * (1 - σ) + ε)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      linarith only [hpow h₁, hpow h₂, hpow h₃]
    _ = _ := by ring

/-- At heights with normalized logarithm below 1/39, no single divisor
makes all three normalized slopes of CGL (12.6) at most 30/13. -/
theorem cgl_density_slopes_need_height {a u : ℝ} (hβ : 1 / 2 ≤ a + u) (ha : 2 + a / 3 ≤ 30 / 13)
    (hb : 3 - 3 * (a + u) / 4 ≤ 30 / 13)
    (hc : (37 + 3 * (a + u) - Real.sqrt (9 * (a + u) ^ 2 + 222 * (a + u) - 71)) / 12 ≤ 30 / 13) :
    1 / 39 ≤ u := by
  obtain ⟨ha', hc'⟩ := (cgl_density_slopes_iff hβ).mp ⟨ha, hb, hc⟩
  linarith only [ha', hc']

/-- A slope allowance of 1/10000 still requires normalized logarithmic
height at least 1/40 for the first and third terms of CGL (12.6). -/
theorem cgl_density_slopes_slack_height {a u : ℝ} (hβ : 1 / 2 ≤ a + u)
    (ha : 2 + a / 3 ≤ 30 / 13 + 1 / 10000)
    (hc :
      (37 + 3 * (a + u) - Real.sqrt (9 * (a + u) ^ 2 + 222 * (a + u) - 71)) / 12 ≤
        30 / 13 + 1 / 10000) :
    1 / 40 ≤ u := by
  let β := a + u
  have hlin : 0 ≤ 121 / 13 - 12 / 10000 + 3 * β := by linarith only [hβ]
  have hdisc : 0 ≤ 9 * β ^ 2 + 222 * β - 71 := by linarith only [hβ, sq_nonneg β]
  have hs : 121 / 13 - 12 / 10000 + 3 * β ≤ Real.sqrt (9 * β ^ 2 + 222 * β - 71) := by
    linarith only [hc]
  have hsq := (Real.le_sqrt hlin hdisc).mp hs
  linarith only [ha, hsq]

/-- Summing fixed-conductor estimates over the divisors of a level costs at most
a power of any fixed positive exponent, uniformly in the level and in the nonnegative exponent. -/
theorem divisor_sum_density_loss_at {η : ℝ} (hη : 0 < η) :
    ∃ D : ℝ,
      0 < D ∧
        ∀ (q : ℕ) (a C : ℝ) (F : ℕ → ℝ),
          0 ≤ a →
            0 ≤ C →
            (∀ d ∈ q.divisors, F d ≤ C * (d : ℝ) ^ a) →
            ∑ d ∈ q.divisors, F d ≤ D * C * (q : ℝ) ^ (a + η) := by
  obtain ⟨D, hD, hτ⟩ := NumberTheory.Heilbronn.exists_uniform_maxDivisorCount_rpow_bound hη
  refine ⟨D, hD, ?_⟩
  intro q a C F ha hC hF
  have hcard : (q.divisors.card : ℝ) ≤ D * (q : ℝ) ^ (η : ℝ) :=
    (Nat.cast_le.mpr (NumberTheory.Heilbronn.divisors_card_le_maxDivisorCount (le_refl q))).trans
      (hτ q)
  calc
    _ ≤ ∑ _d ∈ q.divisors, C * (q : ℝ) ^ a := by
      apply Finset.sum_le_sum
      intro d hd
      have hdq :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1
      exact
        (hF d hd).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hdq) ha) hC)
    _ = (q.divisors.card : ℝ) * (C * (q : ℝ) ^ a) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (D * (q : ℝ) ^ (η : ℝ)) * (C * (q : ℝ) ^ a) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    _ = _ := by
      by_cases hq : q = 0
      · subst q
        rw [Nat.cast_zero, Real.zero_rpow (hη.ne'),
          Real.zero_rpow (by linarith only [ha, hη] : a + η ≠ 0)]
        ring
      · rw [Real.rpow_add (by exact_mod_cast Nat.pos_of_ne_zero hq)]
        ring

/-- Summing fixed-conductor estimates over the divisors of a level costs at most
a power of exponent 1/2000, uniformly in the level and in the nonnegative exponent. -/
theorem divisor_sum_density_loss :
    ∃ D : ℝ,
      0 < D ∧
        ∀ (q : ℕ) (a C : ℝ) (F : ℕ → ℝ),
          0 ≤ a →
            0 ≤ C →
            (∀ d ∈ q.divisors, F d ≤ C * (d : ℝ) ^ a) →
            ∑ d ∈ q.divisors, F d ≤ D * C * (q : ℝ) ^ (a + 1 / 2000) := by
  exact divisor_sum_density_loss_at (by norm_num only)

/-- Uniform initial-strip detector bounds at each divisor conductor imply the
level exponent 2.401 after summation, even with a fixed logarithmic loss in the level. -/
theorem initial_divisor_log_absorption (b : ℝ) :
    ∃ D : ℝ,
      0 < D ∧
        ∀ᶠ q : ℕ in Filter.atTop,
          ∀ (σ C : ℝ) (F : ℕ → ℝ),
            σ ≤ 59 / 100 →
              0 ≤ 1 - 2 * (σ - 1 / 2) ^ 2 →
              0 ≤ C →
              (∀ d ∈ q.divisors, F d ≤ C * Real.log q ^ b * (d : ℝ) ^ (1 - 2 * (σ - 1 / 2) ^ 2)) →
              ∑ d ∈ q.divisors, F d ≤ D * C * (q : ℝ) ^ (2401 / 1000 * (1 - σ)) := by
  obtain ⟨D, hD, hsum⟩ := divisor_sum_density_loss
  refine ⟨D, hD, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (mixed_initial_conductor_saving b),
    Filter.eventually_ge_atTop (1 : ℕ)] with q hs hq
  intro σ C F hh ha hc hf
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr hq : 1 ≤ (q : ℝ))
  have h := hsum q _ _ F ha (mul_nonneg hc (Real.rpow_nonneg hl b)) hf
  apply h.trans
  rw [Real.rpow_add hq']
  calc
    _ =
        D * C *
          ((Real.log q ^ b * (q : ℝ) ^ (1 - 2 * (σ - 1 / 2) ^ 2)) * (q : ℝ) ^ (1 / 2000 : ℝ)) :=
      by ring
    _ ≤ D * C * ((q : ℝ) ^ (2401 / 1000 * (1 - σ) - 1 / 2000) * (q : ℝ) ^ (1 / 2000 : ℝ)) := by
      gcongr; exact hs σ hh
    _ = _ := by rw [← Real.rpow_add hq', sub_add_cancel]

/-- At any fixed common height, summing all primitive rectangle counts at conductors
dividing a positive level preserves the initial-strip density exponent, uniformly in the level. -/
theorem primitive_divisor_height_bound (H : ℝ) (hH : 0 ≤ H) :
    ∃ K : ℝ,
      0 < K ∧
        ∀ (q : ℕ) (σ t : ℝ),
          73 / 125 ≤ σ →
            σ ≤ 59 / 100 →
            0 ≤ t →
            t ≤ H →
            (∑ d ∈ q.divisors,
                (if h : 0 < d then primitiveHeightZeros d ⟨d - 1, Nat.pred_lt h.ne'⟩ σ t else 0)) ≤
              K * (q : ℝ) ^ (2401 / 1000 * (1 - σ)) := by
  obtain ⟨C, hc, hcount⟩ := primitive_height_bound_saving H hH
  obtain ⟨D, hd, hsum⟩ := divisor_sum_density_loss
  refine ⟨D * C, mul_pos hd (zero_lt_one.trans_le hc), ?_⟩
  intro q σ t hlo hhi ht htH
  let a := 2401 / 1000 * (1 - σ) - 1 / 2000
  have ha : 0 ≤ a := by
    dsimp only [a]; linarith only [hhi]
  have he : a + 1 / 2000 = 2401 / 1000 * (1 - σ) := sub_add_cancel _ _
  rw [← he]
  apply hsum q a C _ ha (zero_le_one.trans hc)
  intro d hd'
  have hp := Nat.pos_of_mem_divisors hd'
  rw [dite_eq_left hp]
  let j : Fin d := ⟨d - 1, Nat.pred_lt hp.ne'⟩
  have hs : σ ≤ 1 := by linarith only [hhi]
  have hb := (modulus_height_mono d j σ hs ht htH).trans (hcount d j σ hlo hhi)
  simpa only [j, Nat.sub_add_cancel hp] using hb

/-- On the initial strip the primitive zero count is uniform in the conductor and
in every nonnegative height at least a quarter below its logarithm. Small conductors
use the fixed-height bound at the logarithmic threshold. -/
theorem primitive_log_height_bound :
    ∃ C : ℝ,
      1 ≤ C ∧
        ∀ (M : ℕ) (j : Fin M) (σ t : ℝ),
          73 / 125 ≤ σ →
            σ ≤ 59 / 100 →
            0 ≤ t →
            t + 1 / 4 ≤ Real.log (j.val + 1 : ℕ) →
            primitiveHeightZeros M j σ t ≤
              C * ((j.val + 1 : ℕ) : ℝ) ^ (2401 / 1000 * (1 - σ) - 1 / 2000) := by
  obtain ⟨Q, hQ⟩ := primitive_log_rectangle_saving
  obtain ⟨C, hc, hC⟩ := primitive_height_bound_saving Q (Nat.cast_nonneg Q)
  refine ⟨C, hc, ?_⟩
  intro M j σ t hlo hhi ht hlog
  by_cases h : Q ≤ j.val + 1
  · exact
      (hQ M j h σ t hlo hhi ht hlog).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) hc)
  · have hcast : ((j.val + 1 : ℕ) : ℝ) ≤ Q := Nat.cast_le.mpr (Nat.le_of_not_ge h)
    have hsmall :=
      Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (Nat.succ_pos j.val) : 0 < ((j.val + 1 : ℕ) : ℝ))
    exact
      (modulus_height_mono M j σ (by linarith only [hhi]) ht
            (by linarith only [hcast, hsmall, hlog] : t ≤ (Q : ℝ))).trans
        (hC M j σ hlo hhi)

/-- For each divisor choose a height below its own logarithmic cutoff, or omit
the conductor. The summed initial-strip count preserves the initial density exponent. -/
theorem divisor_log_height_bound :
    ∃ K : ℝ,
      0 < K ∧
        ∀ (q : ℕ) (σ : ℝ) (t : ℕ → ℝ),
          73 / 125 ≤ σ →
            σ ≤ 59 / 100 →
            (∑ d ∈ q.divisors,
                if h : 0 < d ∧ 0 ≤ t d ∧ t d + 1 / 4 ≤ Real.log d then
                  primitiveHeightZeros d ⟨d - 1, Nat.pred_lt h.1.ne'⟩ σ (t d)
                else 0) ≤
              K * (q : ℝ) ^ (2401 / 1000 * (1 - σ)) := by
  obtain ⟨C, hc, hC⟩ := primitive_log_height_bound
  obtain ⟨D, hd, hD⟩ := divisor_sum_density_loss
  refine ⟨D * C, mul_pos hd (zero_lt_one.trans_le hc), ?_⟩
  intro q σ t hlo hhi
  rw [← sub_add_cancel (2401 / 1000 * (1 - σ)) (1 / 2000)]
  apply hD q _ C _ (by linarith only [hhi]) (zero_le_one.trans hc)
  intro d _
  split_ifs with h
  · let j : Fin d := ⟨d - 1, Nat.pred_lt h.1.ne'⟩
    have he : j.val + 1 = d := Nat.sub_add_cancel h.1
    have hb :=
      hC d j σ (t d) hlo hhi h.2.1
        (by
          rw [he]; exact h.2.2)
    simpa only [he] using hb
  · exact mul_nonneg (zero_le_one.trans hc) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The primitive rectangle bound at power height holds at every conductor after absorbing
small conductors into the fixed-height constant. -/
theorem primitive_power_height_bound :
    ∃ C : ℝ,
      1 ≤ C ∧
        ∀ (M : ℕ) (j : Fin M) (σ t : ℝ),
          73 / 125 ≤ σ →
            σ ≤ 59 / 100 →
            0 ≤ t →
            t + 1 / 4 ≤ ((j.val + 1 : ℕ) : ℝ) ^ (11 / 1400000 : ℝ) →
            primitiveHeightZeros M j σ t ≤
              C * ((j.val + 1 : ℕ) : ℝ) ^ (2401 / 1000 * (1 - σ) - 1 / 2000) := by
  obtain ⟨Q, hQ⟩ := primitive_power_rectangle_saving
  obtain ⟨C, hc, hC⟩ := primitive_height_bound_saving Q (Nat.cast_nonneg Q)
  refine ⟨C, hc, ?_⟩
  intro M j σ t hlo hhi ht hlog
  by_cases h : Q ≤ j.val + 1
  · exact
      (hQ M j h σ t hlo hhi ht hlog).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) hc)
  · have hcast : ((j.val + 1 : ℕ) : ℝ) ≤ Q := Nat.cast_le.mpr (Nat.le_of_not_ge h)
    have hsmall :=
      Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast (α := ℝ).mpr (Nat.succ_pos j.val))
        (by norm_num only : (11 / 1400000 : ℝ) ≤ 1)
    rw [Real.rpow_one] at hsmall
    exact
      (modulus_height_mono M j σ (by linarith only [hhi]) ht
            (by linarith only [hcast, hsmall, hlog] : t ≤ (Q : ℝ))).trans
        (hC M j σ hlo hhi)

/-- For each divisor choose a height below its own power cutoff, or omit
the conductor. The summed initial-strip count preserves the initial density exponent. -/
theorem divisor_power_height_bound :
    ∃ K : ℝ,
      0 < K ∧
        ∀ (q : ℕ) (σ : ℝ) (t : ℕ → ℝ),
          73 / 125 ≤ σ →
            σ ≤ 59 / 100 →
            (∑ d ∈ q.divisors,
                if h : 0 < d ∧ 0 ≤ t d ∧ t d + 1 / 4 ≤ (d : ℝ) ^ (11 / 1400000 : ℝ) then
                  primitiveHeightZeros d ⟨d - 1, Nat.pred_lt h.1.ne'⟩ σ (t d)
                else 0) ≤
              K * (q : ℝ) ^ (2401 / 1000 * (1 - σ)) := by
  obtain ⟨C, hc, hC⟩ := primitive_power_height_bound
  obtain ⟨D, hd, hD⟩ := divisor_sum_density_loss
  refine ⟨D * C, mul_pos hd (zero_lt_one.trans_le hc), ?_⟩
  intro q σ t hlo hhi
  rw [← sub_add_cancel (2401 / 1000 * (1 - σ)) (1 / 2000)]
  apply hD q _ C _ (by linarith only [hhi]) (zero_le_one.trans hc)
  intro d _
  split_ifs with h
  · let j : Fin d := ⟨d - 1, Nat.pred_lt h.1.ne'⟩
    have he : j.val + 1 = d := Nat.sub_add_cancel h.1
    have hb :=
      hC d j σ (t d) hlo hhi h.2.1
        (by
          rw [he]; exact h.2.2)
    simpa only [he] using hb
  · exact mul_nonneg (zero_le_one.trans hc) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- For 73/125 ≤ σ ≤ 117/200 the primitive rectangle count retains the saving 1/2000
up to height d^(1/2000) minus one quarter. The balanced exponent absorbs the height
loss on this shorter interval, and the fixed-height estimate covers small conductors. -/
theorem primitive_lower_power_height_bound :
    ∃ C : ℝ,
      1 ≤ C ∧
        ∀ (M : ℕ) (j : Fin M) (σ t : ℝ),
          73 / 125 ≤ σ →
            σ ≤ 117 / 200 →
            0 ≤ t →
            t + 1 / 4 ≤ ((j.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ) →
            primitiveHeightZeros M j σ t ≤
              C * ((j.val + 1 : ℕ) : ℝ) ^ (2401 / 1000 * (1 - σ) - 1 / 2000) := by
  obtain ⟨Q, hQ⟩ := primitive_power_rectangle_bound (1 / 2000) (by norm_num only)
  obtain ⟨C, hc, hC⟩ := primitive_height_bound_saving Q (Nat.cast_nonneg Q)
  refine ⟨C, hc, ?_⟩
  intro M j σ t hlo hhi ht hlog
  by_cases h : Q ≤ j.val + 1
  · exact
      (hQ M j h σ t hlo (by linarith only [hhi]) ht hlog).trans <|
        le_trans
          (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.succ_pos j.val))
            (by nlinarith only [hhi, sq_nonneg (σ - 117 / 200)]))
          (le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) hc)
  · have hcast : ((j.val + 1 : ℕ) : ℝ) ≤ Q := Nat.cast_le.mpr (Nat.le_of_not_ge h)
    have hsmall :=
      Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast (α := ℝ).mpr (Nat.succ_pos j.val))
        (by norm_num only : (1 / 2000 : ℝ) ≤ 1)
    rw [Real.rpow_one] at hsmall
    exact
      (modulus_height_mono M j σ (by linarith only [hhi]) ht
            (by linarith only [hcast, hsmall, hlog] : t ≤ (Q : ℝ))).trans
        (hC M j σ hlo (by linarith only [hhi]))

/-- For each divisor choose a height below its own power cutoff, or omit
the conductor. On the lower substrip the cutoff is d^(1/2000), and summation over
all conductors dividing the modulus preserves the exponent 2.401(1 - σ). -/
theorem divisor_lower_power_height_bound :
    ∃ K : ℝ,
      0 < K ∧
        ∀ (q : ℕ) (σ : ℝ) (t : ℕ → ℝ),
          73 / 125 ≤ σ →
            σ ≤ 117 / 200 →
            (∑ d ∈ q.divisors,
                if h : 0 < d ∧ 0 ≤ t d ∧ t d + 1 / 4 ≤ (d : ℝ) ^ (1 / 2000 : ℝ) then
                  primitiveHeightZeros d ⟨d - 1, Nat.pred_lt h.1.ne'⟩ σ (t d)
                else 0) ≤
              K * (q : ℝ) ^ (2401 / 1000 * (1 - σ)) := by
  obtain ⟨C, hc, hC⟩ := primitive_lower_power_height_bound
  obtain ⟨D, hd, hD⟩ := divisor_sum_density_loss
  refine ⟨D * C, mul_pos hd (zero_lt_one.trans_le hc), ?_⟩
  intro q σ t hlo hhi
  rw [← sub_add_cancel (2401 / 1000 * (1 - σ)) (1 / 2000)]
  apply hD q _ C _ (by linarith only [hhi]) (zero_le_one.trans hc)
  intro d _
  split_ifs with h
  · let j : Fin d := ⟨d - 1, Nat.pred_lt h.1.ne'⟩
    have he : j.val + 1 = d := Nat.sub_add_cancel h.1
    have hb :=
      hC d j σ (t d) hlo hhi h.2.1
        (by
          rw [he]; exact h.2.2)
    simpa only [he] using hb
  · exact mul_nonneg (zero_le_one.trans hc) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- A uniform constant absorbs small conductors in the actual-height
primitive rectangle estimate, preserving the separate height charge. -/
theorem primitive_left_height_actual_bound :
    ∃ C : ℝ,
      1 ≤ C ∧
        ∀ (M : ℕ) (j : Fin M) (σ t : ℝ),
          17 / 30 ≤ σ →
            σ ≤ 19 / 20 →
            0 ≤ t →
            t + 1 / 5 ≤ (j.val + 1 : ℕ) →
            primitiveHeightZeros M j σ t ≤
              C *
                ((max 1 (t + 1 / 5)) ^ (1 / σ) *
                  ((j.val + 1 : ℕ) : ℝ) ^ (1 / 1000000 + (1 - 2 * (σ - 1 / 2) ^ 2))) := by
  obtain ⟨Q, hQ⟩ := primitive_left_height_actual
  let C := max 1 (familyZeros Q (17 / 30))
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C, hC, ?_⟩
  intro M j σ t hlo hhi ht hcut
  have hσ : 0 < σ := by linarith only [hlo]
  have hsq :=
    pow_le_pow_left₀ (show 0 ≤ σ - 1 / 2 by linarith only [hlo]) (sub_le_sub_right hhi (1 / 2)) 2
  have hpow :
    1 ≤
      (max 1 (t + 1 / 5)) ^ (1 / σ) *
        ((j.val + 1 : ℕ) : ℝ) ^ (1 / 1000000 + (1 - 2 * (σ - 1 / 2) ^ 2)) :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (le_max_left _ _) (div_nonneg zero_le_one hσ.le))
      (Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.succ_pos _)) (by linarith only [hsq]))
  by_cases hj : Q ≤ j.val + 1
  · exact (hQ M j hj σ t hlo hhi ht hcut).trans (le_mul_of_one_le_left (zero_le_one.trans hpow) hC)
  · let k : Fin Q := ⟨j.val, (Nat.lt_succ_self _).trans (lt_of_not_ge hj)⟩
    have htQ : t ≤ (Q : ℝ) :=
      (le_add_of_nonneg_right (by norm_num only : (0 : ℝ) ≤ 1 / 5)).trans
        (hcut.trans (Nat.cast_le.mpr (Nat.le_of_lt (lt_of_not_ge hj))))
    have hs : σ ≤ 1 := by linarith only [hhi]
    calc
      primitiveHeightZeros M j σ t = primitiveHeightZeros Q k σ t := rfl
      _ ≤ familyZeros Q σ := modulusHeight_family Q k σ t hs ht htQ
      _ ≤ familyZeros Q (17 / 30) := family_antitone_sigma Q hlo hs
      _ ≤ C := le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_right (zero_le_one.trans hC) hpow

/-- Retain the actual exponent in the low-height rectangle bound, with one
constant absorbing the finitely many small conductors. -/
theorem primitive_left_height_raw {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ C : ℝ,
      1 ≤ C ∧
        ∀ (M : ℕ) (j : Fin M) (σ t : ℝ),
          17 / 30 ≤ σ →
            σ ≤ 19 / 20 →
            0 ≤ t →
            t + 1 / 5 ≤ ((j.val + 1 : ℕ) : ℝ) ^ δ →
            primitiveHeightZeros M j σ t ≤ C * ((j.val + 1 : ℕ) : ℝ) ^ leftPowerExponent δ σ := by
  obtain ⟨C, hC, hc⟩ := primitive_left_height_actual_bound
  refine ⟨C, hC, ?_⟩
  intro M j σ t hlo hhi ht hcut
  let d := ((j.val + 1 : ℕ) : ℝ)
  have hd : 1 ≤ d := Nat.one_le_cast.mpr (Nat.succ_pos _)
  have hd₀ := zero_lt_one.trans_le hd
  have hσ : 0 < σ := by linarith only [hlo]
  have hT : max 1 (t + 1 / 5) ≤ d ^ δ := max_le (Real.one_le_rpow hd hδ.le) hcut
  have hTd : t + 1 / 5 ≤ d :=
    hcut.trans ((Real.rpow_le_rpow_of_exponent_le hd hδ₁).trans_eq (Real.rpow_one _))
  refine (hc M j σ t hlo hhi ht hTd).trans ?_
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
  refine
    (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (zero_le_one.trans (le_max_left _ _)) hT
            (div_nonneg zero_le_one hσ.le))
          (Real.rpow_nonneg hd₀.le _)).trans_eq
      ?_
  rw [← Real.rpow_mul hd₀.le, ← Real.rpow_add hd₀]
  congr 1
  unfold leftPowerExponent
  ring

/-- Make the left-strip estimate uniform over conductors by absorbing the
finitely many small conductors into one constant. -/
theorem primitive_left_height_of_gap {δ σ₁ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hσ₁ : σ₁ ≤ 59 / 100)
    (hgap : δ * (1 / σ₁) + 1 / 1000000 + (1 - 2 * (σ₁ - 1 / 2) ^ 2) ≤ 30 / 13 * (1 - σ₁)) :
    ∃ C : ℝ,
      1 ≤ C ∧
        ∀ (M : ℕ) (j : Fin M) (σ t : ℝ),
          17 / 30 ≤ σ →
            σ ≤ σ₁ →
            0 ≤ t →
            t + 1 / 5 ≤ ((j.val + 1 : ℕ) : ℝ) ^ δ →
            primitiveHeightZeros M j σ t ≤ C * ((j.val + 1 : ℕ) : ℝ) ^ (30 / 13 * (1 - σ)) := by
  obtain ⟨C, hC, hcount⟩ := primitive_left_height_raw hδ hδ₁
  refine ⟨C, hC, fun M j σ t hlo hhi ht hh ↦ ?_⟩
  apply (hcount M j σ t hlo (hhi.trans (hσ₁.trans (by norm_num only))) ht hh).trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
  exact
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.succ_pos _))
      (left_power_exp_le_of_gap hδ.le hlo hσ₁ hhi hgap)

/-- Bound the primitive zero count on the left strip at every conductor, up to its
power-height cutoff. A single finite family count covers the small conductors. -/
theorem primitive_left_power_height_bound :
    ∃ C : ℝ,
      1 ≤ C ∧
        ∀ (M : ℕ) (j : Fin M) (σ t : ℝ),
          17 / 30 ≤ σ →
            σ ≤ 142513 / 250000 →
            0 ≤ t →
            t + 1 / 5 ≤ ((j.val + 1 : ℕ) : ℝ) ^ (1 / 880 : ℝ) →
            primitiveHeightZeros M j σ t ≤ C * ((j.val + 1 : ℕ) : ℝ) ^ (30 / 13 * (1 - σ)) :=
  primitive_left_height_of_gap (by norm_num only) (by norm_num only) (by norm_num only)
    (by norm_num only)

/-- Sum the left-strip rectangles over the divisors whose chosen heights meet their
individual power cutoffs. The divisor count costs only the prescribed positive exponent η. -/
theorem divisor_left_power_height_bound {δ σ₁ η : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hσ₁ : σ₁ ≤ 59 / 100) (hgap : leftPowerExponent δ σ₁ ≤ 30 / 13 * (1 - σ₁)) (hη : 0 < η) :
    ∃ K : ℝ,
      0 < K ∧
        ∀ (q : ℕ) (σ : ℝ) (t : ℕ → ℝ),
          17 / 30 ≤ σ →
            σ ≤ σ₁ →
            (∑ d ∈ q.divisors,
                if h : 0 < d ∧ 0 ≤ t d ∧ t d + 1 / 5 ≤ (d : ℝ) ^ δ then
                  primitiveHeightZeros d ⟨d - 1, Nat.pred_lt h.1.ne'⟩ σ (t d)
                else 0) ≤
              K * (q : ℝ) ^ (30 / 13 * (1 - σ) + η) := by
  obtain ⟨C, hc, hC⟩ := primitive_left_height_of_gap hδ hδ₁ hσ₁ hgap
  obtain ⟨D, hd, hD⟩ := divisor_sum_density_loss_at hη
  refine ⟨D * C, mul_pos hd (zero_lt_one.trans_le hc), ?_⟩
  intro q σ t hlo hhi
  apply hD q _ C _ (by linarith only [hhi, hσ₁]) (zero_le_one.trans hc)
  intro d _
  split_ifs with h
  · let j : Fin d := ⟨d - 1, Nat.pred_lt h.1.ne'⟩
    have he : j.val + 1 = d := Nat.sub_add_cancel h.1
    have hb :=
      hC d j σ (t d) hlo hhi h.2.1
        (by
          rw [he]; exact h.2.2)
    simpa only [he] using hb
  · exact mul_nonneg (zero_le_one.trans hc) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- At level at most x^(83/200), multiplying the divisor count by the largest
power weight in a strip cell of width 1/1000 leaves a uniform power saving. -/
theorem divisor_log_cell_power :
    ∃ K : ℝ,
      0 < K ∧
        ∀ (q : ℕ) (x σ : ℝ) (t : ℕ → ℝ),
          1 ≤ x →
            (q : ℝ) ≤ x ^ (83 / 200 : ℝ) →
            73 / 125 ≤ σ →
            σ ≤ 59 / 100 →
            (∑ d ∈ q.divisors,
                  if h : 0 < d ∧ 0 ≤ t d ∧ t d + 1 / 4 ≤ Real.log d then
                    primitiveHeightZeros d ⟨d - 1, Nat.pred_lt h.1.ne'⟩ σ (t d)
                  else 0) *
                x ^ (σ + 1 / 1000) ≤
              K * x ^ (1 - 1 / 4000 : ℝ) := by
  obtain ⟨K, hk, hK⟩ := divisor_log_height_bound
  refine ⟨K, hk, ?_⟩
  intro q x σ t hx hq hlo hhi
  let a := 2401 / 1000 * (1 - σ)
  have ha : 0 ≤ a := by
    dsimp only [a]; linarith only [hhi]
  have hp := Real.rpow_le_rpow (Nat.cast_nonneg q) hq ha
  have hx' := zero_lt_one.trans_le hx
  rw [← Real.rpow_mul hx'.le] at hp
  have he : 83 / 200 * a + (σ + 1 / 1000) ≤ 1 - 1 / 4000 := by
    dsimp only [a]
    linarith only [hhi]
  calc
    _ ≤ (K * x ^ (83 / 200 * a)) * x ^ (σ + 1 / 1000) :=
      mul_le_mul_of_nonneg_right ((hK q σ t hlo hhi).trans (mul_le_mul_of_nonneg_left hp hk.le))
        (Real.rpow_nonneg hx'.le _)
    _ = K * x ^ (83 / 200 * a + (σ + 1 / 1000)) := by rw [mul_assoc, ← Real.rpow_add hx']
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx he) hk.le

/-- For levels q ≤ x^(83/200), a lower-strip cell of width 1/800 contributes at most
K x^(1 - 1/5000) after weighting its full rectangle count by the upper real edge.
Each conductor d can use its own height up to d^(1/2000) minus one quarter. -/
theorem divisor_lower_cell_power :
    ∃ K : ℝ,
      0 < K ∧
        ∀ (q : ℕ) (x σ : ℝ) (t : ℕ → ℝ),
          1 ≤ x →
            (q : ℝ) ≤ x ^ (83 / 200 : ℝ) →
            73 / 125 ≤ σ →
            σ ≤ 117 / 200 →
            (∑ d ∈ q.divisors,
                  if h : 0 < d ∧ 0 ≤ t d ∧ t d + 1 / 4 ≤ (d : ℝ) ^ (1 / 2000 : ℝ) then
                    primitiveHeightZeros d ⟨d - 1, Nat.pred_lt h.1.ne'⟩ σ (t d)
                  else 0) *
                x ^ (σ + 1 / 800) ≤
              K * x ^ (1 - 1 / 5000 : ℝ) := by
  obtain ⟨K, hk, hK⟩ := divisor_lower_power_height_bound
  refine ⟨K, hk, ?_⟩
  intro q x σ t hx hq hlo hhi
  let a := 2401 / 1000 * (1 - σ)
  have ha : 0 ≤ a := by
    dsimp only [a]; linarith only [hhi]
  have hp := Real.rpow_le_rpow (Nat.cast_nonneg q) hq ha
  have hx' := zero_lt_one.trans_le hx
  rw [← Real.rpow_mul hx'.le] at hp
  have he : 83 / 200 * a + (σ + 1 / 800) ≤ 1 - 1 / 5000 := by
    dsimp only [a]
    linarith only [hhi]
  calc
    _ ≤ (K * x ^ (83 / 200 * a)) * x ^ (σ + 1 / 800) :=
      mul_le_mul_of_nonneg_right ((hK q σ t hlo hhi).trans (mul_le_mul_of_nonneg_left hp hk.le))
        (Real.rpow_nonneg hx'.le _)
    _ = K * x ^ (83 / 200 * a + (σ + 1 / 800)) := by rw [mul_assoc, ← Real.rpow_add hx']
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx he) hk.le

/-- Filtering the occurrence ledger by divisibility of its conductor sums exactly the
primitive rectangle counts at the selected indices, including all multiplicities. -/
theorem divisor_ledger_card (R n : ℕ) (σ : ℝ) (T : ℕ) :
    (((occurrenceLedger R σ T).filter (fun o ↦ o.1.val + 1 ∣ n)).card : ℝ) =
      ∑ j : Fin R, if j.val + 1 ∣ n then primitiveHeightZeros R j σ T else 0 := by
  classical
  rw [occurrenceLedger, Finset.filter_sigma, Finset.card_sigma, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hd : j.val + 1 ∣ n
  · simp only [hd, ite_true, Finset.filter_true, Finset.card_sigma, Nat.cast_sum,
      primitiveHeightZeros]
    apply Finset.sum_congr rfl
    intro χ _
    split_ifs with hχ hp
    · exact (DirichletL.completedMultiplicityCount_eq_card χ hχ _ _).symm
    all_goals simp only [Finset.card_empty, Nat.cast_zero]
  · simp only [hd, ite_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero]

/-- Filtering a ledger by one conductor counts precisely its primitive rectangles. -/
theorem conductor_fiber_card (R d : ℕ) (σ : ℝ) (T : ℕ) :
    (((occurrenceLedger R σ T).filter (fun o ↦ o.1.val + 1 = d)).card : ℝ) =
      ∑ j : Fin R, if j.val + 1 = d then primitiveHeightZeros R j σ T else 0 := by
  classical
  rw [occurrenceLedger, Finset.filter_sigma, Finset.card_sigma, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hd : j.val + 1 = d
  · simp only [hd, ite_true, Finset.filter_true, Finset.card_sigma, Nat.cast_sum,
      primitiveHeightZeros]
    apply Finset.sum_congr rfl
    intro χ _
    split_ifs with hχ hp
    · exact (DirichletL.completedMultiplicityCount_eq_card χ hχ _ _).symm
    all_goals simp only [Finset.card_empty, Nat.cast_zero]
  · simp only [hd, ite_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero]

/-- The multiplicity of a packet at a fixed conductor is bounded by the primitive
rectangle at that conductor's chosen height. The packet may come from a larger ledger. -/
theorem conductor_packet_card {R L T : ℕ} {σ₀ σ : ℝ} (j : Fin R)
    (S : Finset (FamilyZeroOccurrence R)) (hS : S ⊆ occurrenceLedger R σ₀ L)
    (hr : ∀ o ∈ S, σ ≤ (occurrenceValue o).re)
    (ht : ∀ o ∈ S, o.1 = j → |(occurrenceValue o).im| ≤ T) :
    ((S.filter (fun o ↦ o.1 = j)).card : ℝ) ≤ primitiveHeightZeros R j σ T := by
  classical
  have hsub :
    S.filter (fun o ↦ o.1 = j) ⊆
      (occurrenceLedger R σ T).filter (fun o ↦ o.1.val + 1 = j.val + 1) := by
    intro o ho
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp ho
    exact
      Finset.mem_filter.mpr
        ⟨ledger_filter_subset S hS (Finset.mem_filter.mpr ⟨hs, hr o hs, ht o hs he⟩),
          congrArg (fun k : Fin R ↦ k.val + 1) he⟩
  apply (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
  rw [conductor_fiber_card]
  simpa only [Nat.add_right_cancel_iff, ← Fin.ext_iff, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] using (le_refl (primitiveHeightZeros R j σ T))

/-- Summing the conductor fibers bounds the full multiplicity of a packet by
rectangles with independently chosen natural heights. Only occupied conductors enter. -/
theorem packet_card_le_rectangles {R L : ℕ} {σ₀ σ : ℝ} (T : Fin R → ℕ)
    (S : Finset (FamilyZeroOccurrence R)) (hS : S ⊆ occurrenceLedger R σ₀ L)
    (hr : ∀ o ∈ S, σ ≤ (occurrenceValue o).re) (ht : ∀ o ∈ S, |(occurrenceValue o).im| ≤ T o.1) :
    (S.card : ℝ) ≤ ∑ j ∈ S.image Sigma.fst, primitiveHeightZeros R j σ (T j) := by
  classical
  have hm : ∀ o ∈ S, o.1 ∈ S.image Sigma.fst := fun o ho ↦ Finset.mem_image_of_mem _ ho
  rw [Finset.card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  exact Finset.sum_le_sum fun j _ ↦ conductor_packet_card j S hS hr (fun o ho he ↦ he ▸ ht o ho)

/-- Sum rectangle counts with both height and real threshold depending on conductor. -/
theorem packet_card_le_local_rectangles {R L : ℕ} {σ₀ : ℝ} (τ : Fin R → ℝ) (T : Fin R → ℕ)
    (S : Finset (FamilyZeroOccurrence R)) (hS : S ⊆ occurrenceLedger R σ₀ L)
    (hr : ∀ o ∈ S, τ o.1 ≤ (occurrenceValue o).re)
    (ht : ∀ o ∈ S, |(occurrenceValue o).im| ≤ T o.1) :
    (S.card : ℝ) ≤ ∑ j ∈ S.image Sigma.fst, primitiveHeightZeros R j (τ j) (T j) := by
  classical
  have hm : ∀ o ∈ S, o.1 ∈ S.image Sigma.fst := fun o ho ↦ Finset.mem_image_of_mem _ ho
  rw [Finset.card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro j _
  let U := S.filter (fun o ↦ o.1 = j)
  have hU : U ⊆ occurrenceLedger R σ₀ L := (Finset.filter_subset _ _).trans hS
  have hreal : ∀ o ∈ U, τ j ≤ (occurrenceValue o).re := by
    intro o ho
    obtain ⟨hoS, hej⟩ := Finset.mem_filter.mp ho
    exact hej ▸ hr o hoS
  have hheight : ∀ o ∈ U, o.1 = j → |(occurrenceValue o).im| ≤ T j := by
    intro o ho hej
    exact hej ▸ ht o (Finset.mem_filter.mp ho).1
  have hfilter : U.filter (fun o ↦ o.1 = j) = U :=
    Finset.filter_eq_self.mpr fun o ho ↦ (Finset.mem_filter.mp ho).2
  have h := conductor_packet_card j U hU hreal hheight
  rw [hfilter] at h
  exact h

/-- A packet cut out of a larger occurrence ledger is bounded by the
family rectangle at the smaller conductor and height cutoffs. The map on
occupied conductors preserves each complete multiplicity count. -/
theorem packet_card_le_family_rect {R L D J : ℕ} {σ₀ σ : ℝ} (S : Finset (FamilyZeroOccurrence R))
    (hS : S ⊆ occurrenceLedger R σ₀ L) (hd : ∀ o ∈ S, o.1.val + 1 ≤ D)
    (hr : ∀ o ∈ S, σ ≤ (occurrenceValue o).re) (ht : ∀ o ∈ S, |(occurrenceValue o).im| ≤ J) :
    (S.card : ℝ) ≤ familyNatZeros D σ J := by
  classical
  let I := S.image Sigma.fst
  let f (j : I) : Fin D :=
    ⟨j.val.val, by
      obtain ⟨o, ho, he⟩ := Finset.mem_image.mp j.property
      exact Nat.lt_of_succ_le (he ▸ hd o ho)⟩
  have hi : Function.Injective f := by
    intro j k h
    apply Subtype.ext
    exact Fin.ext (congrArg (fun j : Fin D ↦ j.val) h)
  have h := packet_card_le_rectangles (fun _ ↦ J) S hS hr (fun o ho ↦ ht o ho)
  apply h.trans
  change (∑ j ∈ I, primitiveHeightZeros R j σ J) ≤ _
  rw [← Finset.sum_attach I (fun j ↦ primitiveHeightZeros R j σ J)]
  change _ ≤ ∑ j : Fin D, primitiveHeightZeros D j σ J
  apply Finset.sum_le_sum_of_injOn f (fun _ _ _ _ hEq ↦ hi hEq) (fun _ _ ↦ Finset.mem_univ _)
  · intro j _
    rfl
  · intro j _ _
    unfold primitiveHeightZeros
    apply Finset.sum_nonneg
    intro χ _
    split_ifs with hχ _
    · exact DirichletL.completedZeroCount_nonneg χ hχ _ _
    all_goals exact le_rfl

/-- Keep the height dependence of the fourth-radius Jensen logarithm. -/
private theorem rectangle_linear_height_sharp {q J : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {σ : ℝ} (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1)
    (hJ : 0 < J) :
    DirichletL.completedZeroCount χ hχ σ J ≤
      4 * (J : ℝ) * (Real.log (max 2 ((q : ℝ) * (4 * J + 15))) / Real.log (30 / 29)) := by
  classical
  let Z :=
    DirichletL.completedZerosInRectangle χ hχ ((σ : ℂ) - J * Complex.I) ((1 : ℂ) + J * Complex.I)
  have hj : 1 ≤ (J : ℝ) := by exact_mod_cast hJ
  have hz (ρ : ℂ) (hρ : ρ ∈ Z) :=
    (DirichletL.mem_completedZeroCountRegion_iff hhi (Nat.cast_nonneg J)).mp hρ
  have hw :=
    wide_window_order_le hq hχ Z (T := (J : ℝ) + 1 / 4) hlo hhi
      (by linarith only [hj] : (1 / 4 : ℝ) ≤ J)
      (fun ρ hρ ↦
        ⟨(hz ρ hρ).1, (hz ρ hρ).2.1,
          add_le_add_left (abs_le.mpr ⟨(hz ρ hρ).2.2.1, (hz ρ hρ).2.2.2.1⟩) _, (hz ρ hρ).2.2.2.2⟩)
      0
  have hf : Z.filter (fun ρ : ℂ ↦ |ρ.im - 0| ≤ (J : ℝ)) = Z :=
    Finset.filter_eq_self.mpr
      (fun ρ hρ ↦ by
        simpa only [sub_zero] using
          (abs_le.mpr ⟨(hz ρ hρ).2.2.1, (hz ρ hρ).2.2.2.1⟩ : |ρ.im| ≤ (J : ℝ)))
  rw [hf, ← Nat.cast_ofNat (R := ℝ) (n := 4), ← Nat.cast_mul, Nat.ceil_natCast, Nat.cast_mul,
    Nat.cast_ofNat] at hw
  apply hw.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg zero_le_four (Nat.cast_nonneg _))
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num only)).le
  apply Real.log_le_log (mul_pos zero_lt_two (zero_lt_one.trans_le (le_max_left _ _)))
  rw [mul_max_of_nonneg _ _ (by norm_num only)]
  apply max_le
  · exact (by norm_num only : (2 : ℝ) * 1 = 2).le.trans (le_max_left _ _)
  · apply le_max_of_le_right
    nlinarith only [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]

/-- Use the same height-dependent logarithm for the fifth-radius Jensen bound. -/
theorem left_rectangle_linear_height_sharp {q J : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {σ : ℝ} (hlo : 17 / 30 ≤ σ) (hhi : σ ≤ 1)
    (hJ : 0 < J) :
    DirichletL.completedZeroCount χ hχ σ J ≤
      5 * (J : ℝ) * (Real.log (max 2 ((q : ℝ) * (4 * J + 15))) / Real.log (30 / 29)) := by
  classical
  let Z :=
    DirichletL.completedZerosInRectangle χ hχ ((σ : ℂ) - J * Complex.I) ((1 : ℂ) + J * Complex.I)
  have hz (ρ : ℂ) (hρ : ρ ∈ Z) :=
    (DirichletL.mem_completedZeroCountRegion_iff hhi (Nat.cast_nonneg J)).mp hρ
  have hw :=
    fifth_window_order_le hq hχ Z (T := (J : ℝ) + 1 / 5) hlo hhi hJ
      (fun ρ hρ ↦
        ⟨(hz ρ hρ).1, (hz ρ hρ).2.1,
          add_le_add_left (abs_le.mpr ⟨(hz ρ hρ).2.2.1, (hz ρ hρ).2.2.2.1⟩) _, (hz ρ hρ).2.2.2.2⟩)
  have hf : Z.filter (fun ρ : ℂ ↦ |ρ.im| ≤ (J : ℝ)) = Z :=
    Finset.filter_eq_self.mpr
      (fun ρ hρ ↦ by exact (abs_le.mpr ⟨(hz ρ hρ).2.2.1, (hz ρ hρ).2.2.2.1⟩ : |ρ.im| ≤ (J : ℝ)))
  rw [hf] at hw
  apply hw.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num only) (Nat.cast_nonneg _))
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num only)).le
  apply Real.log_le_log (mul_pos zero_lt_two (zero_lt_one.trans_le (le_max_left _ _)))
  rw [mul_max_of_nonneg _ _ (by norm_num only)]
  apply max_le
  · exact (by norm_num only : (2 : ℝ) * 1 = 2).le.trans (le_max_left _ _)
  · apply le_max_of_le_right
    nlinarith only [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]

/-- The height margin increases the Jensen logarithm by at most one fiftieth. -/
private theorem half_height_log_le {q J : ℕ} (hq : 1 ≤ q) (hJ : 0 < J) :
    2 * Real.log (max 2 ((q : ℝ) * (4 * J + 16))) ≤
      51 / 25 * Real.log (max 2 ((q : ℝ) * (4 * J + 15))) := by
  let A := max 2 ((q : ℝ) * (4 * J + 15))
  let B := max 2 ((q : ℝ) * (4 * J + 16))
  have hq₁ : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hJ₁ : (1 : ℝ) ≤ J := Nat.one_le_cast.mpr hJ
  have hA : 19 ≤ A := by
    apply le_max_of_le_right
    nlinarith only [hq₁, hJ₁, mul_nonneg (sub_nonneg.mpr hq₁) (sub_nonneg.mpr hJ₁)]
  have hB : 0 < B := lt_of_lt_of_le (by norm_num only) (le_max_left _ _)
  have hBA : B ≤ 20 / 19 * A := by
    apply max_le
    · linarith only [hA]
    · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right 2 _) (by norm_num only))
      nlinarith only [mul_nonneg (sub_nonneg.mpr hJ₁) (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have hratio : (0 : ℝ) < 20 / 19 := by norm_num only
  have hpow :=
    Real.log_le_log (pow_pos hratio 50) ((by norm_num only : (20 / 19 : ℝ) ^ 50 ≤ 19).trans hA)
  rw [Real.log_pow, Nat.cast_ofNat] at hpow
  have hlog := Real.log_le_log hB hBA
  rw [Real.log_mul hratio.ne' (show A ≠ 0 by linarith only [hA])] at hlog
  change 2 * Real.log B ≤ 51 / 25 * Real.log A
  linarith only [hpow, hlog]

/-- Cover the right strip by half-radius Jensen windows and keep the common
height-dependent logarithm with cost at most 51/25 times the unit-height Jensen bound. -/
private theorem half_rectangle_height {q J : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {σ : ℝ} (hlo : 16 / 25 ≤ σ) (hhi : σ ≤ 1) (hJ : 0 < J) :
    DirichletL.completedZeroCount χ hχ σ J ≤
      51 / 25 * (J : ℝ) * (Real.log (max 2 ((q : ℝ) * (4 * J + 15))) / Real.log (30 / 29)) := by
  classical
  let Z :=
    DirichletL.completedZerosInRectangle χ hχ ((σ : ℂ) - J * Complex.I) ((1 : ℂ) + J * Complex.I)
  have hz (ρ : ℂ) (hρ : ρ ∈ Z) :=
    (DirichletL.mem_completedZeroCountRegion_iff hhi (Nat.cast_nonneg J)).mp hρ
  have ht (ρ : ℂ) (hρ : ρ ∈ Z) : |ρ.im| ≤ (J : ℝ) := abs_le.mpr ⟨(hz ρ hρ).2.2.1, (hz ρ hρ).2.2.2.1⟩
  have hw :=
    half_window_order_le hq hχ Z (T := (J : ℝ) + 1 / 2) hlo hhi hJ
      (fun ρ hρ ↦ ⟨(hz ρ hρ).1, (hz ρ hρ).2.1, add_le_add_left (ht ρ hρ) _, (hz ρ hρ).2.2.2.2⟩)
  rw [Finset.filter_eq_self.mpr ht, mul_max_of_nonneg _ _ (by norm_num only)] at hw
  have he : 2 * (2 * (q : ℝ) * (2 + ((J : ℝ) + 1 / 2) + 3 / 2)) = (q : ℝ) * (4 * J + 16) := by ring
  rw [he, mul_one] at hw
  have hb :=
    div_le_div_of_nonneg_right (half_height_log_le hq.le hJ)
      (Real.log_pos (by norm_num only : (1 : ℝ) < 30 / 29)).le
  apply hw.trans
  convert mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg J) using 1 <;>
    simp only [div_eq_mul_inv] <;>
    ring

/-- The unit-window margin increases the reference logarithm by at most one twentieth. -/
private theorem unit_height_log_le {q J : ℕ} (hq : 1 ≤ q) (hJ : 0 < J) :
    Real.log (max 2 ((q : ℝ) * (4 * J + 18))) ≤
      21 / 20 * Real.log (max 2 ((q : ℝ) * (4 * J + 15))) := by
  let A := max 2 ((q : ℝ) * (4 * J + 15))
  let B := max 2 ((q : ℝ) * (4 * J + 18))
  have hq₁ : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hJ₁ : (1 : ℝ) ≤ J := Nat.one_le_cast.mpr hJ
  have hA : 19 ≤ A := by
    apply le_max_of_le_right
    nlinarith only [hq₁, hJ₁, mul_nonneg (sub_nonneg.mpr hq₁) (sub_nonneg.mpr hJ₁)]
  have hB : 0 < B := lt_of_lt_of_le (by norm_num only) (le_max_left _ _)
  have hBA : B ≤ 22 / 19 * A := by
    apply max_le
    · linarith only [hA]
    · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right 2 _) (by norm_num only))
      nlinarith only [mul_nonneg (sub_nonneg.mpr hJ₁) (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have hratio : (0 : ℝ) < 22 / 19 := by norm_num only
  have hpow :=
    Real.log_le_log (pow_pos hratio 20) ((by norm_num only : (22 / 19 : ℝ) ^ 20 ≤ 19).trans hA)
  rw [Real.log_pow, Nat.cast_ofNat] at hpow
  have hlog := Real.log_le_log hB hBA
  rw [Real.log_mul hratio.ne' (show A ≠ 0 by linarith only [hA])] at hlog
  change Real.log B ≤ 21 / 20 * Real.log A
  linarith only [hpow, hlog]

/-- Count the far-right strip at cost 21/20 times the common unit-height bound. -/
private theorem unit_rectangle_height {q J : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {σ : ℝ} (hlo : 19 / 20 ≤ σ) (hhi : σ ≤ 1) (hJ : 0 < J) :
    DirichletL.completedZeroCount χ hχ σ J ≤
      21 / 20 * (J : ℝ) * (Real.log (max 2 ((q : ℝ) * (4 * J + 15))) / Real.log (30 / 29)) := by
  classical
  let Z :=
    DirichletL.completedZerosInRectangle χ hχ ((σ : ℂ) - J * Complex.I) ((1 : ℂ) + J * Complex.I)
  have hz (ρ : ℂ) (hρ : ρ ∈ Z) :=
    (DirichletL.mem_completedZeroCountRegion_iff hhi (Nat.cast_nonneg J)).mp hρ
  have ht (ρ : ℂ) (hρ : ρ ∈ Z) : |ρ.im| ≤ (J : ℝ) := abs_le.mpr ⟨(hz ρ hρ).2.2.1, (hz ρ hρ).2.2.2.1⟩
  have hw :=
    unit_window_order_le hq hχ Z (T := (J : ℝ) + 1) hlo hhi hJ
      (fun ρ hρ ↦ ⟨(hz ρ hρ).1, (hz ρ hρ).2.1, add_le_add_left (ht ρ hρ) _, (hz ρ hρ).2.2.2.2⟩)
  rw [Finset.filter_eq_self.mpr ht, mul_max_of_nonneg _ _ (by norm_num only)] at hw
  have he : 2 * (2 * (q : ℝ) * (2 + ((J : ℝ) + 1) + 3 / 2)) = (q : ℝ) * (4 * J + 18) := by ring
  rw [he, mul_one] at hw
  have hb :=
    div_le_div_of_nonneg_right (unit_height_log_le hq.le hJ)
      (Real.log_pos (by norm_num only : (1 : ℝ) < 30 / 29)).le
  apply hw.trans
  convert mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg J) using 1 <;>
    simp only [div_eq_mul_inv] <;>
    ring

/-- At positive integral height, the older product logarithm dominates the Jensen logarithm. -/
private theorem height_log_le_product {q J : ℕ} (hq : 1 ≤ q) (hJ : 0 < J) :
    Real.log (max 2 ((q : ℝ) * (4 * J + 15))) ≤ Real.log (19 * (q : ℝ) * J) := by
  have hq₁ : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hJ₁ : (1 : ℝ) ≤ J := Nat.one_le_cast.mpr hJ
  apply Real.log_le_log (lt_of_lt_of_le (by norm_num only) (le_max_left _ _))
  apply max_le
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hq₁) (sub_nonneg.mpr hJ₁), hq₁, hJ₁]
  · nlinarith only [mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) (sub_nonneg.mpr hJ₁)]

/-- At positive integral height J the multiplicity of a nonprincipal character's
initial-strip zeros is bounded by four J times a logarithm of conductor times height.
The wide Jensen window centered at zero contains the whole rectangle. -/
theorem rectangle_linear_height {q J : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {σ : ℝ} (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1) (hJ : 0 < J) :
    DirichletL.completedZeroCount χ hχ σ J ≤
      4 * (J : ℝ) * (Real.log (19 * (q : ℝ) * J) / Real.log (30 / 29)) := by
  apply (rectangle_linear_height_sharp hq hχ hlo hhi hJ).trans
  exact
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (height_log_le_product hq.le hJ)
        (Real.log_pos (by norm_num only)).le)
      (mul_nonneg zero_le_four (Nat.cast_nonneg _))

/-- Bound one character rectangle on the left strip using fifth-radius Jensen windows. -/
theorem left_rectangle_linear_height {q J : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {σ : ℝ} (hlo : 17 / 30 ≤ σ) (hhi : σ ≤ 1) (hJ : 0 < J) :
    DirichletL.completedZeroCount χ hχ σ J ≤
      5 * (J : ℝ) * (Real.log (19 * (q : ℝ) * J) / Real.log (30 / 29)) := by
  apply (left_rectangle_linear_height_sharp hq hχ hlo hhi hJ).trans
  exact
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (height_log_le_product hq.le hJ)
        (Real.log_pos (by norm_num only)).le)
      (mul_nonneg (by norm_num only) (Nat.cast_nonneg _))

/-- At every conductor, summing the uniform rectangle estimate over its characters
costs at most the totient of that conductor. The bound includes multiplicities
and holds throughout the strip from 73/125 to one at every positive integer height. -/
theorem primitive_linear_height {M J : ℕ} (j : Fin M) {σ : ℝ} (hlo : 73 / 125 ≤ σ) (hhi : σ ≤ 1)
    (hJ : 0 < J) :
    let d := j.val + 1
    primitiveHeightZeros M j σ J ≤
      (d.totient : ℝ) * (4 * (J : ℝ) * (Real.log (19 * (d : ℝ) * J) / Real.log (30 / 29))) := by
  classical
  intro d
  let B := 4 * (J : ℝ) * (Real.log (19 * (d : ℝ) * J) / Real.log (30 / 29))
  have hd : 0 < d := Nat.succ_pos _
  have h₁ : 1 ≤ 19 * (d : ℝ) * J := by
    calc
      1 ≤ 19 * (1 : ℝ) * 1 := by norm_num only
      _ ≤ _ := by gcongr <;> exact_mod_cast ‹_›
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg zero_le_four (Nat.cast_nonneg _))
      (div_nonneg (Real.log_nonneg h₁) (Real.log_pos (by norm_num only)).le)
  have hc : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  unfold primitiveHeightZeros
  calc
    _ ≤ ∑ _χ : DirichletCharacter ℂ d, B := by
      apply Finset.sum_le_sum
      intro χ _
      split_ifs with hχ hp
      · have hq : 1 < d := by
          by_contra! h
          have he : d = 1 := Nat.le_antisymm h hd
          have hi : Subsingleton (DirichletCharacter ℂ d) := he ▸ inferInstance
          exact hχ (Subsingleton.elim _ _)
        exact rectangle_linear_height hq hχ hlo hhi hJ
      all_goals exact hB
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]

/-- The number of primitive nonprincipal characters at conductor d.
These are precisely the characters contributing to the primitive height ledger. -/
noncomputable def primitiveHeightCharacterCount (d : ℕ) : ℕ := by
  classical exact (Finset.univ.filter fun χ : DirichletCharacter ℂ d ↦ χ ≠ 1 ∧ χ.IsPrimitive).card

/-- Restricting the character count to primitive nonprincipal characters
can only reduce the totient bound. -/
theorem primitive_height_character_count_le (d : ℕ) [NeZero d] :
    primitiveHeightCharacterCount d ≤ d.totient := by
  classical
  unfold primitiveHeightCharacterCount
  exact
    (Finset.card_filter_le _ _).trans_eq
      (by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity])

/-- Sum a uniform character-rectangle estimate over the contributing primitive characters. -/
private theorem primitive_height_of_character {M J : ℕ} (j : Fin M) {σ B : ℝ}
    (hcount :
      ∀ {χ : DirichletCharacter ℂ (j.val + 1)} (hχ : χ ≠ 1),
        1 < j.val + 1 → DirichletL.completedZeroCount χ hχ σ J ≤ B) :
    primitiveHeightZeros M j σ J ≤ (primitiveHeightCharacterCount (j.val + 1) : ℝ) * B := by
  classical
  let d := j.val + 1
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ d, if χ ≠ 1 ∧ χ.IsPrimitive then B else 0 := by
      unfold primitiveHeightZeros
      apply Finset.sum_le_sum
      intro χ _
      by_cases hχ : χ ≠ 1
      · by_cases hp : χ.IsPrimitive
        · simp only [dite_eq_left hχ, dite_eq_left hp, ite_eq_left (And.intro hχ hp)]
          have hd : 1 < d := by
            by_contra! h
            have he : d = 1 := Nat.le_antisymm h (Nat.succ_pos _)
            have hs : Subsingleton (DirichletCharacter ℂ d) := he ▸ inferInstance
            exact hχ (Subsingleton.elim _ _)
          exact hcount hχ hd
        · rw [dite_eq_left hχ, dite_eq_right hp, ite_eq_right (fun h ↦ hp h.2)]
      · rw [dite_eq_right hχ, ite_eq_right (fun h ↦ hχ h.1)]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl

/-- Sum the fifth-radius rectangle bound over precisely the contributing characters. -/
theorem left_primitive_height_exact {M J : ℕ} (j : Fin M) {σ : ℝ} (hlo : 17 / 30 ≤ σ) (hhi : σ ≤ 1)
    (hJ : 0 < J) :
    let d := j.val + 1
    primitiveHeightZeros M j σ J ≤
      (primitiveHeightCharacterCount d : ℝ) *
        (5 * (J : ℝ) * (Real.log (19 * (d : ℝ) * J) / Real.log (30 / 29))) :=
  primitive_height_of_character j (fun hχ hd ↦ left_rectangle_linear_height hd hχ hlo hhi hJ)

/-- Sum the fourth-radius rectangle bound over precisely the contributing characters. -/
theorem right_primitive_height_exact {M J : ℕ} (j : Fin M) {σ : ℝ} (hlo : 73 / 125 ≤ σ)
    (hhi : σ ≤ 1) (hJ : 0 < J) :
    let d := j.val + 1
    primitiveHeightZeros M j σ J ≤
      (primitiveHeightCharacterCount d : ℝ) *
        (4 * (J : ℝ) * (Real.log (19 * (d : ℝ) * J) / Real.log (30 / 29))) :=
  primitive_height_of_character j (fun hχ hd ↦ rectangle_linear_height hd hχ hlo hhi hJ)

/-- Sum the fifth-radius rectangle bound over precisely the contributing characters. -/
theorem left_primitive_height_sharp {M J : ℕ} (j : Fin M) {σ : ℝ} (hlo : 17 / 30 ≤ σ) (hhi : σ ≤ 1)
    (hJ : 0 < J) :
    let d := j.val + 1
    primitiveHeightZeros M j σ J ≤
      (primitiveHeightCharacterCount d : ℝ) *
        (5 * (J : ℝ) * (Real.log (max 2 ((d : ℝ) * (4 * J + 15))) / Real.log (30 / 29))) :=
  primitive_height_of_character j (fun hχ hd ↦ left_rectangle_linear_height_sharp hd hχ hlo hhi hJ)

/-- Sum the fourth-radius rectangle bound over precisely the contributing characters. -/
theorem right_primitive_height_sharp {M J : ℕ} (j : Fin M) {σ : ℝ} (hlo : 73 / 125 ≤ σ)
    (hhi : σ ≤ 1) (hJ : 0 < J) :
    let d := j.val + 1
    primitiveHeightZeros M j σ J ≤
      (primitiveHeightCharacterCount d : ℝ) *
        (4 * (J : ℝ) * (Real.log (max 2 ((d : ℝ) * (4 * J + 15))) / Real.log (30 / 29))) :=
  primitive_height_of_character j (fun hχ hd ↦ rectangle_linear_height_sharp hd hχ hlo hhi hJ)

/-- Count the right strip using 51/25 times the common Jensen cost per unit height. -/
theorem half_primitive_height_sharp {M J : ℕ} (j : Fin M) {σ : ℝ} (hlo : 16 / 25 ≤ σ) (hhi : σ ≤ 1)
    (hJ : 0 < J) :
    let d := j.val + 1
    primitiveHeightZeros M j σ J ≤
      (primitiveHeightCharacterCount d : ℝ) *
        (51 / 25 * (J : ℝ) * (Real.log (max 2 ((d : ℝ) * (4 * J + 15))) / Real.log (30 / 29))) :=
  primitive_height_of_character j (fun hχ hd ↦ half_rectangle_height hd hχ hlo hhi hJ)

/-- Sum the unit-window estimate over the contributing primitive characters. -/
theorem unit_primitive_height_sharp {M J : ℕ} (j : Fin M) {σ : ℝ} (hlo : 19 / 20 ≤ σ) (hhi : σ ≤ 1)
    (hJ : 0 < J) :
    let d := j.val + 1
    primitiveHeightZeros M j σ J ≤
      (primitiveHeightCharacterCount d : ℝ) *
        (21 / 20 * (J : ℝ) * (Real.log (max 2 ((d : ℝ) * (4 * J + 15))) / Real.log (30 / 29))) :=
  primitive_height_of_character j (fun hχ hd ↦ unit_rectangle_height hd hχ hlo hhi hJ)

/-- Select the Jensen coefficient for a real-part threshold in the supported strips. -/
noncomputable def jensenHeightFactor (σ : ℝ) : ℝ :=
  if 19 / 20 ≤ σ then 21 / 20 else if 16 / 25 ≤ σ then 51 / 25 else if 73 / 125 ≤ σ then 4 else 5

/-- The selected coefficient is nonnegative and at most the left-strip coefficient. -/
theorem jensenHeightFactor_mem (σ : ℝ) : jensenHeightFactor σ ∈ Set.Icc (0 : ℝ) 5 := by
  unfold jensenHeightFactor
  split_ifs <;> norm_num only [Set.mem_Icc, and_self]

/-- Count a nonprincipal character's rectangle at the coefficient selected by its real threshold. -/
theorem rectangle_height_by_strip {q J : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {σ : ℝ} (hlo : 17 / 30 ≤ σ) (hhi : σ ≤ 1) (hJ : 0 < J) :
    DirichletL.completedZeroCount χ hχ σ J ≤
      jensenHeightFactor σ * (J : ℝ) *
        (Real.log (max 2 ((q : ℝ) * (4 * J + 15))) / Real.log (30 / 29)) := by
  by_cases hu : (19 / 20 : ℝ) ≤ σ
  · simpa only [jensenHeightFactor, ite_eq_left hu] using unit_rectangle_height hq hχ hu hhi hJ
  by_cases hf : (16 / 25 : ℝ) ≤ σ
  · simpa only [jensenHeightFactor, ite_eq_right hu, ite_eq_left hf] using
      half_rectangle_height hq hχ hf hhi hJ
  by_cases hr : (73 / 125 : ℝ) ≤ σ
  · simpa only [jensenHeightFactor, ite_eq_right hu, ite_eq_right hf, ite_eq_left hr] using
      rectangle_linear_height_sharp hq hχ hr hhi hJ
  simpa only [jensenHeightFactor, ite_eq_right hu, ite_eq_right hf, ite_eq_right hr] using
    left_rectangle_linear_height_sharp hq hχ hlo hhi hJ

/-- Count all primitive characters at the same real threshold using the selected coefficient. -/
theorem primitive_height_by_strip {M J : ℕ} (j : Fin M) {σ : ℝ} (hlo : 17 / 30 ≤ σ) (hhi : σ ≤ 1)
    (hJ : 0 < J) :
    let d := j.val + 1
    primitiveHeightZeros M j σ J ≤
      (primitiveHeightCharacterCount d : ℝ) *
        (jensenHeightFactor σ * (J : ℝ) *
          (Real.log (max 2 ((d : ℝ) * (4 * J + 15))) / Real.log (30 / 29))) :=
  primitive_height_of_character j (fun hχ hd ↦ rectangle_height_by_strip hd hχ hlo hhi hJ)

/-- Sum the fifth-radius rectangle bound over all primitive characters of a conductor. -/
theorem left_primitive_linear_height {M J : ℕ} (j : Fin M) {σ : ℝ} (hlo : 17 / 30 ≤ σ) (hhi : σ ≤ 1)
    (hJ : 0 < J) :
    let d := j.val + 1
    primitiveHeightZeros M j σ J ≤
      (d.totient : ℝ) * (5 * (J : ℝ) * (Real.log (19 * (d : ℝ) * J) / Real.log (30 / 29))) := by
  intro d
  have : NeZero d := ⟨(Nat.succ_pos j.val).ne'⟩
  have hB : 0 ≤ 5 * (J : ℝ) * (Real.log (19 * (d : ℝ) * J) / Real.log (30 / 29)) := by
    have hbase : 1 ≤ 19 * (d : ℝ) * J :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num only) (Nat.one_le_cast.mpr (Nat.succ_pos _)))
        (Nat.one_le_cast.mpr hJ)
    exact
      mul_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _))
        (div_nonneg (Real.log_nonneg hbase) (Real.log_pos (by norm_num only)).le)
  exact
    (left_primitive_height_exact j hlo hhi hJ).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (primitive_height_character_count_le d)) hB)

/-- For a positive conductor and positive height, nineteen times their
product is a valid logarithm argument. Apply this to both packets and dyadic bands. -/
private theorem packet_log_arg_pos {D H : ℝ} (hD : 0 < D) (hH : 0 < H) : 0 < 19 * D * H := by
  exact mul_pos (mul_pos (by norm_num only) hD) hH

/-- Up to any dyadic height, a packet supported on the conductor indices I has linear
cumulative count. Each represented character costs a single common logarithmic factor. -/
theorem packet_linear_height {R L J : ℕ} {σ₀ D : ℝ} (S : Finset (FamilyZeroOccurrence R))
    (I : Finset (Fin R)) (hS : S ⊆ occurrenceLedger R σ₀ L)
    (hlo : ∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) (hI : ∀ o ∈ S, o.1 ∈ I)
    (hD : ∀ i ∈ I, ((i.val + 1 : ℕ) : ℝ) ≤ D) (hJ : 0 < J)
    (ht : ∀ o ∈ S, |(occurrenceValue o).im| ≤ J) :
    (S.card : ℝ) ≤
      (∑ i ∈ I, ((i.val + 1).totient : ℝ)) *
        (4 * (J : ℝ) * (Real.log (19 * D * J) / Real.log (30 / 29))) := by
  classical
  apply (packet_card_le_rectangles (fun _ ↦ J) S hS hlo ht).trans
  rw [Finset.sum_mul]
  apply
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hI) (fun i _ _ ↦ ?_)).trans
  · apply Finset.sum_le_sum
    intro i hi
    apply
      (primitive_linear_height i (by norm_num only : (73 / 125 : ℝ) ≤ 73 / 125) (by norm_num only)
          hJ).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg zero_le_four (Nat.cast_nonneg _))
    apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num only)).le
    apply
      Real.log_le_log (packet_log_arg_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (Nat.cast_pos.mpr hJ))
    gcongr
    exact hD i hi
  · unfold primitiveHeightZeros
    apply Finset.sum_nonneg
    intro χ _
    split_ifs
    · unfold DirichletL.completedZeroCount DirichletL.completedMultiplicityCount
      exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    all_goals exact le_rfl

/-- Bound a left-strip packet by the conductor totient mass times the common height factor. -/
theorem left_packet_linear_height {R L J : ℕ} {σ₀ D : ℝ} (S : Finset (FamilyZeroOccurrence R))
    (I : Finset (Fin R)) (hS : S ⊆ occurrenceLedger R σ₀ L)
    (hlo : ∀ o ∈ S, 17 / 30 ≤ (occurrenceValue o).re) (hI : ∀ o ∈ S, o.1 ∈ I)
    (hD : ∀ i ∈ I, ((i.val + 1 : ℕ) : ℝ) ≤ D) (hJ : 0 < J)
    (ht : ∀ o ∈ S, |(occurrenceValue o).im| ≤ J) :
    (S.card : ℝ) ≤
      (∑ i ∈ I, ((i.val + 1).totient : ℝ)) *
        (5 * (J : ℝ) * (Real.log (19 * D * J) / Real.log (30 / 29))) := by
  classical
  apply (packet_card_le_rectangles (fun _ ↦ J) S hS hlo ht).trans
  rw [Finset.sum_mul]
  apply
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hI) (fun i _ _ ↦ ?_)).trans
  · apply Finset.sum_le_sum
    intro i hi
    apply (left_primitive_linear_height i (σ := 17 / 30) le_rfl (by norm_num only) hJ).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num only) (Nat.cast_nonneg _))
    apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num only)).le
    apply
      Real.log_le_log (packet_log_arg_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (Nat.cast_pos.mpr hJ))
    gcongr
    exact hD i hi
  · unfold primitiveHeightZeros
    apply Finset.sum_nonneg
    intro χ _
    split_ifs
    · unfold DirichletL.completedZeroCount DirichletL.completedMultiplicityCount
      exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    all_goals exact le_rfl

/-- A finite packet up to J dyadic bins costs at most its total conductor totient
times J, a logarithm of the conductor-height product, and the largest power weight.
The bound is uniform in the ledger cutoff and retains zero multiplicities. -/
theorem packet_linear_weight {R L J : ℕ} {σ₀ D x γ : ℝ} (S : Finset (FamilyZeroOccurrence R))
    (I : Finset (Fin R)) (hS : S ⊆ occurrenceLedger R σ₀ L) (hx : 1 ≤ x) (hD₁ : 1 ≤ D)
    (hlo : ∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) (hhi : ∀ o ∈ S, (occurrenceValue o).re ≤ γ)
    (hI : ∀ o ∈ S, o.1 ∈ I) (hD : ∀ i ∈ I, ((i.val + 1 : ℕ) : ℝ) ≤ D)
    (ht : ∀ o ∈ S, Analysis.quadraticHeightBin (occurrenceValue o).im < J) :
    ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
      3 *
        ((∑ i ∈ I, ((i.val + 1).totient : ℝ)) *
          (8 * (Real.log (19 * D * 2 ^ J) / Real.log (30 / 29)))) *
        J *
        x ^ γ := by
  classical
  apply
    left_zero_sum_of_linear_count S J hx
      (fun o ho ↦ (by norm_num only : (1 / 2 : ℝ) ≤ 73 / 125).trans (hlo o ho)) hhi ht
  intro j hj
  let U := S.filter (fun o ↦ |(occurrenceValue o).im| ≤ (2 ^ (j + 1) : ℕ))
  have hs := Finset.filter_subset (fun o ↦ |(occurrenceValue o).im| ≤ (2 ^ (j + 1) : ℕ)) S
  have h :=
    packet_linear_height U I (hs.trans hS) (fun o ho ↦ hlo o (hs ho)) (fun o ho ↦ hI o (hs ho)) hD
      (pow_pos (by decide : 0 < 2) (j + 1)) (fun _ ho ↦ (Finset.mem_filter.mp ho).2)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  apply h.trans
  have hpow := pow_le_pow_right₀ (by norm_num only : (1 : ℝ) ≤ 2) hj
  have hlog :=
    Real.log_le_log (packet_log_arg_pos (zero_lt_one.trans_le hD₁) (pow_pos zero_lt_two _))
      (mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num only) (zero_le_one.trans hD₁)))
  calc
    _ ≤
        (∑ i ∈ I, ((i.val + 1).totient : ℝ)) *
          (4 * 2 ^ (j + 1) * (Real.log (19 * D * 2 ^ J) / Real.log (30 / 29))) :=
      by gcongr
    _ = _ := by
      rw [pow_succ]; ring

/-- If all represented conductors divide n and are at most D, their totients sum
to at most D times the number of divisors. The conductor index is injective. -/
theorem packet_totient_mass_le {R n : ℕ} (S : Finset (FamilyZeroOccurrence R)) {D : ℝ} (hn : 0 < n)
    (hD : 0 ≤ D) (hd : ∀ o ∈ S, o.1.val + 1 ∣ n) (hcut : ∀ o ∈ S, ((o.1.val + 1 : ℕ) : ℝ) ≤ D) :
    ∑ i ∈ S.image Sigma.fst, ((i.val + 1).totient : ℝ) ≤ (n.divisors.card : ℝ) * D := by
  classical
  let I := S.image Sigma.fst
  have hi : Set.InjOn (fun i : Fin R ↦ i.val + 1) I := fun _ _ _ _ h ↦
    Fin.ext (Nat.add_right_cancel h)
  have hs : I.image (fun i ↦ i.val + 1) ⊆ n.divisors := by
    intro d hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hi
    exact Nat.mem_divisors.mpr ⟨hd o ho, hn.ne'⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hi] at hc
  calc
    _ ≤ ∑ _i ∈ I, D := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hi
      exact (Nat.cast_le.mpr (Nat.totient_le _)).trans (hcut o ho)
    _ = (I.card : ℝ) * D := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hD

/-- For a ledger truncated at L, summing the small-conductor packet costs only logarithms
of the height and of the conductor-height product. Divisibility by n bounds the total
totient by D times the number of divisors of n. -/
theorem small_conductor_weight {R L n : ℕ} {σ₀ D x γ : ℝ} (S : Finset (FamilyZeroOccurrence R))
    (hn : 0 < n) (hx : 1 ≤ x) (hD : 1 ≤ D) (hS : S ⊆ occurrenceLedger R σ₀ L)
    (hlo : ∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) (hhi : ∀ o ∈ S, (occurrenceValue o).re ≤ γ)
    (hd : ∀ o ∈ S, o.1.val + 1 ∣ n) (hcut : ∀ o ∈ S, ((o.1.val + 1 : ℕ) : ℝ) ≤ D) :
    ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
      3 * ((n.divisors.card : ℝ) * D * (8 * (Real.log (38 * D * (L + 1)) / Real.log (30 / 29)))) *
        (Real.log ((L : ℝ) + 1) / Real.log 2 + 1) *
        x ^ γ := by
  classical
  let j := Nat.log 2 (L + 1)
  have ht (o) (ho : o ∈ S) : Analysis.quadraticHeightBin (occurrenceValue o).im < j + 1 := by
    apply Nat.lt_succ_of_le (Nat.log_mono_right (Nat.add_le_add_right _ 1))
    simpa only [Nat.floor_natCast] using Nat.floor_mono (occurrence_height_le (hS ho))
  have h :=
    packet_linear_weight S (S.image Sigma.fst) hS hx hD hlo hhi
      (fun o ho ↦ Finset.mem_image_of_mem _ ho) (fun i hi ↦ ?_) ht
  case refine_1 =>
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hi
    exact hcut o ho
  have hp : (2 : ℝ) ^ j ≤ (L : ℝ) + 1 := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero L)
  have hlog := Real.log_le_log (pow_pos zero_lt_two j) hp
  rw [Real.log_pow] at hlog
  have hj := (le_div_iff₀ (Real.log_pos (by norm_num only : (1 : ℝ) < 2))).mpr hlog
  have hd' := zero_le_one.trans hD
  have hprod : 19 * D * (2 : ℝ) ^ (j + 1) ≤ 38 * D * (L + 1) := by
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left hp hd']
  have hl :=
    Real.log_le_log (packet_log_arg_pos (zero_lt_one.trans_le hD) (pow_pos zero_lt_two _)) hprod
  have hpos : 1 ≤ 19 * D * 2 ^ (j + 1) := by
    calc
      1 ≤ 19 * (1 : ℝ) * 1 := by norm_num only
      _ ≤ _ := by
        gcongr; exact one_le_pow₀ (by norm_num only)
  have hz := Real.log_nonneg hpos
  have hz' := Real.log_nonneg (hpos.trans hprod)
  have hden := Real.log_pos (by norm_num only : (1 : ℝ) < 30 / 29)
  have hm := packet_totient_mass_le S hn hd' hd hcut
  apply h.trans
  rw [Nat.cast_add, Nat.cast_one]
  gcongr

/-- At height at most x+3 and conductor cutoff at most x, both factors in the finite
packet estimate cost at most a fixed constant times log x squared. -/
theorem small_conductor_log_cost {x D : ℝ} {L : ℕ} (hx : 190 ≤ x) (hD : 1 ≤ D) (hDx : D ≤ x)
    (hL : (L : ℝ) ≤ x + 3) :
    Real.log (38 * D * (L + 1)) * (Real.log ((L : ℝ) + 1) / Real.log 2 + 1) ≤
      (3 * (2 / Real.log 2 + 1)) * Real.log x ^ 2 := by
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx₁
  have hl : (L : ℝ) + 1 ≤ 5 * x := by linarith only [hL, hx]
  have h₁ : (L : ℝ) + 1 ≤ x ^ 2 := by
    nlinarith only [hl, mul_nonneg hx₀.le (show 0 ≤ x - 5 by linarith only [hx])]
  have h₂ : 38 * D * (L + 1) ≤ x ^ 3 := by
    calc
      _ ≤ 38 * x * (5 * x) := by gcongr
      _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)]
  have ha := Real.log_le_log (Nat.cast_add_one_pos L) h₁
  have hb :=
    Real.log_le_log
      (mul_pos (mul_pos (by norm_num only) (zero_lt_one.trans_le hD)) (Nat.cast_add_one_pos L)) h₂
  rw [Real.log_pow] at ha hb
  have hg : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx₀).mpr (Real.exp_one_lt_d9.le.trans (by linarith only [hx]))
  have hlog₂ := Real.log_pos (by norm_num only : (1 : ℝ) < 2)
  have hright : Real.log ((L : ℝ) + 1) / Real.log 2 + 1 ≤ (2 / Real.log 2 + 1) * Real.log x := by
    calc
      _ ≤ (2 * Real.log x) / Real.log 2 + Real.log x := by
        gcongr
        exact_mod_cast ha
      _ = _ := by ring
  calc
    _ ≤ (3 * Real.log x) * ((2 / Real.log 2 + 1) * Real.log x) := by
      apply mul_le_mul _ hright _ (mul_nonneg zero_le_three (zero_le_one.trans hg))
      · exact_mod_cast hb
      · exact
          add_nonneg
            (div_nonneg (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg L))) hlog₂.le)
            zero_le_one
    _ = _ := by ring

/-- For any fixed a and gamma with a+gamma below one, small conductors through x^a
contribute at most epsilon*x eventually, uniformly for levels through x^(83/200)
and ledger heights through x+3. The divisor and logarithmic losses fit the exponent gap. -/
theorem small_conductor_weight_eventually {a γ ε : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hgap : a + γ < 1)
    (hε : 0 < ε) (θ : ℝ := 83 / 200) (hθ : θ < 1 := by norm_num only) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ {R L n : ℕ} {σ₀ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
        0 < n →
          (n : ℝ) ≤ x ^ θ →
          (L : ℝ) ≤ x + 3 →
          S ⊆ occurrenceLedger R σ₀ L →
          (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
          (∀ o ∈ S, (occurrenceValue o).re ≤ γ) →
          (∀ o ∈ S, o.1.val + 1 ∣ n) →
          (∀ o ∈ S, ((o.1.val + 1 : ℕ) : ℝ) ≤ x ^ a) →
          ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤ ε * x := by
  let g := 1 - (a + γ)
  have hg : 0 < g := sub_pos.mpr hgap
  obtain ⟨C, hC, hc⟩ := NumberTheory.Heilbronn.exists_uniform_maxDivisorCount_rpow_bound hg
  let b := 1 - (θ * g + a + γ)
  have hb : 0 < b := by
    have hm := mul_pos (sub_pos.mpr hθ) hg
    dsimp only [b, g] at hm ⊢
    linarith only [hm]
  let K := 24 * C / Real.log (30 / 29) * (3 * (2 / Real.log 2 + 1))
  have hden := Real.log_pos (by norm_num only : (1 : ℝ) < 30 / 29)
  have hlog₂ := Real.log_pos (by norm_num only : (1 : ℝ) < 2)
  have hk : 0 < K :=
    mul_pos (div_pos (mul_pos (by norm_num only) hC) hden)
      (mul_pos (by norm_num only) (add_pos (div_pos zero_lt_two hlog₂) zero_lt_one))
  have hl := (isLittleO_log_rpow_rpow_atTop 2 hb).bound (div_pos hε hk)
  filter_upwards [Filter.eventually_ge_atTop (190 : ℝ), hl] with x h190 hlog
  intro R L n σ₀ S hn hmod hL hS hlo hhi hd hcut
  have hx : 1 ≤ x := by linarith only [h190]
  have hp := zero_lt_one.trans_le hx
  have hD := Real.one_le_rpow hx ha
  have hDx := (Real.rpow_le_rpow_of_exponent_le hx ha₁).trans_eq (Real.rpow_one x)
  have hw := small_conductor_weight S hn hx hD hS hlo hhi hd hcut
  have hlogs := small_conductor_log_cost h190 hD hDx hL
  have ht :=
    (Nat.cast_le (α := ℝ)).mpr (NumberTheory.Heilbronn.divisors_card_le_maxDivisorCount (le_refl n))
  have hc' :=
    (ht.trans (hc n)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n) hmod hg.le) hC.le)
  rw [← Real.rpow_mul hp.le] at hc'
  have hr : Real.log x ^ 2 ≤ ε / K * x ^ b := by
    simpa only [Real.norm_eq_abs, ← Real.rpow_natCast, Nat.cast_ofNat,
      abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) _),
      abs_of_nonneg (Real.rpow_nonneg hp.le _)] using hlog
  have he : θ * g + a + γ + b = 1 := by
    dsimp only [b]; ring
  apply hw.trans
  calc
    _ =
        (n.divisors.card : ℝ) * x ^ a * x ^ γ * (24 / Real.log (30 / 29)) *
          (Real.log (38 * x ^ a * (L + 1)) * (Real.log ((L : ℝ) + 1) / Real.log 2 + 1)) :=
      by ring
    _ ≤
        (C * x ^ (θ * g)) * x ^ a * x ^ γ * (24 / Real.log (30 / 29)) *
          ((3 * (2 / Real.log 2 + 1)) * Real.log x ^ 2) :=
      by
      apply
        mul_le_mul _ hlogs _
          (mul_nonneg
            (mul_nonneg (mul_nonneg ((Nat.cast_nonneg _).trans hc') (zero_le_one.trans hD))
              (Real.rpow_nonneg hp.le _))
            (div_nonneg (by norm_num only) hden.le))
      · gcongr
      · have hz : 1 ≤ 38 * x ^ a * (L + 1 : ℝ) := by
          calc
            1 ≤ 38 * (1 : ℝ) * 1 := by norm_num only
            _ ≤ _ := by
              gcongr; exact le_add_of_nonneg_left (Nat.cast_nonneg L)
        have hL := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg L))
        exact mul_nonneg (Real.log_nonneg hz) (add_nonneg (div_nonneg hL hlog₂.le) zero_le_one)
    _ = K * x ^ (θ * g + a + γ) * Real.log x ^ 2 := by
      rw [Real.rpow_add hp, Real.rpow_add hp]; dsimp only [K]; ring
    _ ≤ K * x ^ (θ * g + a + γ) * (ε / K * x ^ b) := by gcongr
    _ = ε * x := by
      rw [show K * x ^ (θ * g + a + γ) * (ε / K * x ^ b) = ε * (x ^ (θ * g + a + γ) * x ^ b) by
          rw [mul_mul_mul_comm, mul_div_cancel₀ _ hk.ne']]
      rw [← Real.rpow_add hp, he, Real.rpow_one]

/-- Removing all small-conductor zeros to the left of gamma costs at most epsilon*x,
uniformly for packets at the actual truncation height ceil(x)+2. -/
theorem small_conductor_remainder {a γ ε : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hgap : a + γ < 1)
    (hε : 0 < ε) (θ : ℝ := 83 / 200) (hθ : θ < 1 := by norm_num only) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ {R n : ℕ} {σ₀ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
        0 < n →
          (n : ℝ) ≤ x ^ θ →
          S ⊆ occurrenceLedger R σ₀ (⌈x⌉₊ + 2) →
          (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
          (∀ o ∈ S, o.1.val + 1 ∣ n) →
          ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
            ε * x +
              ∑ o ∈ S.filter (fun o ↦ γ < (occurrenceValue o).re ∨ x ^ a < ((o.1.val + 1 : ℕ) : ℝ)),
                x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  classical
  filter_upwards [small_conductor_weight_eventually ha ha₁ hgap hε θ hθ,
    Filter.eventually_ge_atTop (1 : ℝ)] with x hw hx
  intro R n σ₀ S hn hmod hS hlo hd
  let P (o : FamilyZeroOccurrence R) := (occurrenceValue o).re ≤ γ ∧ ((o.1.val + 1 : ℕ) : ℝ) ≤ x ^ a
  have hs := Finset.filter_subset P S
  have hL : ((⌈x⌉₊ + 2 : ℕ) : ℝ) ≤ x + 3 := by
    rw [Nat.cast_add, Nat.cast_ofNat]
    linarith only [Nat.ceil_lt_add_one (zero_le_one.trans hx)]
  have h :=
    hw (S.filter P) hn hmod hL (hs.trans hS) (fun o ho ↦ hlo o (hs ho))
      (fun _ ho ↦ (Finset.mem_filter.mp ho).2.1) (fun o ho ↦ hd o (hs ho))
      (fun _ ho ↦ (Finset.mem_filter.mp ho).2.2)
  rw [←
    Finset.sum_filter_add_sum_filter_not S P
      (fun o ↦ x ^ (occurrenceValue o).re / ‖occurrenceValue o‖)]
  simpa only [P, not_and_or, not_le] using
    add_le_add_left h
      (∑ o ∈ S.filter (fun o ↦ ¬P o), x ^ (occurrenceValue o).re / ‖occurrenceValue o‖)

/-- Finitely many fixed conductor and real-part cutoffs may be discarded together at
height ceil(x)+2. A zero contributes to the remainder only if it survives every cutoff.
Splitting the error in the induction gives a common threshold for the whole family. -/
theorem finite_conductor_remainder (F : Finset (ℝ × ℝ))
    (hF : ∀ f ∈ F, 0 ≤ f.1 ∧ f.1 ≤ 1 ∧ f.1 + f.2 < 1) {ε : ℝ} (hε : 0 < ε) (θ : ℝ := 83 / 200)
    (hθ : θ < 1 := by norm_num only) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ {R n : ℕ} {σ₀ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
        0 < n →
          (n : ℝ) ≤ x ^ θ →
          S ⊆ occurrenceLedger R σ₀ (⌈x⌉₊ + 2) →
          (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
          (∀ o ∈ S, o.1.val + 1 ∣ n) →
          ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
            ε * x +
              ∑
                o ∈
                  S.filter
                    (fun o ↦
                      ∀ f ∈ F, f.2 < (occurrenceValue o).re ∨ x ^ f.1 < ((o.1.val + 1 : ℕ) : ℝ)),
                x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  classical
    induction F using Finset.induction_on generalizing ε with
  | empty =>
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    intro R n σ₀ S _ _ _ _ _
    simp only [Finset.notMem_empty, false_implies, implies_true, Finset.filter_true]
    exact le_add_of_nonneg_left (mul_nonneg hε.le hx)
  | insert f F hf ih =>
    obtain ⟨ha, h₁, hg⟩ := hF f (Finset.mem_insert_self _ _)
    filter_upwards [small_conductor_remainder ha h₁ hg (half_pos hε) θ hθ,
      ih (fun g h ↦ hF g (Finset.mem_insert_of_mem h)) (half_pos hε)] with x hcut htail
    intro R n σ₀ S hn hmod hS hlo hd
    let P (o : FamilyZeroOccurrence R) :=
      f.2 < (occurrenceValue o).re ∨ x ^ f.1 < ((o.1.val + 1 : ℕ) : ℝ)
    have hs := Finset.filter_subset P S
    have h := hcut S hn hmod hS hlo hd
    have ht :=
      htail (S.filter P) hn hmod (hs.trans hS) (fun o ho ↦ hlo o (hs ho)) (fun o ho ↦ hd o (hs ho))
    simp only [Finset.filter_filter, P] at ht
    simp only [Finset.forall_mem_insert]
    linarith only [h, ht]

/-- A fixed positive gap below u+s=1 admits a finite cover by admissible conductor
and real-part rectangles for all normalized log conductors u between zero and one. -/
theorem conductor_rectangle_cover {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset (ℝ × ℝ),
      (∀ f ∈ F, 0 ≤ f.1 ∧ f.1 ≤ 1 ∧ f.1 + f.2 < 1) ∧
        ∀ u s : ℝ, 0 ≤ u → u ≤ 1 → u + s ≤ 1 - δ → ∃ f ∈ F, u ≤ f.1 ∧ s ≤ f.2 := by
  classical
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
  have hm₀ : 0 < (m : ℝ) := (div_pos (by norm_num only) hδ).trans hm
  have hmesh : 1 / (m : ℝ) < δ / 2 := by
    apply (div_lt_iff₀ hm₀).mpr
    linarith only [(div_lt_iff₀ hδ).mp hm]
  let f (i : ℕ) : ℝ × ℝ := ((i : ℝ) / m, 1 - (i : ℝ) / m - δ / 2)
  refine ⟨(Finset.range (m + 1)).image f, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact
      ⟨div_nonneg (Nat.cast_nonneg _) hm₀.le, (div_le_one hm₀).mpr (Nat.cast_le.mpr him), by
        dsimp only [f]; linarith only [hδ]⟩
  · intro u s hu hu₁ hs
    let i := ⌈u * m⌉₊
    have him : i ≤ m := Nat.ceil_le.mpr (mul_le_of_le_one_left hm₀.le hu₁)
    refine
      ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le him), rfl⟩,
        (le_div_iff₀ hm₀).mpr (Nat.le_ceil _), ?_⟩
    have hi : (i : ℝ) / m < u + 1 / m := by
      apply (div_lt_iff₀ hm₀).mpr
      rw [add_mul, div_mul_cancel₀ _ hm₀.ne']
      exact Nat.ceil_lt_add_one (mul_nonneg hu hm₀.le)
    dsimp only [f]
    linarith only [hs, hi, hmesh]

/-- At the actual truncation height, only zeros with normalized log conductor plus
real part above 1-delta need remain. A single finite cover works at every large scale. -/
theorem diagonal_conductor_remainder {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (θ : ℝ := 83 / 200)
    (hθ : θ < 1 := by norm_num only) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ {R n : ℕ} {σ₀ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
        0 < n →
          (n : ℝ) ≤ x ^ θ →
          S ⊆ occurrenceLedger R σ₀ (⌈x⌉₊ + 2) →
          (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
          (∀ o ∈ S, o.1.val + 1 ∣ n) →
          ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
            ε * x +
              ∑
                o ∈
                  S.filter
                    (fun o ↦
                      1 - δ < Real.log (o.1.val + 1 : ℕ) / Real.log x + (occurrenceValue o).re),
                x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  classical
  obtain ⟨F, hF, hc⟩ := conductor_rectangle_cover hδ
  filter_upwards [finite_conductor_remainder F hF hε θ hθ, Filter.eventually_gt_atTop (1 : ℝ)] with
    x hw hx
  intro R n σ₀ S hn hmod hS hlo hd
  apply (hw S hn hmod hS hlo hd).trans
  apply add_le_add_right
  apply
    Finset.sum_le_sum_of_subset_of_nonneg _
      (fun _ _ _ ↦ div_nonneg (Real.rpow_nonneg (zero_lt_one.trans hx).le _) (norm_nonneg _))
  intro o ho
  obtain ⟨hs, hout⟩ := Finset.mem_filter.mp ho
  refine Finset.mem_filter.mpr ⟨hs, ?_⟩
  by_contra! h
  let d : ℝ := (o.1.val + 1 : ℕ)
  have hd₁ : 1 ≤ d := Nat.one_le_cast.mpr (Nat.succ_pos _)
  have hdx : d ≤ x :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hn (hd o hs))).trans
      (hmod.trans ((Real.rpow_le_rpow_of_exponent_le hx.le hθ.le).trans_eq (Real.rpow_one x)))
  have hl := Real.log_pos hx
  obtain ⟨f, hf, hu, hv⟩ :=
    hc (Real.log d / Real.log x) _ (div_nonneg (Real.log_nonneg hd₁) hl.le)
      ((div_le_one hl).mpr (Real.log_le_log (zero_lt_one.trans_le hd₁) hdx)) h
  have hp := (div_le_iff₀ hl).mp hu
  have hdf : d ≤ x ^ f.1 := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hx), ←
      Real.log_le_iff_le_exp (zero_lt_one.trans_le hd₁)]
    simpa only [mul_comm] using hp
  exact (hout f hf).elim (not_lt_of_ge hv) (not_lt_of_ge hdf)

/-- The largest proved sampling cutoff at conductor d. The weighted packet estimates
use the better of the logarithmic and power-height rectangles at each conductor. -/
noncomputable def initialPacketHeight (d : ℕ) : ℝ :=
  max (Real.log d) ((d : ℝ) ^ (11 / 1400000 : ℝ))

/-- The initial-strip rectangle bound holds up to the larger of the two proved
height cutoffs. The maximum of their constants works for every conductor. -/
theorem primitive_packet_height_bound :
    ∃ C : ℝ,
      1 ≤ C ∧
        ∀ (M : ℕ) (j : Fin M) (σ t : ℝ),
          73 / 125 ≤ σ →
            σ ≤ 59 / 100 →
            0 ≤ t →
            t + 1 / 4 ≤ initialPacketHeight (j.val + 1) →
            primitiveHeightZeros M j σ t ≤
              C * ((j.val + 1 : ℕ) : ℝ) ^ (2401 / 1000 * (1 - σ) - 1 / 2000) := by
  obtain ⟨A, ha, hA⟩ := primitive_log_height_bound
  obtain ⟨B, _, hB⟩ := primitive_power_height_bound
  refine ⟨max A B, ha.trans (le_max_left _ _), ?_⟩
  intro M j σ t hlo hhi ht hcut
  have hw := Real.rpow_nonneg (Nat.cast_nonneg (j.val + 1)) (2401 / 1000 * (1 - σ) - 1 / 2000)
  rcases le_max_iff.mp hcut with h | h
  · exact (hA M j σ t hlo hhi ht h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)
  · exact (hB M j σ t hlo hhi ht h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw)

/-- At the admissible conductor heights, weights bounded by a conductor-dependent
envelope sum to at most the primitive density constant times the sum of the envelopes
multiplied by the corresponding conductor powers. Only occupied conductors contribute. -/
theorem packet_weight_by_conductor :
    ∃ C : ℝ,
      1 ≤ C ∧
        ∀ {R L : ℕ} {σ₀ σ : ℝ} (T : Fin R → ℕ) (S : Finset (FamilyZeroOccurrence R))
          (w : FamilyZeroOccurrence R → ℝ) (B : Fin R → ℝ),
          S ⊆ occurrenceLedger R σ₀ L →
            73 / 125 ≤ σ →
            σ ≤ 59 / 100 →
            (∀ o ∈ S, σ ≤ (occurrenceValue o).re) →
            (∀ o ∈ S, |(occurrenceValue o).im| ≤ T o.1) →
            (∀ o ∈ S, (T o.1 : ℝ) + 1 / 4 ≤ initialPacketHeight (o.1.val + 1)) →
            (∀ j, 0 ≤ B j) →
            (∀ o ∈ S, w o ≤ B o.1) →
            ∑ o ∈ S, w o ≤
              ∑ j ∈ S.image Sigma.fst,
                C * ((j.val + 1 : ℕ) : ℝ) ^ (2401 / 1000 * (1 - σ) - 1 / 2000) * B j := by
  classical
  obtain ⟨C, hc, hC⟩ := primitive_packet_height_bound
  refine ⟨C, hc, ?_⟩
  intro R L σ₀ σ T S w B hS hlo hhi hr ht hcut hB hw
  have hm : ∀ o ∈ S, o.1 ∈ S.image Sigma.fst := fun o ho ↦ Finset.mem_image_of_mem _ ho
  rw [← Finset.sum_fiberwise_of_maps_to hm w]
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hj
  have hn :=
    (conductor_packet_card o.1 S hS hr (fun v hv he ↦ he ▸ ht v hv)).trans
      (hC R o.1 σ _ hlo hhi (Nat.cast_nonneg _) (hcut o ho))
  apply le_trans _ (mul_le_mul_of_nonneg_right hn (hB o.1))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨hs, he⟩ := Finset.mem_filter.mp hv
  exact (hw v hs).trans_eq (congrArg B he)

/-- If the per-occurrence weight times its conductor power is at most A, the
weighted packet costs at most a constant times A for each divisor of the level. -/
theorem packet_weight_divisor_count :
    ∃ C : ℝ,
      1 ≤ C ∧
        ∀ {R L q : ℕ} {σ₀ σ A : ℝ} (T : Fin R → ℕ) (S : Finset (FamilyZeroOccurrence R))
          (w : FamilyZeroOccurrence R → ℝ),
          0 < q →
            0 ≤ A →
            S ⊆ occurrenceLedger R σ₀ L →
            73 / 125 ≤ σ →
            σ ≤ 59 / 100 →
            (∀ o ∈ S, o.1.val + 1 ∣ q) →
            (∀ o ∈ S, σ ≤ (occurrenceValue o).re) →
            (∀ o ∈ S, |(occurrenceValue o).im| ≤ T o.1) →
            (∀ o ∈ S, (T o.1 : ℝ) + 1 / 4 ≤ initialPacketHeight (o.1.val + 1)) →
            (∀ o ∈ S, w o * ((o.1.val + 1 : ℕ) : ℝ) ^ (2401 / 1000 * (1 - σ) - 1 / 2000) ≤ A) →
            ∑ o ∈ S, w o ≤ (q.divisors.card : ℝ) * (C * A) := by
  classical
  obtain ⟨C, hc, hC⟩ := packet_weight_by_conductor
  refine ⟨C, hc, ?_⟩
  intro R L q σ₀ σ A T S w hq hA hS hlo hhi hd hr ht hcut hw
  let P (j : Fin R) := ((j.val + 1 : ℕ) : ℝ) ^ (2401 / 1000 * (1 - σ) - 1 / 2000)
  have hp (j : Fin R) : 0 < P j := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _
  have h :=
    hC T S w (fun j ↦ A / P j) hS hlo hhi hr ht hcut (fun j ↦ div_nonneg hA (hp j).le)
      (fun o ho ↦ (le_div_iff₀ (hp o.1)).mpr (hw o ho))
  let J := S.image Sigma.fst
  have hm (j : Fin R) (hj : j ∈ J) : j.val + 1 ∈ q.divisors := by
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hj
    exact Nat.mem_divisors.mpr ⟨hd o ho, hq.ne'⟩
  have hn :=
    Finset.card_le_card_of_injOn (fun j : Fin R ↦ j.val + 1) hm
      (fun _ _ _ _ he ↦ Fin.ext (Nat.add_right_cancel he))
  apply h.trans
  change ∑ j ∈ J, C * P j * (A / P j) ≤ _
  calc
    _ = ∑ _j ∈ J, C * A :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_assoc, mul_comm (P j) (A / P j), div_mul_cancel₀ A (hp j).ne']
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (mul_nonneg (zero_le_one.trans hc) hA)

/-- A gap below the conductor-dependent edge bounds a single zero's normalized weight.
Multiplication by log x converts the edge inequality into a bound on the product of powers. -/
theorem conductor_edge_term {x d a g : ℝ} {z : ℂ} (hx : 1 < x) (hd : 0 < d) (hz : 1 / 2 ≤ z.re)
    (he : z.re + a * (Real.log d / Real.log x) ≤ 1 - g) :
    x ^ z.re / ‖z‖ * d ^ a ≤ 2 * x ^ (1 - g) := by
  have hp := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have h := mul_le_mul_of_nonneg_right he hl.le
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hl.ne'] at h
  have hpow : x ^ z.re * d ^ a ≤ x ^ (1 - g) := by
    rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hd, Real.rpow_def_of_pos hp, ← Real.exp_add,
      Real.exp_le_exp]
    linarith only [h]
  have hn := hz.trans (Complex.re_le_norm z)
  rw [div_mul_eq_mul_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num only) hn)]
  nlinarith only [hpow, mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hp.le (1 - g))]

/-- On the part above real part 59/100 with a fixed conductor-dependent gap g,
the weighted zero sum costs at most twice the density constant times x^(1-g) per divisor. -/
theorem conductor_edge_weight :
    ∃ C : ℝ,
      1 ≤ C ∧
        ∀ {R L q : ℕ} {σ₀ x g : ℝ} (T : Fin R → ℕ) (S : Finset (FamilyZeroOccurrence R)),
          1 < x →
            0 < q →
            S ⊆ occurrenceLedger R σ₀ L →
            (∀ o ∈ S, o.1.val + 1 ∣ q) →
            (∀ o ∈ S, 59 / 100 ≤ (occurrenceValue o).re) →
            (∀ o ∈ S, |(occurrenceValue o).im| ≤ T o.1) →
            (∀ o ∈ S, (T o.1 : ℝ) + 1 / 4 ≤ initialPacketHeight (o.1.val + 1)) →
            (∀ o ∈ S,
              (occurrenceValue o).re + 98391 / 100000 * (Real.log (o.1.val + 1 : ℕ) / Real.log x) ≤
                1 - g) →
            ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
              (q.divisors.card : ℝ) * (C * (2 * x ^ (1 - g))) := by
  obtain ⟨C, hc, hC⟩ := packet_weight_divisor_count
  refine ⟨C, hc, ?_⟩
  intro R L q σ₀ x g T S hx hq hS hd hr ht hcut he
  apply
    hC T S _ hq (mul_nonneg (by norm_num only) (Real.rpow_nonneg (zero_lt_one.trans hx).le _)) hS
      (by norm_num only : (73 / 125 : ℝ) ≤ 59 / 100) le_rfl hd hr ht hcut
  intro o ho
  rw [show (2401 / 1000 : ℝ) * (1 - 59 / 100) - 1 / 2000 = 98391 / 100000 by norm_num only]
  exact
    conductor_edge_term hx (Nat.cast_pos.mpr (Nat.succ_pos _))
      (le_trans (by norm_num only : (1 / 2 : ℝ) ≤ 59 / 100) (hr o ho)) (he o ho)

/-- At admissible heights, the normalized weight times the conductor density power may
be bounded directly by twice x^(1-g). For fixed positive g this gives o(x) at levels q ≤ x. -/
theorem weighted_conductor_edge_small {g ε : ℝ} (hg : 0 < g) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ {R L q : ℕ} {σ₀ : ℝ} (T : Fin R → ℕ) (S : Finset (FamilyZeroOccurrence R)),
        0 < q →
          (q : ℝ) ≤ x →
          S ⊆ occurrenceLedger R σ₀ L →
          (∀ o ∈ S, o.1.val + 1 ∣ q) →
          (∀ o ∈ S, 59 / 100 ≤ (occurrenceValue o).re) →
          (∀ o ∈ S, |(occurrenceValue o).im| ≤ T o.1) →
          (∀ o ∈ S, (T o.1 : ℝ) + 1 / 4 ≤ initialPacketHeight (o.1.val + 1)) →
          (∀ o ∈ S,
            x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ *
                ((o.1.val + 1 : ℕ) : ℝ) ^ (98391 / 100000 : ℝ) ≤
              2 * x ^ (1 - g)) →
          ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤ ε * x := by
  obtain ⟨C, hc, hC⟩ := packet_weight_divisor_count
  obtain ⟨D, hd, hD⟩ :=
    NumberTheory.Heilbronn.exists_uniform_maxDivisorCount_rpow_bound (half_pos hg)
  filter_upwards [(tendsto_rpow_atTop (half_pos hg)).eventually_ge_atTop (2 * D * C / ε),
    Filter.eventually_gt_atTop (1 : ℝ)] with x hlarge hx
  intro R L q σ₀ T S hq hqx hS hdiv hr ht hcut he
  have hp := zero_lt_one.trans hx
  have hn :=
    (Nat.cast_le.mpr (NumberTheory.Heilbronn.divisors_card_le_maxDivisorCount (le_refl q))).trans
      (hD q)
  have hm := Real.rpow_le_rpow (Nat.cast_nonneg q) hqx (half_pos hg).le
  have hw := Real.rpow_nonneg hp.le (1 - g)
  have ha : (2401 / 1000 : ℝ) * (1 - 59 / 100) - 1 / 2000 = 98391 / 100000 := by norm_num only
  have hterm (o) (ho : o ∈ S) := he o ho
  rw [← ha] at hterm
  apply
    (hC T S _ hq (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 2) hw) hS
        (by norm_num only : (73 / 125 : ℝ) ≤ 59 / 100) le_rfl hdiv hr ht hcut hterm).trans
  calc
    _ ≤ (D * x ^ (g / 2)) * (C * (2 * x ^ (1 - g))) :=
      mul_le_mul_of_nonneg_right (hn.trans (mul_le_mul_of_nonneg_left hm hd.le))
        (mul_nonneg (zero_le_one.trans hc) (mul_nonneg (by norm_num only) hw))
    _ = (2 * D * C) * x ^ (1 - g / 2) := by
      rw [show 1 - g / 2 = g / 2 + (1 - g) by ring, Real.rpow_add hp]; ring
    _ ≤ (x ^ (g / 2) * ε) * x ^ (1 - g / 2) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hlarge) (Real.rpow_nonneg hp.le _)
    _ = ε * x := by rw [mul_right_comm, ← Real.rpow_add hp, add_sub_cancel, Real.rpow_one, mul_comm]

/-- Any fixed positive gap below the conductor-dependent edge makes the admissible
weighted packet eventually smaller than εx, uniformly over positive levels q ≤ x. -/
theorem conductor_edge_small {g ε : ℝ} (hg : 0 < g) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ {R L q : ℕ} {σ₀ : ℝ} (T : Fin R → ℕ) (S : Finset (FamilyZeroOccurrence R)),
        0 < q →
          (q : ℝ) ≤ x →
          S ⊆ occurrenceLedger R σ₀ L →
          (∀ o ∈ S, o.1.val + 1 ∣ q) →
          (∀ o ∈ S, 59 / 100 ≤ (occurrenceValue o).re) →
          (∀ o ∈ S, |(occurrenceValue o).im| ≤ T o.1) →
          (∀ o ∈ S, (T o.1 : ℝ) + 1 / 4 ≤ initialPacketHeight (o.1.val + 1)) →
          (∀ o ∈ S,
            (occurrenceValue o).re + 98391 / 100000 * (Real.log (o.1.val + 1 : ℕ) / Real.log x) ≤
              1 - g) →
          ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤ ε * x := by
  filter_upwards [weighted_conductor_edge_small hg hε, Filter.eventually_gt_atTop (1 : ℝ)] with x h
    hx
  intro R L q σ₀ T S hq hm hS hd hr ht hcut he
  apply h T S hq hm hS hd hr ht hcut
  intro o ho
  exact
    conductor_edge_term hx (Nat.cast_pos.mpr (Nat.succ_pos _))
      (le_trans (by norm_num only : (1 / 2 : ℝ) ≤ 59 / 100) (hr o ho)) (he o ho)

/-- Bound a packet on the left strip when each occupied conductor divides the level
and its chosen height lies below the power cutoff. The exponent includes the divisor loss η. -/
theorem left_power_packet_density {δ σ₁ η : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hσ₁ : σ₁ ≤ 59 / 100)
    (hgap : leftPowerExponent δ σ₁ ≤ 30 / 13 * (1 - σ₁)) (hη : 0 < η) :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {R L q : ℕ} {σ₀ σ : ℝ} (T : ℕ → ℕ) (S : Finset (FamilyZeroOccurrence R)),
          0 < q →
            S ⊆ occurrenceLedger R σ₀ L →
            17 / 30 ≤ σ →
            σ ≤ σ₁ →
            (∀ o ∈ S, o.1.val + 1 ∣ q) →
            (∀ o ∈ S, σ ≤ (occurrenceValue o).re) →
            (∀ o ∈ S, |(occurrenceValue o).im| ≤ T (o.1.val + 1)) →
            (∀ o ∈ S, (T (o.1.val + 1) : ℝ) + 1 / 5 ≤ ((o.1.val + 1 : ℕ) : ℝ) ^ δ) →
            (S.card : ℝ) ≤ K * (q : ℝ) ^ (30 / 13 * (1 - σ) + η) := by
  classical
  obtain ⟨K, hk, hK⟩ := divisor_left_power_height_bound hδ hδ₁ hσ₁ hgap hη
  refine ⟨K, hk, ?_⟩
  intro R L q σ₀ σ T S hq hS hlo hhi hdiv hr ht hcut
  let J := S.image Sigma.fst
  let f (d : ℕ) :=
    if h : 0 < d ∧ 0 ≤ (T d : ℝ) ∧ (T d : ℝ) + 1 / 5 ≤ (d : ℝ) ^ δ then
      primitiveHeightZeros d ⟨d - 1, Nat.pred_lt h.1.ne'⟩ σ (T d)
    else 0
  have hi : Set.InjOn (fun j : Fin R ↦ j.val + 1) J := fun _ _ _ _ h ↦
    Fin.ext (Nat.add_right_cancel h)
  have hsub : J.image (fun j ↦ j.val + 1) ⊆ q.divisors := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hj
    exact Nat.mem_divisors.mpr ⟨hdiv o ho, hq.ne'⟩
  calc
    _ ≤ _ := packet_card_le_rectangles (fun j ↦ T (j.val + 1)) S hS hr ht
    _ = ∑ j ∈ J, f (j.val + 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hj
      rw [show f (o.1.val + 1) = primitiveHeightZeros R o.1 σ (T (o.1.val + 1))
          by
          dsimp only [f]
          rw [dite_eq_left ⟨Nat.succ_pos _, Nat.cast_nonneg _, hcut o ho⟩]
          rfl]
    _ = _ := (Finset.sum_image hi).symm
    _ ≤ ∑ d ∈ q.divisors, f d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro d _ _
      dsimp only [f, primitiveHeightZeros]
      split_ifs
      · exact
          Finset.sum_nonneg fun χ _ ↦ by
            split_ifs with hχ hp
            · exact DirichletL.completedZeroCount_nonneg χ hχ _ _
            all_goals exact le_rfl
      · exact le_rfl
    _ ≤ _ := hK q σ (fun d ↦ (T d : ℝ)) hlo hhi

/-- The left-strip part of a divisor ledger restricted to conductors whose power-height
cutoff contains the common height J. The exponent is the lower-strip exponent used by AGP. -/
theorem left_power_divisor_ledger {δ σ₁ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hσ₁ : σ₁ ≤ 59 / 100)
    (hgap : leftPowerExponent δ σ₁ ≤ 30 / 13 * (1 - σ₁)) :
    ∃ K : ℝ,
      0 < K ∧
        ∀ (q J : ℕ) (σ : ℝ),
          0 < q →
            1 ≤ J →
            5666669 / 10000000 ≤ σ →
            σ ≤ σ₁ →
            ((((occurrenceLedger q σ J).filter (fun o ↦ o.1.val + 1 ∣ q)).filter
                    (fun o ↦ (J : ℝ) + 1 / 5 ≤ ((o.1.val + 1 : ℕ) : ℝ) ^ δ)).card :
                ℝ) ≤
              K * ((q : ℝ) * J) ^ (30 / 13 * (1 - σ) + 1 / 100000000) := by
  classical
  obtain ⟨K, hk, hK⟩ :=
    left_power_packet_density hδ hδ₁ hσ₁ hgap (by norm_num only : (0 : ℝ) < 1 / 100000000)
  refine ⟨K, hk, ?_⟩
  intro q J σ hq hJ hlo hhi
  let S :=
    ((occurrenceLedger q σ J).filter (fun o ↦ o.1.val + 1 ∣ q)).filter
      (fun o ↦ (J : ℝ) + 1 / 5 ≤ ((o.1.val + 1 : ℕ) : ℝ) ^ δ)
  have hS : S ⊆ occurrenceLedger q σ J :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hs : σ ≤ 1 := by linarith only [hhi, hσ₁]
  have hb :=
    hK (fun _ ↦ J) S hq hS (by linarith only [hlo]) hhi
      (fun _ ho ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp ho).1).2)
      (fun _ ho ↦ occurrence_re_ge hs (hS ho)) (fun _ ho ↦ occurrence_height_le (hS ho))
      (fun _ ho ↦ (Finset.mem_filter.mp ho).2)
  exact
    hb.trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg q)
          (le_mul_of_one_le_right (Nat.cast_nonneg q) (Nat.one_le_cast.mpr hJ))
          (by linarith only [hhi, hσ₁]))
        hk.le)

/-- For left-strip divisor occurrences whose conductor cutoff is below the ledger
height J, the conductor is at most (J + 1/5)^1000. Linear-height Jensen counting
then bounds the remaining multiplicity in terms of the divisor count of the level. -/
theorem left_power_ledger_remainder (q J : ℕ) {k : ℕ} (hk : 0 < k) {σ : ℝ} (hq : 0 < q) (hJ : 0 < J)
    (hlo : 17 / 30 ≤ σ) (hhi : σ ≤ 1) :
    let D := ((J : ℝ) + 1 / 5) ^ k
    ((((occurrenceLedger q σ J).filter (fun o ↦ o.1.val + 1 ∣ q)).filter
            (fun o ↦ ¬(J : ℝ) + 1 / 5 ≤ ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ)))).card :
        ℝ) ≤
      ((q.divisors.card : ℝ) * D) *
        (5 * (J : ℝ) * (Real.log (19 * D * J) / Real.log (30 / 29))) := by
  classical
  intro D
  let S :=
    ((occurrenceLedger q σ J).filter (fun o ↦ o.1.val + 1 ∣ q)).filter
      (fun o ↦ ¬(J : ℝ) + 1 / 5 ≤ ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ)))
  let I := S.image Sigma.fst
  have hS : S ⊆ occurrenceLedger q σ J :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hD (o) (ho : o ∈ S) : ((o.1.val + 1 : ℕ) : ℝ) ≤ D := by
    have hb :=
      pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg (o.1.val + 1)) _)
        (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp ho).2)) k
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg (o.1.val + 1))] at hb
    norm_num only [div_mul_cancel₀ (1 : ℝ) (Nat.cast_pos (α := ℝ).mpr hk).ne', Real.rpow_one,
      Real.rpow_natCast] at hb
    exact hb
  have hI (i) (hi : i ∈ I) : ((i.val + 1 : ℕ) : ℝ) ≤ D := by
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hi
    exact hD o ho
  have hj₁ := Nat.one_le_cast (α := ℝ).mpr hJ
  have hD₁ : 1 ≤ D := one_le_pow₀ (by linarith only [hj₁])
  have hm :=
    packet_totient_mass_le S hq (zero_le_one.trans hD₁)
      (fun _ ho ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp ho).1).2) hD
  have harg : 1 ≤ 19 * D * J :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num only) hD₁) hj₁
  have hlog := Real.log_nonneg harg
  exact
    (left_packet_linear_height S I hS (fun _ ho ↦ hlo.trans (occurrence_re_ge hhi (hS ho)))
          (fun _ ho ↦ Finset.mem_image_of_mem _ ho) hI hJ
          (fun _ ho ↦ occurrence_height_le (hS ho))).trans
      (mul_le_mul_of_nonneg_right hm
        (mul_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _))
          (div_nonneg hlog (Real.log_pos (by norm_num only)).le)))

/-- At heights with J + 1/5 ≤ q^(ρ/k), the large-conductor packet and its
complement satisfy the full left-strip estimate. The height factor of the
small-conductor count is split into J^ρ and a power of q. -/
theorem left_divisor_ledger_small_height {k : ℕ} (hk : 0 < k) {σ₁ : ℝ} (hσ₁ : σ₁ ≤ 59 / 100)
    (hgap : leftPowerExponent (1 / (k : ℝ)) σ₁ ≤ 30 / 13 * (1 - σ₁)) {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (hbudget : ρ + ρ * (1 - ρ) / (k : ℝ) + 1 / 5000 ≤ 30 / 13 * (1 - σ₁)) :
    ∃ K : ℝ,
      0 < K ∧
        ∀ᶠ q : ℕ in Filter.atTop,
          ∀ (J : ℕ) (σ : ℝ),
            1 ≤ J →
              5666669 / 10000000 ≤ σ →
              σ ≤ σ₁ →
              (J : ℝ) + 1 / 5 ≤ (q : ℝ) ^ (ρ / (k : ℝ)) →
              (((occurrenceLedger q σ J).filter (fun o ↦ o.1.val + 1 ∣ q)).card : ℝ) ≤
                K * ((q : ℝ) * J) ^ (30 / 13 * (1 - σ) + 1 / 100000000) := by
  classical
  have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk₁ : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.succ_le_of_lt hk)
  have hδ : 0 < 1 / (k : ℝ) := div_pos zero_lt_one hk₀
  have hδ₁ : 1 / (k : ℝ) ≤ 1 := (div_le_one hk₀).mpr hk₁
  obtain ⟨K, hkK, hK⟩ := left_power_divisor_ledger hδ hδ₁ hσ₁ hgap
  obtain ⟨C, hc, hC⟩ :=
    NumberTheory.Heilbronn.exists_uniform_maxDivisorCount_rpow_bound
      (by norm_num only : (0 : ℝ) < 1 / 10000)
  let B := C * (15 / Real.log (30 / 29))
  have hlogpos : 0 < Real.log (30 / 29) := Real.log_pos (by norm_num only)
  have hB : 0 < B := by exact mul_pos hc (div_pos (by norm_num only) hlogpos)
  refine ⟨K + B, add_pos hkK hB, ?_⟩
  have hlog :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (isLittleO_log_rpow_atTop (by norm_num only : (0 : ℝ) < 1 / 10000)).eventuallyLE
  filter_upwards [Filter.eventually_ge_atTop (19 : ℕ), hlog] with q hq hl
  intro J σ hJ hlo hhi hheight
  have hqₙ : 0 < q := (by decide : 0 < 19).trans_le hq
  have hq₁ : 1 ≤ (q : ℝ) := Nat.one_le_cast.mpr hqₙ
  have hq₀ := zero_lt_one.trans_le hq₁
  have hj₁ : 1 ≤ (J : ℝ) := Nat.one_le_cast.mpr hJ
  have hlogq := Real.log_nonneg hq₁
  have hl' : Real.log q ≤ (q : ℝ) ^ (1 / 10000 : ℝ) := by
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg hlogq,
      abs_of_nonneg (Real.rpow_nonneg hq₀.le _)] using hl
  let D := ((J : ℝ) + 1 / 5) ^ k
  have hD : D ≤ (q : ℝ) ^ ρ := by
    have h := pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg J) (by norm_num only)) hheight k
    rw [← Real.rpow_natCast ((q : ℝ) ^ (ρ / (k : ℝ))), ← Real.rpow_mul hq₀.le] at h
    norm_num only [div_mul_cancel₀ ρ hk₀.ne'] at h
    exact h
  have hJ' : (J : ℝ) ≤ (q : ℝ) ^ (ρ / (k : ℝ)) :=
    (le_add_of_nonneg_right (by norm_num only : (0 : ℝ) ≤ 1 / 5)).trans hheight
  have hJ₁ : (J : ℝ) ≤ (q : ℝ) ^ (1 / (k : ℝ)) :=
    hJ'.trans (Real.rpow_le_rpow_of_exponent_le hq₁ (div_le_div_of_nonneg_right hρ.2 hk₀.le))
  have hDq : D ≤ q :=
    hD.trans ((Real.rpow_le_rpow_of_exponent_le hq₁ hρ.2).trans_eq (Real.rpow_one _))
  have hJq : (J : ℝ) ≤ q :=
    hJ₁.trans ((Real.rpow_le_rpow_of_exponent_le hq₁ hδ₁).trans_eq (Real.rpow_one _))
  have hsplit₀ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
  have hJsplit : (J : ℝ) ≤ (q : ℝ) ^ (ρ * (1 - ρ) / (k : ℝ)) * (J : ℝ) ^ ρ := by
    have h := Real.rpow_le_rpow (Nat.cast_nonneg J) hJ' hsplit₀
    rw [← Real.rpow_mul hq₀.le, show ρ / (k : ℝ) * (1 - ρ) = ρ * (1 - ρ) / (k : ℝ) by ring] at h
    calc
      (J : ℝ) = (J : ℝ) ^ (1 - ρ) * (J : ℝ) ^ ρ := by
        rw [← Real.rpow_add (zero_lt_one.trans_le hj₁), sub_add_cancel, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (Nat.cast_nonneg J) _)
  have hD₁ : 1 ≤ D := one_le_pow₀ (by linarith only [hj₁])
  have hDpos := zero_lt_one.trans_le hD₁
  have h19 : (19 : ℝ) ≤ q := by exact_mod_cast hq
  have harg : 19 * D * J ≤ (q : ℝ) ^ 3 := by
    rw [pow_succ, pow_two]
    exact
      mul_le_mul (mul_le_mul h19 hDq hDpos.le hq₀.le) hJq (Nat.cast_nonneg _)
        (mul_nonneg hq₀.le hq₀.le)
  have hlogD := Real.log_le_log (packet_log_arg_pos hDpos (zero_lt_one.trans_le hj₁)) harg
  rw [Real.log_pow, Nat.cast_ofNat] at hlogD
  have hlogD₀ :=
    Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num only : (1 : ℝ) ≤ 19) hD₁) hj₁)
  have hcard : (q.divisors.card : ℝ) ≤ C * (q : ℝ) ^ (1 / 10000 : ℝ) :=
    (Nat.cast_le.mpr (NumberTheory.Heilbronn.divisors_card_le_maxDivisorCount (le_refl q))).trans
      (hC q)
  let S := (occurrenceLedger q σ J).filter (fun o ↦ o.1.val + 1 ∣ q)
  let P (o : FamilyZeroOccurrence q) := (J : ℝ) + 1 / 5 ≤ ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ))
  let a := 30 / 13 * (1 - σ) + 1 / 100000000
  let u : ℝ := ρ + ρ * (1 - ρ) / (k : ℝ) + 1 / 5000
  have hb : ((S.filter (fun o ↦ ¬P o)).card : ℝ) ≤ B * ((q : ℝ) ^ u * (J : ℝ) ^ ρ) := by
    calc
      _ ≤ _ :=
        left_power_ledger_remainder q J hk hqₙ hJ (by linarith only [hlo])
          (by linarith only [hhi, hσ₁])
      _ ≤
          (C * (q : ℝ) ^ (1 / 10000 : ℝ) * (q : ℝ) ^ ρ) *
            (5 * ((q : ℝ) ^ (ρ * (1 - ρ) / (k : ℝ)) * (J : ℝ) ^ ρ) *
              ((3 * (q : ℝ) ^ (1 / 10000 : ℝ)) / Real.log (30 / 29))) :=
        by
        gcongr
        exact hlogD.trans (mul_le_mul_of_nonneg_left hl' (by norm_num only))
      _ = _ := by
        dsimp only [B]
        have he :
          (q : ℝ) ^ (1 / 10000 : ℝ) * (q : ℝ) ^ ρ *
              ((q : ℝ) ^ (ρ * (1 - ρ) / (k : ℝ)) * (q : ℝ) ^ (1 / 10000 : ℝ)) =
            (q : ℝ) ^ u := by
          rw [← Real.rpow_add hq₀, ← Real.rpow_add hq₀, ← Real.rpow_add hq₀]
          dsimp only [u]
          congr 1
          ring
        rw [← he]
        ring
  have ha : u ≤ a := by
    dsimp only [a, u]; linarith only [hhi, hbudget]
  have haJ : ρ ≤ a := by
    have h := div_nonneg (mul_nonneg hρ.1 hsplit₀) hk₀.le
    dsimp only [u] at ha
    linarith only [ha, h]
  have hb' :=
    hb.trans
      (mul_le_mul_of_nonneg_left
        ((mul_le_mul (Real.rpow_le_rpow_of_exponent_le hq₁ ha)
              (Real.rpow_le_rpow_of_exponent_le hj₁ haJ) (Real.rpow_nonneg (Nat.cast_nonneg J) _)
              (Real.rpow_nonneg hq₀.le _)).trans_eq
          (Real.mul_rpow hq₀.le (Nat.cast_nonneg J)).symm)
        hB.le)
  have hsum := congrArg (fun n : ℕ ↦ (n : ℝ)) (Finset.card_filter_add_card_filter_not (s := S) P)
  rw [Nat.cast_add] at hsum
  change (S.card : ℝ) ≤ (K + B) * ((q : ℝ) * J) ^ a
  rw [← hsum, add_mul]
  exact add_le_add (hK q J σ hqₙ hJ hlo hhi) hb'

/-- Up to real part 117/200 each conductor d may also use height d^(1/2000) minus
one quarter. On the initial strip, the multiplicity of any divisor packet whose ordinates lie
in admissible rectangles satisfies the density bound at the larger height cutoff. -/
theorem mixed_height_packet_density {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {R L q : ℕ} {σ₀ σ : ℝ} (T : Fin R → ℕ) (S : Finset (FamilyZeroOccurrence R)),
          0 < q →
            S ⊆ occurrenceLedger R σ₀ L →
            73 / 125 ≤ σ →
            σ ≤ 59 / 100 →
            (∀ o ∈ S, o.1.val + 1 ∣ q) →
            (∀ o ∈ S, σ ≤ (occurrenceValue o).re) →
            (∀ o ∈ S, |(occurrenceValue o).im| ≤ T o.1) →
            (∀ o ∈ S,
              (T o.1 : ℝ) + 1 / 4 ≤ initialPacketHeight (o.1.val + 1) ∨
                σ ≤ 117 / 200 ∧ (T o.1 : ℝ) + 1 / 4 ≤ ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ)) →
            (S.card : ℝ) ≤ K * (q : ℝ) ^ (2401 / 1000 * (1 - σ) - 1 / 2000 + η) := by
  classical
  obtain ⟨A, ha, hA⟩ := primitive_packet_height_bound
  obtain ⟨B, _, hB⟩ := primitive_lower_power_height_bound
  let C := max A B
  have hc : 1 ≤ C := ha.trans (le_max_left _ _)
  obtain ⟨D, hd, hD⟩ := divisor_sum_density_loss_at hη
  refine ⟨D * C, mul_pos hd (zero_lt_one.trans_le hc), ?_⟩
  intro R L q σ₀ σ T S hq hS hlo hhi hdiv hr ht hlog
  let a := 2401 / 1000 * (1 - σ) - 1 / 2000
  let J := S.image Sigma.fst
  let g (d : ℕ) := C * (d : ℝ) ^ a
  have hg (d : ℕ) : 0 ≤ g d := mul_nonneg (zero_le_one.trans hc) (Real.rpow_nonneg d.cast_nonneg _)
  have hi : Set.InjOn (fun j : Fin R ↦ j.val + 1) J := fun _ _ _ _ h ↦
    Fin.ext (Nat.add_right_cancel h)
  have hsub : J.image (fun j ↦ j.val + 1) ⊆ q.divisors := by
    intro d hh
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hj
    exact Nat.mem_divisors.mpr ⟨hdiv o ho, hq.ne'⟩
  calc
    _ ≤ _ := packet_card_le_rectangles T S hS hr ht
    _ ≤ ∑ j ∈ J, g (j.val + 1) := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hj
      rcases hlog o ho with h | ⟨hs, h⟩
      · exact
          (hA R o.1 σ _ hlo hhi (Nat.cast_nonneg _) h).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      · exact
          (hB R o.1 σ _ hlo hs (Nat.cast_nonneg _) h).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    _ = _ := (Finset.sum_image hi).symm
    _ ≤ ∑ d ∈ q.divisors, g d := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ ↦ hg d)
    _ ≤ (D * C) * (q : ℝ) ^ (a + η) :=
      hD q a C g
        (by
          dsimp only [a]; linarith only [hhi, hη])
        (zero_le_one.trans hc) (fun _ _ ↦ le_rfl)
    _ = _ := by rfl

/-- On the initial strip, the multiplicity of any divisor packet whose ordinates lie
in admissible rectangles satisfies the density bound at the larger height cutoff. -/
theorem log_packet_density {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {R L q : ℕ} {σ₀ σ : ℝ} (T : Fin R → ℕ) (S : Finset (FamilyZeroOccurrence R)),
          0 < q →
            S ⊆ occurrenceLedger R σ₀ L →
            73 / 125 ≤ σ →
            σ ≤ 59 / 100 →
            (∀ o ∈ S, o.1.val + 1 ∣ q) →
            (∀ o ∈ S, σ ≤ (occurrenceValue o).re) →
            (∀ o ∈ S, |(occurrenceValue o).im| ≤ T o.1) →
            (∀ o ∈ S, (T o.1 : ℝ) + 1 / 4 ≤ initialPacketHeight (o.1.val + 1)) →
            (S.card : ℝ) ≤ K * (q : ℝ) ^ (2401 / 1000 * (1 - σ) - 1 / 2000 + η) := by
  obtain ⟨K, hk, hK⟩ := mixed_height_packet_density hη
  exact
    ⟨K, hk, fun T S hq hS hlo hhi hd hr ht hcut ↦
      hK T S hq hS hlo hhi hd hr ht (fun o ho ↦ Or.inl (hcut o ho))⟩

/-- Allow the higher power cutoff in the lower substrip independently for each conductor.
Count a cell at its left edge and bound its weight at any supplied right edge b.
The exponent retains the exact contributions of both edges at level x^(83/200). -/
theorem mixed_height_cell_at_level (θ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {R L q : ℕ} {σ₀ σ x b : ℝ} (T : Fin R → ℕ) (S : Finset (FamilyZeroOccurrence R)),
          0 < q →
            S ⊆ occurrenceLedger R σ₀ L →
            73 / 125 ≤ σ →
            σ ≤ 59 / 100 →
            (∀ o ∈ S, o.1.val + 1 ∣ q) →
            (∀ o ∈ S, σ ≤ (occurrenceValue o).re) →
            (∀ o ∈ S, |(occurrenceValue o).im| ≤ T o.1) →
            (∀ o ∈ S,
              (T o.1 : ℝ) + 1 / 4 ≤ initialPacketHeight (o.1.val + 1) ∨
                σ ≤ 117 / 200 ∧ (T o.1 : ℝ) + 1 / 4 ≤ ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ)) →
            1 ≤ x →
            (q : ℝ) ≤ x ^ θ →
            (∀ o ∈ S, (occurrenceValue o).re ≤ b) →
            ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
              K * x ^ (θ * (2401 / 1000 * (1 - σ) - 1 / 2000 + η) + b) := by
  obtain ⟨C, hc, hC⟩ := mixed_height_packet_density hη
  refine ⟨2 * C, mul_pos (by norm_num only) hc, ?_⟩
  intro R L q σ₀ σ x b T S hq hS hlo hhi hd hr ht hlog hx hmod hu
  let a := 2401 / 1000 * (1 - σ) - 1 / 2000 + η
  have hx' := zero_lt_one.trans_le hx
  have ha : 0 ≤ a := by
    dsimp only [a]; linarith only [hhi, hη]
  have hp := Real.rpow_le_rpow (Nat.cast_nonneg q) hmod ha
  rw [← Real.rpow_mul hx'.le] at hp
  have hcount := (hC T S hq hS hlo hhi hd hr ht hlog).trans (mul_le_mul_of_nonneg_left hp hc.le)
  have hw := Real.rpow_nonneg hx'.le b
  have hterm (o) (ho : o ∈ S) : x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤ 2 * x ^ b := by
    have hn := (hlo.trans (hr o ho)).trans (Complex.re_le_norm (occurrenceValue o))
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num only) hn)).mpr
    apply (Real.rpow_le_rpow_of_exponent_le hx (hu o ho)).trans
    nlinarith only [mul_le_mul_of_nonneg_left hn hw, hw]
  calc
    _ ≤ ∑ _o ∈ S, 2 * x ^ b := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (2 * x ^ b) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C * x ^ (θ * a)) * (2 * x ^ b) :=
      mul_le_mul_of_nonneg_right hcount (mul_nonneg (by norm_num only) hw)
    _ = (2 * C) * x ^ (θ * a + b) := by
      rw [Real.rpow_add hx' (θ * a) b]; ring

/-- At level x^(83/200) the mixed-height cell estimate has the indicated edge exponent. -/
theorem mixed_height_cell_weight {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {R L q : ℕ} {σ₀ σ x b : ℝ} (T : Fin R → ℕ) (S : Finset (FamilyZeroOccurrence R)),
          0 < q →
            S ⊆ occurrenceLedger R σ₀ L →
            73 / 125 ≤ σ →
            σ ≤ 59 / 100 →
            (∀ o ∈ S, o.1.val + 1 ∣ q) →
            (∀ o ∈ S, σ ≤ (occurrenceValue o).re) →
            (∀ o ∈ S, |(occurrenceValue o).im| ≤ T o.1) →
            (∀ o ∈ S,
              (T o.1 : ℝ) + 1 / 4 ≤ initialPacketHeight (o.1.val + 1) ∨
                σ ≤ 117 / 200 ∧ (T o.1 : ℝ) + 1 / 4 ≤ ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ)) →
            1 ≤ x →
            (q : ℝ) ≤ x ^ (83 / 200 : ℝ) →
            (∀ o ∈ S, (occurrenceValue o).re ≤ b) →
            ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
              K * x ^ (83 / 200 * (2401 / 1000 * (1 - σ) - 1 / 2000 + η) + b) := by
  exact mixed_height_cell_at_level (83 / 200) hη

/-- Up to level x^(5/12), an initial-strip cell of width 1/100000 saves a power
of 1/100000. Retain all but 1/100000 of the conductor saving in the divisor sum. -/
theorem mixed_cell_five_twelfths :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {R L q : ℕ} {σ₀ σ x : ℝ} (T : Fin R → ℕ) (S : Finset (FamilyZeroOccurrence R)),
          0 < q →
            S ⊆ occurrenceLedger R σ₀ L →
            73 / 125 ≤ σ →
            σ ≤ 59 / 100 →
            (∀ o ∈ S, o.1.val + 1 ∣ q) →
            (∀ o ∈ S, σ ≤ (occurrenceValue o).re) →
            (∀ o ∈ S, |(occurrenceValue o).im| ≤ T o.1) →
            (∀ o ∈ S,
              (T o.1 : ℝ) + 1 / 4 ≤ initialPacketHeight (o.1.val + 1) ∨
                σ ≤ 117 / 200 ∧ (T o.1 : ℝ) + 1 / 4 ≤ ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ)) →
            1 ≤ x →
            (q : ℝ) ≤ x ^ (5 / 12 : ℝ) →
            (∀ o ∈ S, (occurrenceValue o).re ≤ σ + 1 / 100000) →
            ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
              K * x ^ (1 - 1 / 100000 : ℝ) := by
  obtain ⟨K, hk, hK⟩ :=
    mixed_height_cell_at_level (5 / 12) (by norm_num only : (0 : ℝ) < 1 / 100000)
  refine ⟨K, hk, ?_⟩
  intro R L q σ₀ σ x T S hq hS hlo hhi hd hr ht hcut hx hm hu
  apply (hK T S hq hS hlo hhi hd hr ht hcut hx hm hu).trans
  exact
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hlo])) hk.le

/-- Count a cell at its left edge and bound its weight at any supplied right edge b.
The exponent retains the exact contributions of both edges at level x^(83/200). -/
theorem packet_cell_weight_at {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {R L q : ℕ} {σ₀ σ x b : ℝ} (T : Fin R → ℕ) (S : Finset (FamilyZeroOccurrence R)),
          0 < q →
            S ⊆ occurrenceLedger R σ₀ L →
            73 / 125 ≤ σ →
            σ ≤ 59 / 100 →
            (∀ o ∈ S, o.1.val + 1 ∣ q) →
            (∀ o ∈ S, σ ≤ (occurrenceValue o).re) →
            (∀ o ∈ S, |(occurrenceValue o).im| ≤ T o.1) →
            (∀ o ∈ S, (T o.1 : ℝ) + 1 / 4 ≤ initialPacketHeight (o.1.val + 1)) →
            1 ≤ x →
            (q : ℝ) ≤ x ^ (83 / 200 : ℝ) →
            (∀ o ∈ S, (occurrenceValue o).re ≤ b) →
            ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
              K * x ^ (83 / 200 * (2401 / 1000 * (1 - σ) - 1 / 2000 + η) + b) := by
  obtain ⟨K, hk, hK⟩ := mixed_height_cell_weight hη
  exact
    ⟨K, hk, fun T S hq hS hlo hhi hd hr ht hcut ↦
      hK T S hq hS hlo hhi hd hr ht (fun o ho ↦ Or.inl (hcut o ho))⟩

/-- The weighted occurrence sum in an admissible conductor-dependent cell of width
24397/20000000 saves a power of 1/4000 uniformly for levels at most x^(83/200). -/
theorem mixed_height_cell_saving :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {R L q : ℕ} {σ₀ σ x : ℝ} (T : Fin R → ℕ) (S : Finset (FamilyZeroOccurrence R)),
          0 < q →
            S ⊆ occurrenceLedger R σ₀ L →
            73 / 125 ≤ σ →
            σ ≤ 59 / 100 →
            (∀ o ∈ S, o.1.val + 1 ∣ q) →
            (∀ o ∈ S, σ ≤ (occurrenceValue o).re) →
            (∀ o ∈ S, |(occurrenceValue o).im| ≤ T o.1) →
            (∀ o ∈ S,
              (T o.1 : ℝ) + 1 / 4 ≤ initialPacketHeight (o.1.val + 1) ∨
                σ ≤ 117 / 200 ∧ (T o.1 : ℝ) + 1 / 4 ≤ ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ)) →
            1 ≤ x →
            (q : ℝ) ≤ x ^ (83 / 200 : ℝ) →
            (∀ o ∈ S, (occurrenceValue o).re ≤ σ + 24397 / 20000000) →
            ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
              K * x ^ (1 - 1 / 4000 : ℝ) := by
  obtain ⟨K, hk, hK⟩ := mixed_height_cell_weight (by norm_num only : (0 : ℝ) < 1 / 2000)
  refine ⟨K, hk, ?_⟩
  intro R L q σ₀ σ x T S hq hS hlo hhi hd hr ht hcut hx hmod hu
  apply (hK T S hq hS hlo hhi hd hr ht hcut hx hmod hu).trans
  exact
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hhi])) hk.le

/-- The weighted occurrence sum in an admissible conductor-dependent cell of width
24397/20000000 saves a power of 1/4000 uniformly for levels at most x^(83/200). -/
theorem log_packet_cell_weight :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {R L q : ℕ} {σ₀ σ x : ℝ} (T : Fin R → ℕ) (S : Finset (FamilyZeroOccurrence R)),
          0 < q →
            S ⊆ occurrenceLedger R σ₀ L →
            73 / 125 ≤ σ →
            σ ≤ 59 / 100 →
            (∀ o ∈ S, o.1.val + 1 ∣ q) →
            (∀ o ∈ S, σ ≤ (occurrenceValue o).re) →
            (∀ o ∈ S, |(occurrenceValue o).im| ≤ T o.1) →
            (∀ o ∈ S, (T o.1 : ℝ) + 1 / 4 ≤ initialPacketHeight (o.1.val + 1)) →
            1 ≤ x →
            (q : ℝ) ≤ x ^ (83 / 200 : ℝ) →
            (∀ o ∈ S, (occurrenceValue o).re ≤ σ + 24397 / 20000000) →
            ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
              K * x ^ (1 - 1 / 4000 : ℝ) := by
  obtain ⟨K, hk, hK⟩ := mixed_height_cell_saving
  exact
    ⟨K, hk, fun T S hq hS hlo hhi hd hr ht hcut ↦
      hK T S hq hS hlo hhi hd hr ht (fun o ho ↦ Or.inl (hcut o ho))⟩

/-- Up to real part 117/200 individual zeros may use the larger conductor power height.
Across the closed initial strip, summing conductor-dependent cells preserves
the uniform power saving for the full weighted packet, including its boundary zeros. -/
theorem mixed_height_strip_weight :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {R L q : ℕ} {σ₀ x : ℝ} (T : Fin R → ℕ) (S : Finset (FamilyZeroOccurrence R)),
          0 < q →
            S ⊆ occurrenceLedger R σ₀ L →
            (∀ o ∈ S, o.1.val + 1 ∣ q) →
            (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
            (∀ o ∈ S, |(occurrenceValue o).im| ≤ T o.1) →
            (∀ o ∈ S,
              (T o.1 : ℝ) + 1 / 4 ≤ initialPacketHeight (o.1.val + 1) ∨
                (occurrenceValue o).re ≤ 117 / 200 ∧
                  (T o.1 : ℝ) + 1 / 4 ≤ ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ)) →
            1 ≤ x →
            (q : ℝ) ≤ x ^ (83 / 200 : ℝ) →
            (∀ o ∈ S, (occurrenceValue o).re ≤ 59 / 100) →
            ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
              K * x ^ (1 - 1 / 4000 : ℝ) := by
  classical
  obtain ⟨C, hc, hC⟩ := mixed_height_cell_saving
  refine ⟨7 * C, mul_pos (by norm_num only) hc, ?_⟩
  intro R L q σ₀ x T S hq hS hd hr ht hlog hx hmod hu
  let w (o : FamilyZeroOccurrence R) := x ^ (occurrenceValue o).re / ‖occurrenceValue o‖
  let e (k : ℕ) : ℝ := 73 / 125 + k / 1000
  let A := C * x ^ (1 - 1 / 4000 : ℝ)
  have cell (k : ℕ) (hk : k ≤ 6) (U : Finset (FamilyZeroOccurrence R)) (hs : U ⊆ S)
    (hl : ∀ o ∈ U, e k ≤ (occurrenceValue o).re)
    (hh : ∀ o ∈ U, (occurrenceValue o).re ≤ e k + 1 / 1000) : ∑ o ∈ U, w o ≤ A := by
    have hk' : (k : ℝ) ≤ 6 := by exact_mod_cast hk
    have hk0 := (Nat.cast_nonneg k : 0 ≤ (k : ℝ))
    exact
      hC T U hq (hs.trans hS)
        (by
          dsimp only [e]; linarith only [hk0])
        (by
          dsimp only [e]; linarith only [hk'])
        (fun o ho ↦ hd o (hs ho)) hl (fun o ho ↦ ht o (hs ho))
        (fun o ho ↦ (hlog o (hs ho)).imp_right (fun h ↦ ⟨(hl o ho).trans h.1, h.2⟩)) hx hmod
        (fun o ho ↦ (hh o ho).trans (by linarith only))
  have cover (k : ℕ) (hk : k ≤ 6) (U : Finset (FamilyZeroOccurrence R)) (hs : U ⊆ S)
    (hh : ∀ o ∈ U, (occurrenceValue o).re ≤ e k) : ∑ o ∈ U, w o ≤ (k + 1 : ℝ) * A := by
    induction k generalizing U with
    | zero =>
      have h :=
        cell 0 (Nat.zero_le _) U hs
          (fun o ho ↦ by simpa only [e, Nat.cast_zero, zero_div, add_zero] using (hr o (hs ho)))
          (fun o ho ↦ (hh o ho).trans (le_add_of_nonneg_right (by norm_num only)))
      simpa only [Nat.cast_zero, zero_add, one_mul] using h
    | succ k ih =>
      let p (o : FamilyZeroOccurrence R) := (occurrenceValue o).re ≤ e k
      have hk' := (Nat.le_succ k).trans hk
      have low :=
        ih hk' (U.filter p) ((Finset.filter_subset _ _).trans hs)
          (fun o ho ↦ (Finset.mem_filter.mp ho).2)
      have high :=
        cell k hk' (U.filter (fun o ↦ ¬p o)) ((Finset.filter_subset _ _).trans hs)
          (fun o ho ↦ le_of_not_ge (Finset.mem_filter.mp ho).2)
          (fun o ho ↦ by
            have h := hh o (Finset.mem_filter.mp ho).1
            dsimp only [e] at h ⊢
            rw [Nat.cast_succ] at h
            linarith only [h])
      rw [← Finset.sum_filter_add_sum_filter_not U p w, Nat.cast_succ, add_mul]
      simpa only [one_mul] using add_le_add low high
  have h :=
    cover 6 (le_refl _) S (Finset.Subset.refl _)
      (fun o ho ↦ by exact (hu o ho).trans_eq (by norm_num only [e, Nat.cast_ofNat]))
  change ∑ o ∈ S, w o ≤ _
  calc
    _ ≤ _ := h
    _ = _ := by rw [show ((6 : ℕ) : ℝ) + 1 = 7 by norm_num only, mul_assoc]

/-- Across the closed initial strip, summing conductor-dependent cells preserves
the uniform power saving for the full weighted packet, including its boundary zeros. -/
theorem log_packet_strip_weight :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {R L q : ℕ} {σ₀ x : ℝ} (T : Fin R → ℕ) (S : Finset (FamilyZeroOccurrence R)),
          0 < q →
            S ⊆ occurrenceLedger R σ₀ L →
            (∀ o ∈ S, o.1.val + 1 ∣ q) →
            (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
            (∀ o ∈ S, |(occurrenceValue o).im| ≤ T o.1) →
            (∀ o ∈ S, (T o.1 : ℝ) + 1 / 4 ≤ initialPacketHeight (o.1.val + 1)) →
            1 ≤ x →
            (q : ℝ) ≤ x ^ (83 / 200 : ℝ) →
            (∀ o ∈ S, (occurrenceValue o).re ≤ 59 / 100) →
            ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
              K * x ^ (1 - 1 / 4000 : ℝ) := by
  obtain ⟨K, hk, hK⟩ := mixed_height_strip_weight
  exact ⟨K, hk, fun T S hq hS hd hr ht hcut ↦ hK T S hq hS hd hr ht (fun o ho ↦ Or.inl (hcut o ho))⟩

/-- For levels up to x^(5/12), cover the closed initial strip by cells of width
1/100000. The sum over the mixed-height zeros retains the same power saving as each cell. -/
theorem mixed_strip_five_twelfths :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {R L q : ℕ} {σ₀ x : ℝ} (T : Fin R → ℕ) (S : Finset (FamilyZeroOccurrence R)),
          0 < q →
            S ⊆ occurrenceLedger R σ₀ L →
            (∀ o ∈ S, o.1.val + 1 ∣ q) →
            (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
            (∀ o ∈ S, |(occurrenceValue o).im| ≤ T o.1) →
            (∀ o ∈ S,
              (T o.1 : ℝ) + 1 / 4 ≤ initialPacketHeight (o.1.val + 1) ∨
                (occurrenceValue o).re ≤ 117 / 200 ∧
                  (T o.1 : ℝ) + 1 / 4 ≤ ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ)) →
            1 ≤ x →
            (q : ℝ) ≤ x ^ (5 / 12 : ℝ) →
            (∀ o ∈ S, (occurrenceValue o).re ≤ 59 / 100) →
            ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
              K * x ^ (1 - 1 / 100000 : ℝ) := by
  classical
  obtain ⟨C, hc, hC⟩ := mixed_cell_five_twelfths
  refine ⟨601 * C, mul_pos (by norm_num only) hc, ?_⟩
  intro R L q σ₀ x T S hq hS hd hr ht hlog hx hmod hu
  let w (o : FamilyZeroOccurrence R) := x ^ (occurrenceValue o).re / ‖occurrenceValue o‖
  let e (k : ℕ) : ℝ := 73 / 125 + k / 100000
  let A := C * x ^ (1 - 1 / 100000 : ℝ)
  have cell (k : ℕ) (hk : k ≤ 600) (U : Finset (FamilyZeroOccurrence R)) (hs : U ⊆ S)
    (hl : ∀ o ∈ U, e k ≤ (occurrenceValue o).re)
    (hh : ∀ o ∈ U, (occurrenceValue o).re ≤ e k + 1 / 100000) : ∑ o ∈ U, w o ≤ A := by
    have hk' : (k : ℝ) ≤ 600 := by exact_mod_cast hk
    have hk0 := (Nat.cast_nonneg k : 0 ≤ (k : ℝ))
    exact
      hC T U hq (hs.trans hS)
        (by
          dsimp only [e]; linarith only [hk0])
        (by
          dsimp only [e]; linarith only [hk'])
        (fun o ho ↦ hd o (hs ho)) hl (fun o ho ↦ ht o (hs ho))
        (fun o ho ↦ (hlog o (hs ho)).imp_right (fun h ↦ ⟨(hl o ho).trans h.1, h.2⟩)) hx hmod hh
  have cover (k : ℕ) (hk : k ≤ 600) (U : Finset (FamilyZeroOccurrence R)) (hs : U ⊆ S)
    (hh : ∀ o ∈ U, (occurrenceValue o).re ≤ e k) : ∑ o ∈ U, w o ≤ (k + 1 : ℝ) * A := by
    induction k generalizing U with
    | zero =>
      have h :=
        cell 0 (Nat.zero_le _) U hs
          (fun o ho ↦ by simpa only [e, Nat.cast_zero, zero_div, add_zero] using (hr o (hs ho)))
          (fun o ho ↦ (hh o ho).trans (le_add_of_nonneg_right (by norm_num only)))
      simpa only [Nat.cast_zero, zero_add, one_mul] using h
    | succ k ih =>
      let p (o : FamilyZeroOccurrence R) := (occurrenceValue o).re ≤ e k
      have hk' := (Nat.le_succ k).trans hk
      have low :=
        ih hk' (U.filter p) ((Finset.filter_subset _ _).trans hs)
          (fun o ho ↦ (Finset.mem_filter.mp ho).2)
      have high :=
        cell k hk' (U.filter (fun o ↦ ¬p o)) ((Finset.filter_subset _ _).trans hs)
          (fun o ho ↦ le_of_not_ge (Finset.mem_filter.mp ho).2)
          (fun o ho ↦ by
            have h := hh o (Finset.mem_filter.mp ho).1
            dsimp only [e] at h ⊢
            rw [Nat.cast_succ] at h
            linarith only [h])
      rw [← Finset.sum_filter_add_sum_filter_not U p w, Nat.cast_succ, add_mul]
      simpa only [one_mul] using add_le_add low high
  have h :=
    cover 600 (le_refl _) S (Finset.Subset.refl _)
      (fun o ho ↦ by exact (hu o ho).trans_eq (by norm_num only [e, Nat.cast_ofNat]))
  change ∑ o ∈ S, w o ≤ _
  calc
    _ ≤ _ := h
    _ = _ := by rw [show ((600 : ℕ) : ℝ) + 1 = 601 by norm_num only, mul_assoc]

/-- At level x^(5/12), count the last cell at real part 59/100 and bound its weight
at γ. Add its contribution to the initial strip with the larger of the two exponents. -/
theorem five_twelfths_extended_weight {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {R L q : ℕ} {σ₀ x γ : ℝ} (T : Fin R → ℕ) (S : Finset (FamilyZeroOccurrence R)),
          0 < q →
            S ⊆ occurrenceLedger R σ₀ L →
            (∀ o ∈ S, o.1.val + 1 ∣ q) →
            (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
            (∀ o ∈ S, |(occurrenceValue o).im| ≤ T o.1) →
            (∀ o ∈ S,
              (T o.1 : ℝ) + 1 / 4 ≤ initialPacketHeight (o.1.val + 1) ∨
                (occurrenceValue o).re ≤ 117 / 200 ∧
                  (T o.1 : ℝ) + 1 / 4 ≤ ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ)) →
            1 ≤ x →
            (q : ℝ) ≤ x ^ (5 / 12 : ℝ) →
            (∀ o ∈ S, (occurrenceValue o).re ≤ γ) →
            ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
              K * x ^ max (1 - 1 / 100000 : ℝ) (32797 / 80000 + 5 / 12 * η + γ) := by
  classical
  obtain ⟨K, hk, hK⟩ := mixed_strip_five_twelfths
  obtain ⟨C, hc, hC⟩ := mixed_height_cell_at_level (5 / 12) hη
  refine ⟨K + C, add_pos hk hc, ?_⟩
  intro R L q σ₀ x γ T S hq hS hd hlo ht hlog hx hmod hhi
  let p (o : FamilyZeroOccurrence R) := (occurrenceValue o).re ≤ 59 / 100
  have hs := Finset.filter_subset p S
  have hn := Finset.filter_subset (fun o ↦ ¬p o) S
  have h₁ :=
    hK T (S.filter p) hq (hs.trans hS) (fun o ho ↦ hd o (hs ho)) (fun o ho ↦ hlo o (hs ho))
      (fun o ho ↦ ht o (hs ho)) (fun o ho ↦ hlog o (hs ho)) hx hmod
      (fun _ ho ↦ (Finset.mem_filter.mp ho).2)
  have h₂ :=
    hC (σ := 59 / 100) T (S.filter (fun o ↦ ¬p o)) hq (hn.trans hS) (by norm_num only) le_rfl
      (fun o ho ↦ hd o (hn ho)) (fun _ ho ↦ le_of_not_ge (Finset.mem_filter.mp ho).2)
      (fun o ho ↦ ht o (hn ho))
      (fun o ho ↦
        (hlog o (hn ho)).imp_right
          (fun h ↦ ⟨(le_of_not_ge (Finset.mem_filter.mp ho).2).trans h.1, h.2⟩))
      hx hmod (fun o ho ↦ hhi o (hn ho))
  rw [← Finset.sum_filter_add_sum_filter_not S p, add_mul]
  apply add_le_add (h₁.trans ?_) (h₂.trans ?_)
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _)) hk.le
  · apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx _) hc.le
    exact
      (show
            5 / 12 * (2401 / 1000 * (1 - 59 / 100) - 1 / 2000 + η) + γ =
              32797 / 80000 + 5 / 12 * η + γ
            by ring).le.trans
        (le_max_right _ _)

/-- For γ < 47203/80000 the mixed-height zeros up to γ cost at most εx eventually,
uniformly for levels up to x^(5/12). Balance the divisor loss against the remaining gap. -/
theorem five_twelfths_ordinate_window {ε : ℝ} (hε : 0 < ε) (γ : ℝ := 59 / 100)
    (hγ : γ < 47203 / 80000 := by norm_num only) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ {R L q : ℕ} {σ₀ : ℝ} (T : Fin R → ℕ) (S : Finset (FamilyZeroOccurrence R)),
        0 < q →
          S ⊆ occurrenceLedger R σ₀ L →
          (∀ o ∈ S, o.1.val + 1 ∣ q) →
          (q : ℝ) ≤ x ^ (5 / 12 : ℝ) →
          (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
          ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
            ε * x +
              ∑
                o ∈
                  S.filter
                    (fun o ↦
                      γ < (occurrenceValue o).re ∨
                        T o.1 < |(occurrenceValue o).im| ∨
                        initialPacketHeight (o.1.val + 1) < (T o.1 : ℝ) + 1 / 4 ∧
                          (117 / 200 < (occurrenceValue o).re ∨
                            ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ) < (T o.1 : ℝ) + 1 / 4)),
                x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  classical
  let η : ℝ := 47203 / 80000 - γ
  have hη : 0 < η := sub_pos.mpr hγ
  obtain ⟨K, _, hK⟩ := five_twelfths_extended_weight hη
  let a := max (1 - 1 / 100000 : ℝ) (32797 / 80000 + 5 / 12 * η + γ)
  have ha : 0 < 1 - a := by
    apply sub_pos.mpr (max_lt _ _)
    · norm_num only
    · dsimp only [η]; linarith only [hγ]
  filter_upwards [(tendsto_rpow_atTop ha).eventually_ge_atTop (K / ε),
    Filter.eventually_gt_atTop (1 : ℝ)] with x hpow hx
  intro R L q σ₀ T S hq hS hd hmod hlo
  let p (o : FamilyZeroOccurrence R) :=
    (occurrenceValue o).re ≤ γ ∧
      |(occurrenceValue o).im| ≤ T o.1 ∧
      ((T o.1 : ℝ) + 1 / 4 ≤ initialPacketHeight (o.1.val + 1) ∨
        (occurrenceValue o).re ≤ 117 / 200 ∧
          (T o.1 : ℝ) + 1 / 4 ≤ ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ))
  have hs := Finset.filter_subset p S
  have h :=
    hK T (S.filter p) hq (hs.trans hS) (fun o ho ↦ hd o (hs ho)) (fun o ho ↦ hlo o (hs ho))
      (fun _ ho ↦ (Finset.mem_filter.mp ho).2.2.1) (fun _ ho ↦ (Finset.mem_filter.mp ho).2.2.2)
      hx.le hmod (fun _ ho ↦ (Finset.mem_filter.mp ho).2.1)
  have hp := zero_lt_one.trans hx
  have he : K * x ^ a ≤ ε * x := by
    calc
      _ ≤ (x ^ (1 - a) * ε) * x ^ a :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hpow) (Real.rpow_nonneg hp.le _)
      _ = ε * (x ^ (1 - a) * x ^ a) := by ring
      _ = _ := by rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
  rw [←
    Finset.sum_filter_add_sum_filter_not S p
      (fun o ↦ x ^ (occurrenceValue o).re / ‖occurrenceValue o‖)]
  apply add_le_add (h.trans he)
  apply le_of_eq
  congr 1
  ext o
  simp only [Finset.mem_filter, p, not_and_or, not_or, not_le]

/-- At level x^(5/12) the mixed-height initial strip costs at most εx eventually.
Splitting the occurrence sum leaves only zeros outside the strip or its height bounds. -/
theorem five_twelfths_packet_remainder {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ {R L q : ℕ} {σ₀ : ℝ} (T : Fin R → ℕ) (S : Finset (FamilyZeroOccurrence R)),
        0 < q →
          S ⊆ occurrenceLedger R σ₀ L →
          (∀ o ∈ S, o.1.val + 1 ∣ q) →
          (q : ℝ) ≤ x ^ (5 / 12 : ℝ) →
          (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
          ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
            ε * x +
              ∑
                o ∈
                  S.filter
                    (fun o ↦
                      59 / 100 < (occurrenceValue o).re ∨
                        T o.1 < |(occurrenceValue o).im| ∨
                        initialPacketHeight (o.1.val + 1) < (T o.1 : ℝ) + 1 / 4 ∧
                          (117 / 200 < (occurrenceValue o).re ∨
                            ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ) < (T o.1 : ℝ) + 1 / 4)),
                x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  exact five_twelfths_ordinate_window hε (59 / 100) (by norm_num only)

/-- For a variable right edge, combine the initial strip with a final cell counted at 0.59.
The maximum of the two exponents governs the whole weighted sum. -/
theorem mixed_height_extended_weight {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {R L q : ℕ} {σ₀ x γ : ℝ} (T : Fin R → ℕ) (S : Finset (FamilyZeroOccurrence R)),
          0 < q →
            S ⊆ occurrenceLedger R σ₀ L →
            (∀ o ∈ S, o.1.val + 1 ∣ q) →
            (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
            (∀ o ∈ S, |(occurrenceValue o).im| ≤ T o.1) →
            (∀ o ∈ S,
              (T o.1 : ℝ) + 1 / 4 ≤ initialPacketHeight (o.1.val + 1) ∨
                (occurrenceValue o).re ≤ 117 / 200 ∧
                  (T o.1 : ℝ) + 1 / 4 ≤ ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ)) →
            1 ≤ x →
            (q : ℝ) ≤ x ^ (83 / 200 : ℝ) →
            (∀ o ∈ S, (occurrenceValue o).re ≤ γ) →
            ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
              K * x ^ max (1 - 1 / 4000 : ℝ) (8166453 / 20000000 + 83 / 200 * η + γ) := by
  classical
  obtain ⟨K, hk, hK⟩ := mixed_height_strip_weight
  obtain ⟨C, hc, hC⟩ := packet_cell_weight_at hη
  refine ⟨K + C, add_pos hk hc, ?_⟩
  intro R L q σ₀ x γ T S hq hS hd hlo ht hlog hx hmod hhi
  let p (o : FamilyZeroOccurrence R) := (occurrenceValue o).re ≤ 59 / 100
  have hs := Finset.filter_subset p S
  have hn := Finset.filter_subset (fun o ↦ ¬p o) S
  have h₁ :=
    hK T (S.filter p) hq (hs.trans hS) (fun o ho ↦ hd o (hs ho)) (fun o ho ↦ hlo o (hs ho))
      (fun o ho ↦ ht o (hs ho)) (fun o ho ↦ hlog o (hs ho)) hx hmod
      (fun _ ho ↦ (Finset.mem_filter.mp ho).2)
  have h₂ :=
    hC (σ := 59 / 100) T (S.filter (fun o ↦ ¬p o)) hq (hn.trans hS) (by norm_num only) le_rfl
      (fun o ho ↦ hd o (hn ho)) (fun _ ho ↦ le_of_not_ge (Finset.mem_filter.mp ho).2)
      (fun o ho ↦ ht o (hn ho))
      (fun o ho ↦
        (hlog o (hn ho)).resolve_right
          (fun h ↦
            (Finset.mem_filter.mp ho).2
              (h.1.trans (by norm_num only : (117 / 200 : ℝ) ≤ 59 / 100))))
      hx hmod (fun o ho ↦ hhi o (hn ho))
  rw [← Finset.sum_filter_add_sum_filter_not S p, add_mul]
  apply add_le_add (h₁.trans ?_) (h₂.trans ?_)
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _)) hk.le
  · apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx _) hc.le
    exact
      (show
            83 / 200 * (2401 / 1000 * (1 - 59 / 100) - 1 / 2000 + η) + γ =
              8166453 / 20000000 + 83 / 200 * η + γ
            by ring).le.trans
        (le_max_right _ _)

/-- Use the original conductor height at every real part in the extended strip. -/
theorem log_packet_extended_weight {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {R L q : ℕ} {σ₀ x γ : ℝ} (T : Fin R → ℕ) (S : Finset (FamilyZeroOccurrence R)),
          0 < q →
            S ⊆ occurrenceLedger R σ₀ L →
            (∀ o ∈ S, o.1.val + 1 ∣ q) →
            (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
            (∀ o ∈ S, |(occurrenceValue o).im| ≤ T o.1) →
            (∀ o ∈ S, (T o.1 : ℝ) + 1 / 4 ≤ initialPacketHeight (o.1.val + 1)) →
            1 ≤ x →
            (q : ℝ) ≤ x ^ (83 / 200 : ℝ) →
            (∀ o ∈ S, (occurrenceValue o).re ≤ γ) →
            ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
              K * x ^ max (1 - 1 / 4000 : ℝ) (8166453 / 20000000 + 83 / 200 * η + γ) := by
  obtain ⟨K, hk, hK⟩ := mixed_height_extended_weight hη
  exact
    ⟨K, hk, fun T S hq hS hd hlo ht hcut ↦ hK T S hq hS hd hlo ht (fun o ho ↦ Or.inl (hcut o ho))⟩

/-- For large x the zeros covered by the mixed conductor heights contribute at most εx.
The remaining sum only includes zeros outside the real edge or the admissible heights. -/
theorem mixed_height_packet_remainder {ε : ℝ} (hε : 0 < ε) (γ : ℝ := 11824397 / 20000000)
    (hγ : γ < 11833547 / 20000000 := by norm_num only) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ {R L q : ℕ} {σ₀ : ℝ} (T : Fin R → ℕ) (S : Finset (FamilyZeroOccurrence R)),
        0 < q →
          S ⊆ occurrenceLedger R σ₀ L →
          (∀ o ∈ S, o.1.val + 1 ∣ q) →
          (q : ℝ) ≤ x ^ (83 / 200 : ℝ) →
          (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
          ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
            ε * x +
              ∑
                o ∈
                  S.filter
                    (fun o ↦
                      γ < (occurrenceValue o).re ∨
                        T o.1 < |(occurrenceValue o).im| ∨
                        initialPacketHeight (o.1.val + 1) < (T o.1 : ℝ) + 1 / 4 ∧
                          (117 / 200 < (occurrenceValue o).re ∨
                            ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ) < (T o.1 : ℝ) + 1 / 4)),
                x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  classical
  let η : ℝ := 11833547 / 20000000 - γ
  have hη : 0 < η := sub_pos.mpr hγ
  obtain ⟨K, _, hK⟩ := mixed_height_extended_weight hη
  let a := max (1 - 1 / 4000 : ℝ) (8166453 / 20000000 + 83 / 200 * η + γ)
  have ha : 0 < 1 - a := by
    apply sub_pos.mpr (max_lt _ _)
    · norm_num only
    · dsimp only [η]; linarith only [hγ]
  filter_upwards [(tendsto_rpow_atTop ha).eventually_ge_atTop (K / ε),
    Filter.eventually_gt_atTop (1 : ℝ)] with x hpow hx
  intro R L q σ₀ T S hq hS hd hmod hlo
  let p (o : FamilyZeroOccurrence R) :=
    (occurrenceValue o).re ≤ γ ∧
      |(occurrenceValue o).im| ≤ T o.1 ∧
      ((T o.1 : ℝ) + 1 / 4 ≤ initialPacketHeight (o.1.val + 1) ∨
        (occurrenceValue o).re ≤ 117 / 200 ∧
          (T o.1 : ℝ) + 1 / 4 ≤ ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ))
  have hs := Finset.filter_subset p S
  have h :=
    hK T (S.filter p) hq (hs.trans hS) (fun o ho ↦ hd o (hs ho)) (fun o ho ↦ hlo o (hs ho))
      (fun _ ho ↦ (Finset.mem_filter.mp ho).2.2.1) (fun _ ho ↦ (Finset.mem_filter.mp ho).2.2.2)
      hx.le hmod (fun _ ho ↦ (Finset.mem_filter.mp ho).2.1)
  have hp := zero_lt_one.trans hx
  have he : K * x ^ a ≤ ε * x := by
    calc
      _ ≤ (x ^ (1 - a) * ε) * x ^ a :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hpow) (Real.rpow_nonneg hp.le _)
      _ = ε * (x ^ (1 - a) * x ^ a) := by ring
      _ = _ := by rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
  rw [←
    Finset.sum_filter_add_sum_filter_not S p
      (fun o ↦ x ^ (occurrenceValue o).re / ‖occurrenceValue o‖)]
  apply add_le_add (h.trans he)
  apply le_of_eq
  congr 1
  ext o
  simp only [Finset.mem_filter, p, not_and_or, not_or, not_le]

/-- For any choice of conductor heights, the part of a divisor packet lying in the
initial strip and within the admissible conductor rectangles costs at most εx
eventually. The threshold in x is independent of the heights and the packet. -/
theorem log_packet_remainder {ε : ℝ} (hε : 0 < ε) (γ : ℝ := 11824397 / 20000000)
    (hγ : γ < 11833547 / 20000000 := by norm_num only) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ {R L q : ℕ} {σ₀ : ℝ} (T : Fin R → ℕ) (S : Finset (FamilyZeroOccurrence R)),
        0 < q →
          S ⊆ occurrenceLedger R σ₀ L →
          (∀ o ∈ S, o.1.val + 1 ∣ q) →
          (q : ℝ) ≤ x ^ (83 / 200 : ℝ) →
          (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
          ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
            ε * x +
              ∑
                o ∈
                  S.filter
                    (fun o ↦
                      γ < (occurrenceValue o).re ∨
                        T o.1 < |(occurrenceValue o).im| ∨
                        initialPacketHeight (o.1.val + 1) < (T o.1 : ℝ) + 1 / 4),
                x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  classical
  let η : ℝ := 11833547 / 20000000 - γ
  have hη : 0 < η := sub_pos.mpr hγ
  obtain ⟨K, _, hK⟩ := log_packet_extended_weight hη
  let a := max (1 - 1 / 4000 : ℝ) (8166453 / 20000000 + 83 / 200 * η + γ)
  have ha : 0 < 1 - a := by
    apply sub_pos.mpr (max_lt _ _)
    · norm_num only
    · dsimp only [η]; linarith only [hγ]
  filter_upwards [(tendsto_rpow_atTop ha).eventually_ge_atTop (K / ε),
    Filter.eventually_gt_atTop (1 : ℝ)] with x hpow hx
  intro R L q σ₀ T S hq hS hd hmod hlo
  let p (o : FamilyZeroOccurrence R) :=
    (occurrenceValue o).re ≤ γ ∧
      |(occurrenceValue o).im| ≤ T o.1 ∧ (T o.1 : ℝ) + 1 / 4 ≤ initialPacketHeight (o.1.val + 1)
  have hs := Finset.filter_subset p S
  have h :=
    hK T (S.filter p) hq (hs.trans hS) (fun o ho ↦ hd o (hs ho)) (fun o ho ↦ hlo o (hs ho))
      (fun _ ho ↦ (Finset.mem_filter.mp ho).2.2.1) (fun _ ho ↦ (Finset.mem_filter.mp ho).2.2.2)
      hx.le hmod (fun _ ho ↦ (Finset.mem_filter.mp ho).2.1)
  have hp := zero_lt_one.trans hx
  have he : K * x ^ a ≤ ε * x := by
    calc
      _ ≤ (x ^ (1 - a) * ε) * x ^ a :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hpow) (Real.rpow_nonneg hp.le _)
      _ = ε * (x ^ (1 - a) * x ^ a) := by ring
      _ = _ := by rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
  rw [←
    Finset.sum_filter_add_sum_filter_not S p
      (fun o ↦ x ^ (occurrenceValue o).re / ‖occurrenceValue o‖)]
  apply add_le_add (h.trans he)
  apply le_of_eq
  congr 1
  ext o
  simp only [Finset.mem_filter, p, not_and_or, not_le]

/-- Eventual mixed-height remainder bound at a fixed distribution exponent and real edge. -/
private def MixedPacketWindow (θ γ : ℝ) : Prop :=
  ∀ {v : ℝ},
    0 < v →
      ∀ᶠ x : ℝ in Filter.atTop,
        ∀ {R L q : ℕ} {σ₀ : ℝ} (T : Fin R → ℕ) (S : Finset (FamilyZeroOccurrence R)),
          0 < q →
            S ⊆ occurrenceLedger R σ₀ L →
            (∀ o ∈ S, o.1.val + 1 ∣ q) →
            (q : ℝ) ≤ x ^ θ →
            (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
            ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
              v * x +
                ∑
                  o ∈
                    S.filter
                      (fun o ↦
                        γ < (occurrenceValue o).re ∨
                          T o.1 < |(occurrenceValue o).im| ∨
                          initialPacketHeight (o.1.val + 1) < (T o.1 : ℝ) + 1 / 4 ∧
                            (117 / 200 < (occurrenceValue o).re ∨
                              ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ) < (T o.1 : ℝ) + 1 / 4)),
                  x ^ (occurrenceValue o).re / ‖occurrenceValue o‖

/-- Round the original conductor cutoff down to an integer height in the packet bound. -/
private theorem base_ordinate_of_window {θ γ : ℝ} (hw : MixedPacketWindow θ γ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ {R L q : ℕ} {σ₀ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
        0 < q →
          S ⊆ occurrenceLedger R σ₀ L →
          (∀ o ∈ S, o.1.val + 1 ∣ q) →
          (q : ℝ) ≤ x ^ θ →
          (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
          ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
            ε * x +
              ∑
                o ∈
                  S.filter
                    (fun o ↦
                      γ < (occurrenceValue o).re ∨
                        initialPacketHeight (o.1.val + 1) <
                          (⌈|(occurrenceValue o).im|⌉₊ : ℝ) + 1 / 4),
                x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  classical
  filter_upwards [hw hε, Filter.eventually_ge_atTop (1 : ℝ)] with x h hx
  intro R L q σ₀ S hq hS hd hmod hlo
  let T (j : Fin R) := ⌊initialPacketHeight (j.val + 1) - 1 / 4⌋₊
  apply (h T S hq hS hd hmod hlo).trans
  apply add_le_add_right
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro o ho
    obtain ⟨hs, hbad⟩ := Finset.mem_filter.mp ho
    refine Finset.mem_filter.mpr ⟨hs, ?_⟩
    by_contra! hn
    obtain ⟨hr, hi⟩ := hn
    have hb : (⌈|(occurrenceValue o).im|⌉₊ : ℝ) ≤ initialPacketHeight (o.1.val + 1) - 1 / 4 := by
      linarith only [hi]
    have ht : ⌈|(occurrenceValue o).im|⌉₊ ≤ T o.1 := Nat.le_floor hb
    have hf := Nat.floor_le ((Nat.cast_nonneg _).trans hb)
    rcases hbad with hbad | hbad | ⟨hbad, _⟩
    · exact (not_lt_of_ge hr) hbad
    · exact (not_lt_of_ge ((Nat.le_ceil _).trans (Nat.cast_le.mpr ht))) hbad
    · change initialPacketHeight (o.1.val + 1) < (⌊_⌋₊ : ℝ) + 1 / 4 at hbad
      linarith only [hf, hbad]
  · intro o _ _
    exact div_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _) (norm_nonneg _)

/-- Apply the second height cutoff to the residual packet using half the error each time. -/
private theorem mixed_ordinate_of_window {θ γ : ℝ} (hw : MixedPacketWindow θ γ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ {R L q : ℕ} {σ₀ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
        0 < q →
          S ⊆ occurrenceLedger R σ₀ L →
          (∀ o ∈ S, o.1.val + 1 ∣ q) →
          (q : ℝ) ≤ x ^ θ →
          (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
          ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
            ε * x +
              ∑
                o ∈
                  S.filter
                    (fun o ↦
                      γ < (occurrenceValue o).re ∨
                        initialPacketHeight (o.1.val + 1) <
                            (⌈|(occurrenceValue o).im|⌉₊ : ℝ) + 1 / 4 ∧
                          (117 / 200 < (occurrenceValue o).re ∨
                            ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ) <
                              (⌈|(occurrenceValue o).im|⌉₊ : ℝ) + 1 / 4)),
                x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  classical
  filter_upwards [base_ordinate_of_window hw (half_pos hε), hw (half_pos hε),
    Filter.eventually_ge_atTop (1 : ℝ)] with x h₀ h₁ hx
  intro R L q σ₀ S hq hS hd hmod hlo
  let U :=
    S.filter
      (fun o ↦
        γ < (occurrenceValue o).re ∨
          initialPacketHeight (o.1.val + 1) < (⌈|(occurrenceValue o).im|⌉₊ : ℝ) + 1 / 4)
  have hs : U ⊆ S := Finset.filter_subset _ _
  let P (j : Fin R) := ((j.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ)
  let T (j : Fin R) := ⌊P j - 1 / 4⌋₊
  have h := h₁ T U hq (hs.trans hS) (fun o ho ↦ hd o (hs ho)) hmod (fun o ho ↦ hlo o (hs ho))
  apply (h₀ S hq hS hd hmod hlo).trans
  rw [show ε * x = ε / 2 * x + ε / 2 * x by ring, add_assoc]
  apply add_le_add_right
  apply h.trans
  apply add_le_add_right
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro o ho
    obtain ⟨hu, hb⟩ := Finset.mem_filter.mp ho
    obtain ⟨hs', old⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hs', ?_⟩
    rcases old with hr | old
    · exact Or.inl hr
    by_cases hr : γ < (occurrenceValue o).re
    · exact Or.inl hr
    refine Or.inr ⟨old, ?_⟩
    by_contra! hn
    obtain ⟨hl, hi⟩ := hn
    have hc : (⌈|(occurrenceValue o).im|⌉₊ : ℝ) ≤ P o.1 - 1 / 4 := by
      change _ ≤ P o.1 at hi
      linarith only [hi]
    have ht : ⌈|(occurrenceValue o).im|⌉₊ ≤ T o.1 := Nat.le_floor hc
    have hf := Nat.floor_le ((Nat.cast_nonneg _).trans hc)
    rcases hb with hb | hb | ⟨_, hb | hb⟩
    · exact hr hb
    · exact (not_lt_of_ge ((Nat.le_ceil _).trans (Nat.cast_le.mpr ht))) hb
    · exact (not_lt_of_ge hl) hb
    · change P o.1 < (⌊P o.1 - 1 / 4⌋₊ : ℝ) + 1 / 4 at hb
      linarith only [hb, hf]
  · intro o _ _
    exact div_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _) (norm_nonneg _)

/-- Choosing the largest natural height below each conductor cutoff removes all
initial-strip zeros whose rounded ordinate plus one quarter fits within the conductor cutoff. -/
theorem log_height_remainder {ε : ℝ} (hε : 0 < ε) (γ : ℝ := 11824397 / 20000000)
    (hγ : γ < 11833547 / 20000000 := by norm_num only) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ {R L q : ℕ} {σ₀ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
        0 < q →
          S ⊆ occurrenceLedger R σ₀ L →
          (∀ o ∈ S, o.1.val + 1 ∣ q) →
          (q : ℝ) ≤ x ^ (83 / 200 : ℝ) →
          (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
          ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
            ε * x +
              ∑
                o ∈
                  S.filter
                    (fun o ↦
                      γ < (occurrenceValue o).re ∨
                        initialPacketHeight (o.1.val + 1) <
                          (⌈|(occurrenceValue o).im|⌉₊ : ℝ) + 1 / 4),
                x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  exact base_ordinate_of_window (fun hv ↦ mixed_height_packet_remainder hv γ hγ) hε

/-- For sufficiently large x the rounded ordinates determine which zeros may be removed
at cost εx. Below real part 117/200 inclusive the larger conductor power also applies.
Apply the two height estimates in succession, allocating half the error to each. -/
theorem mixed_ordinate_remainder {ε : ℝ} (hε : 0 < ε) (γ : ℝ := 11824397 / 20000000)
    (hγ : γ < 11833547 / 20000000 := by norm_num only) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ {R L q : ℕ} {σ₀ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
        0 < q →
          S ⊆ occurrenceLedger R σ₀ L →
          (∀ o ∈ S, o.1.val + 1 ∣ q) →
          (q : ℝ) ≤ x ^ (83 / 200 : ℝ) →
          (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
          ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
            ε * x +
              ∑
                o ∈
                  S.filter
                    (fun o ↦
                      γ < (occurrenceValue o).re ∨
                        initialPacketHeight (o.1.val + 1) <
                            (⌈|(occurrenceValue o).im|⌉₊ : ℝ) + 1 / 4 ∧
                          (117 / 200 < (occurrenceValue o).re ∨
                            ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ) <
                              (⌈|(occurrenceValue o).im|⌉₊ : ℝ) + 1 / 4)),
                x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  exact mixed_ordinate_of_window (fun hv ↦ mixed_height_packet_remainder hv γ hγ) hε

/-- At level x^(5/12), remove zeros below γ using their rounded ordinates. Below
117/200 inclusive the additional conductor cutoff d^(1/2000) applies. -/
theorem five_twelfths_ordinate_remainder {ε : ℝ} (hε : 0 < ε) (γ : ℝ := 59 / 100)
    (hγ : γ < 47203 / 80000 := by norm_num only) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ {R L q : ℕ} {σ₀ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
        0 < q →
          S ⊆ occurrenceLedger R σ₀ L →
          (∀ o ∈ S, o.1.val + 1 ∣ q) →
          (q : ℝ) ≤ x ^ (5 / 12 : ℝ) →
          (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
          ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
            ε * x +
              ∑
                o ∈
                  S.filter
                    (fun o ↦
                      γ < (occurrenceValue o).re ∨
                        initialPacketHeight (o.1.val + 1) <
                            (⌈|(occurrenceValue o).im|⌉₊ : ℝ) + 1 / 4 ∧
                          (117 / 200 < (occurrenceValue o).re ∨
                            ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ) <
                              (⌈|(occurrenceValue o).im|⌉₊ : ℝ) + 1 / 4)),
                x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  exact mixed_ordinate_of_window (fun hv ↦ five_twelfths_ordinate_window hv γ hγ) hε

/-- A single positive diagonal gap, no larger than the requested gap, absorbs every
rectangle in a fixed finite family strictly below u+s=1. Thus the family need
not be supplied separately in the residual zero-sum condition. -/
theorem conductor_rectangle_gap (F : Finset (ℝ × ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (hF : ∀ f ∈ F, f.1 + f.2 < 1) :
    ∃ e : ℝ, 0 < e ∧ e ≤ δ ∧ ∀ u s : ℝ, 1 - e < u + s → ∀ f ∈ F, f.1 < u ∨ f.2 < s := by
  classical
    induction F using Finset.induction_on with
  | empty => exact ⟨δ, hδ, le_rfl, fun _ _ _ f hf ↦ False.elim (Finset.notMem_empty f hf)⟩
  | insert f F hf
    ih =>
    obtain ⟨e, he, heδ, h⟩ := ih (fun p hp ↦ hF p (Finset.mem_insert_of_mem hp))
    let e' := min e (1 - (f.1 + f.2))
    refine
      ⟨e', lt_min he (sub_pos.mpr (hF f (Finset.mem_insert_self _ _))), (min_le_left _ _).trans heδ,
        ?_⟩
    intro u s hus p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · by_contra! hn
      linarith only [hus, min_le_right e (1 - (p.1 + p.2)), hn.1, hn.2]
    · exact h u s (lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) 1) hus) p hp

/-- At the witness truncation height, discard both the conductor-height rectangles
and the region below the conductor diagonal. Each removed part costs at most half
of the prescribed error, uniformly in the level and in the packet. -/
theorem conductor_height_remainder {ε : ℝ} (hε : 0 < ε) (γ : ℝ) (hγ : γ < 11833547 / 20000000)
    (δ : ℝ := 1 / 1000) (hδ : 0 < δ := by norm_num only) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ {R q : ℕ} {σ₀ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
        0 < q →
          S ⊆ occurrenceLedger R σ₀ (⌈x⌉₊ + 2) →
          (∀ o ∈ S, o.1.val + 1 ∣ q) →
          (q : ℝ) ≤ x ^ (83 / 200 : ℝ) →
          (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
          ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
            ε * x +
              ∑
                o ∈
                  S.filter
                    (fun o ↦
                      1 - δ < Real.log (o.1.val + 1 : ℕ) / Real.log x + (occurrenceValue o).re ∧
                        (γ < (occurrenceValue o).re ∨
                          initialPacketHeight (o.1.val + 1) <
                            (⌈|(occurrenceValue o).im|⌉₊ : ℝ) + 1 / 4)),
                x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  classical
  filter_upwards [diagonal_conductor_remainder hδ (half_pos hε),
    log_height_remainder (half_pos hε) γ hγ] with x h₀ h₁
  intro R q σ₀ S hq hS hd hmod hlo
  let A (o : FamilyZeroOccurrence R) :=
    1 - δ < Real.log (o.1.val + 1 : ℕ) / Real.log x + (occurrenceValue o).re
  let U := S.filter A
  have hU := Finset.filter_subset A S
  have hz := h₀ S hq hmod hS hlo hd
  have hu := h₁ U hq (hU.trans hS) (fun o ho ↦ hd o (hU ho)) hmod (fun o ho ↦ hlo o (hU ho))
  simp only [Finset.filter_filter, U, A] at hu
  linarith only [hz, hu]

/-- At level x^(5/12), remove zeros on the small-conductor side of the diagonal and
those within the mixed ordinate cutoffs, sharing an error of εx between the two regions. -/
theorem five_twelfths_diagonal_remainder {ε : ℝ} (hε : 0 < ε) (γ : ℝ) (hγ : γ < 47203 / 80000)
    (δ : ℝ := 1 / 1000) (hδ : 0 < δ := by norm_num only) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ {R q : ℕ} {σ₀ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
        0 < q →
          S ⊆ occurrenceLedger R σ₀ (⌈x⌉₊ + 2) →
          (∀ o ∈ S, o.1.val + 1 ∣ q) →
          (q : ℝ) ≤ x ^ (5 / 12 : ℝ) →
          (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
          ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
            ε * x +
              ∑
                o ∈
                  S.filter
                    (fun o ↦
                      1 - δ < Real.log (o.1.val + 1 : ℕ) / Real.log x + (occurrenceValue o).re ∧
                        (γ < (occurrenceValue o).re ∨
                          initialPacketHeight (o.1.val + 1) <
                              (⌈|(occurrenceValue o).im|⌉₊ : ℝ) + 1 / 4 ∧
                            (117 / 200 < (occurrenceValue o).re ∨
                              ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ) <
                                (⌈|(occurrenceValue o).im|⌉₊ : ℝ) + 1 / 4))),
                x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  classical
  filter_upwards [diagonal_conductor_remainder hδ (half_pos hε) (5 / 12) (by norm_num only),
    five_twelfths_ordinate_remainder (half_pos hε) γ hγ] with x h₀ h₁
  intro R q σ₀ S hq hS hd hmod hlo
  let A (o : FamilyZeroOccurrence R) :=
    1 - δ < Real.log (o.1.val + 1 : ℕ) / Real.log x + (occurrenceValue o).re
  let U := S.filter A
  have hU := Finset.filter_subset A S
  have hz := h₀ S hq hmod hS hlo hd
  have hu := h₁ U hq (hU.trans hS) (fun o ho ↦ hd o (hU ho)) hmod (fun o ho ↦ hlo o (hU ho))
  simp only [Finset.filter_filter, U, A] at hu
  linarith only [hz, hu]

/-- The weighted density estimate absorbs zeros above 59/100 whose rounded height
fits the conductor cutoff and whose conductor-dependent edge has gap g. -/
abbrev inConductorEdge {R : ℕ} (x g : ℝ) (o : FamilyZeroOccurrence R) : Prop :=
  59 / 100 ≤ (occurrenceValue o).re ∧
    x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ *
        ((o.1.val + 1 : ℕ) : ℝ) ^ (98391 / 100000 : ℝ) ≤
      2 * x ^ (1 - g) ∧
    (⌈|(occurrenceValue o).im|⌉₊ : ℝ) + 1 / 4 ≤ initialPacketHeight (o.1.val + 1)

open Classical in
/-- For all sufficiently large x and q ≤ x, the weighted sum over the conductor edge
costs at most εx. Round each conductor cutoff down to an admissible natural height. -/
theorem conductor_edge_filter_small {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ {R L q : ℕ} {σ₀ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
        0 < q →
          (q : ℝ) ≤ x →
          S ⊆ occurrenceLedger R σ₀ L →
          (∀ o ∈ S, o.1.val + 1 ∣ q) →
          ∑ o ∈ S.filter (inConductorEdge x δ), x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
            ε * x := by
  classical
  filter_upwards [weighted_conductor_edge_small hδ hε] with x he
  intro R L q σ₀ S hq hqx hS hd
  let p := @inConductorEdge R x δ
  let T (j : Fin R) := ⌊initialPacketHeight (j.val + 1) - 1 / 4⌋₊
  have hs := Finset.filter_subset p S
  have hc (o) (ho : o ∈ S.filter p) := (Finset.mem_filter.mp ho).2
  have hb (o) (ho : o ∈ S.filter p) :
    (⌈|(occurrenceValue o).im|⌉₊ : ℝ) ≤ initialPacketHeight (o.1.val + 1) - 1 / 4 :=
    le_sub_iff_add_le.mpr (hc o ho).2.2
  exact
    he T (S.filter p) hq hqx (hs.trans hS) (fun o ho ↦ hd o (hs ho)) (fun o ho ↦ (hc o ho).1)
      (fun o ho ↦ (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_floor (hb o ho))))
      (fun o ho ↦ le_sub_iff_add_le.mp (Nat.floor_le ((Nat.cast_nonneg _).trans (hb o ho))))
      (fun o ho ↦ (hc o ho).2.1)

/-- At witness height the residual packet may omit the conductor-dependent edge
in addition to the diagonal and conductor-height rectangles, with total cost at most εx. -/
theorem conductor_edge_remainder {ε : ℝ} (hε : 0 < ε) (γ : ℝ) (hγ : γ < 11833547 / 20000000)
    (δ : ℝ := 1 / 1000) (hδ : 0 < δ := by norm_num only) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ {R q : ℕ} {σ₀ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
        0 < q →
          S ⊆ occurrenceLedger R σ₀ (⌈x⌉₊ + 2) →
          (∀ o ∈ S, o.1.val + 1 ∣ q) →
          (q : ℝ) ≤ x ^ (83 / 200 : ℝ) →
          (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
          ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
            ε * x +
              ∑
                o ∈
                  S.filter
                    (fun o ↦
                      ¬inConductorEdge x δ o ∧
                        1 - δ < Real.log (o.1.val + 1 : ℕ) / Real.log x + (occurrenceValue o).re ∧
                        (γ < (occurrenceValue o).re ∨
                          initialPacketHeight (o.1.val + 1) <
                            (⌈|(occurrenceValue o).im|⌉₊ : ℝ) + 1 / 4)),
                x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  classical
  filter_upwards [conductor_edge_filter_small hδ (half_pos hε),
    conductor_height_remainder (half_pos hε) γ hγ δ hδ, Filter.eventually_ge_atTop (1 : ℝ)] with x
    he hrest hx
  intro R q σ₀ S hq hS hd hm hlo
  let p := @inConductorEdge R x δ
  have hqx :=
    hm.trans
      ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num only : (83 / 200 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one x))
  have h := he S hq hqx hS hd
  let U := S.filter (fun o ↦ ¬p o)
  have hu := Finset.filter_subset (fun o ↦ ¬p o) S
  have hr := hrest U hq (hu.trans hS) (fun o ho ↦ hd o (hu ho)) hm (fun o ho ↦ hlo o (hu ho))
  simp only [U, Finset.filter_filter, p] at hr
  rw [←
    Finset.sum_filter_add_sum_filter_not S p
      (fun o ↦ x ^ (occurrenceValue o).re / ‖occurrenceValue o‖)]
  linarith only [h, hr]

/-- At level x^(5/12) the edge weight, the small-conductor diagonal, and the mixed
ordinate rectangles can all be removed with a combined cost of at most εx. -/
theorem five_twelfths_edge_remainder {ε : ℝ} (hε : 0 < ε) (γ : ℝ) (hγ : γ < 47203 / 80000)
    (δ : ℝ := 1 / 1000) (hδ : 0 < δ := by norm_num only) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ {R q : ℕ} {σ₀ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
        0 < q →
          S ⊆ occurrenceLedger R σ₀ (⌈x⌉₊ + 2) →
          (∀ o ∈ S, o.1.val + 1 ∣ q) →
          (q : ℝ) ≤ x ^ (5 / 12 : ℝ) →
          (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
          ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
            ε * x +
              ∑
                o ∈
                  S.filter
                    (fun o ↦
                      ¬inConductorEdge x δ o ∧
                        1 - δ < Real.log (o.1.val + 1 : ℕ) / Real.log x + (occurrenceValue o).re ∧
                        (γ < (occurrenceValue o).re ∨
                          initialPacketHeight (o.1.val + 1) <
                              (⌈|(occurrenceValue o).im|⌉₊ : ℝ) + 1 / 4 ∧
                            (117 / 200 < (occurrenceValue o).re ∨
                              ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ) <
                                (⌈|(occurrenceValue o).im|⌉₊ : ℝ) + 1 / 4))),
                x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  classical
  filter_upwards [conductor_edge_filter_small hδ (half_pos hε),
    five_twelfths_diagonal_remainder (half_pos hε) γ hγ δ hδ,
    Filter.eventually_ge_atTop (1 : ℝ)] with x he hrest hx
  intro R q σ₀ S hq hS hd hm hlo
  let p := @inConductorEdge R x δ
  have hqx :=
    hm.trans
      ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num only : (5 / 12 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one x))
  have h := he S hq hqx hS hd
  let U := S.filter (fun o ↦ ¬p o)
  have hu := Finset.filter_subset (fun o ↦ ¬p o) S
  have hr := hrest U hq (hu.trans hS) (fun o ho ↦ hd o (hu ho)) hm (fun o ho ↦ hlo o (hu ho))
  simp only [U, Finset.filter_filter, p] at hr
  rw [←
    Finset.sum_filter_add_sum_filter_not S p
      (fun o ↦ x ^ (occurrenceValue o).re / ‖occurrenceValue o‖)]
  linarith only [h, hr]

/-- At witness height the residual sum excludes the conductor edge, the diagonal region
and the mixed ordinate region at a combined cost of at most εx. Apply the rounded
ordinate estimate to the complement left by the conductor-edge estimate. -/
theorem mixed_conductor_edge_remainder {ε : ℝ} (hε : 0 < ε) (γ : ℝ) (hγ : γ < 11833547 / 20000000)
    (δ : ℝ := 1 / 1000) (hδ : 0 < δ := by norm_num only) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ {R q : ℕ} {σ₀ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
        0 < q →
          S ⊆ occurrenceLedger R σ₀ (⌈x⌉₊ + 2) →
          (∀ o ∈ S, o.1.val + 1 ∣ q) →
          (q : ℝ) ≤ x ^ (83 / 200 : ℝ) →
          (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
          ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
            ε * x +
              ∑
                o ∈
                  S.filter
                    (fun o ↦
                      ¬inConductorEdge x δ o ∧
                        1 - δ < Real.log (o.1.val + 1 : ℕ) / Real.log x + (occurrenceValue o).re ∧
                        (γ < (occurrenceValue o).re ∨
                          initialPacketHeight (o.1.val + 1) <
                              (⌈|(occurrenceValue o).im|⌉₊ : ℝ) + 1 / 4 ∧
                            (117 / 200 < (occurrenceValue o).re ∨
                              ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ) <
                                (⌈|(occurrenceValue o).im|⌉₊ : ℝ) + 1 / 4))),
                x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  classical
  filter_upwards [conductor_edge_remainder (half_pos hε) γ hγ δ hδ,
    mixed_ordinate_remainder (half_pos hε) γ hγ, Filter.eventually_ge_atTop (1 : ℝ)] with x he hm hx
  intro R q σ₀ S hq hS hd hmod hlo
  let U :=
    S.filter
      (fun o ↦
        ¬inConductorEdge x δ o ∧
          1 - δ < Real.log (o.1.val + 1 : ℕ) / Real.log x + (occurrenceValue o).re ∧
          (γ < (occurrenceValue o).re ∨
            initialPacketHeight (o.1.val + 1) < (⌈|(occurrenceValue o).im|⌉₊ : ℝ) + 1 / 4))
  have hs : U ⊆ S := Finset.filter_subset _ _
  have h := hm U hq (hs.trans hS) (fun o ho ↦ hd o (hs ho)) hmod (fun o ho ↦ hlo o (hs ho))
  apply (he S hq hS hd hmod hlo).trans
  rw [show ε * x = ε / 2 * x + ε / 2 * x by ring, add_assoc]
  apply add_le_add_right
  apply h.trans
  apply add_le_add_right
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro o ho
    obtain ⟨hu, hb⟩ := Finset.mem_filter.mp ho
    obtain ⟨hs', hedge, hdiag, _⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hs', hedge, hdiag, hb⟩
  · intro o _ _
    exact div_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _) (norm_nonneg _)

/-- On the AGP coupled window, the conductor-edge remainder holds uniformly in x
at every θ ≤ 5/12. The product bound implies q ≤ x^θ, and the lower window endpoint
tends to infinity with X, so the threshold is independent of the packet. -/
theorem coupled_edge_remainder {θ ε : ℝ} (hθ : θ ≤ 5 / 12) (hε : 0 < ε) (γ : ℝ)
    (hγ : γ < 47203 / 80000) (δ : ℝ := 1 / 1000) (hδ : 0 < δ := by norm_num only) :
    ∀ᶠ X : ℝ in Filter.atTop,
      ∀ x : ℝ,
        X ^ (1 - θ) ≤ x →
          x ≤ X →
          ∀ {R q : ℕ} {σ₀ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
            0 < q →
              S ⊆ occurrenceLedger R σ₀ (⌈x⌉₊ + 2) →
              (∀ o ∈ S, o.1.val + 1 ∣ q) →
              (q : ℝ) * X ^ (1 - θ) ≤ x →
              (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
              ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
                ε * x +
                  ∑
                    o ∈
                      S.filter
                        (fun o ↦
                          ¬inConductorEdge x δ o ∧
                            1 - δ <
                              Real.log (o.1.val + 1 : ℕ) / Real.log x + (occurrenceValue o).re ∧
                            (γ < (occurrenceValue o).re ∨
                              initialPacketHeight (o.1.val + 1) <
                                  (⌈|(occurrenceValue o).im|⌉₊ : ℝ) + 1 / 4 ∧
                                (117 / 200 < (occurrenceValue o).re ∨
                                  ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ) <
                                    (⌈|(occurrenceValue o).im|⌉₊ : ℝ) + 1 / 4))),
                    x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp (five_twelfths_edge_remainder hε γ hγ δ hδ)
  have hp : 0 < 1 - θ := by linarith only [hθ]
  filter_upwards [(tendsto_rpow_atTop hp).eventually_ge_atTop (max Y 1)] with X hX
  intro x hxl hxu R q σ₀ S hq hs hd hprod hlo
  have hx := (le_max_right Y 1).trans (hX.trans hxl)
  have hx' := zero_lt_one.trans_le hx
  apply hY x ((le_max_left Y 1).trans (hX.trans hxl)) S hq hs hd _ hlo
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hx hθ)
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hx' (1 - θ))
  calc
    (q : ℝ) * x ^ (1 - θ) ≤ (q : ℝ) * X ^ (1 - θ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx'.le hxu hp.le) (Nat.cast_nonneg q)
    _ ≤ x := hprod
    _ = _ := by rw [← Real.rpow_add hx', show θ + (1 - θ) = 1 by ring, Real.rpow_one]

/-- In the coupled window, a residual bound x/D with D > 5760 pays for the excluded
zeros and gives the full packet bound x/5760 uniformly in the level and packet. -/
theorem coupled_edge_budget {θ D : ℝ} (hθ : θ ≤ 5 / 12) (hD : 5760 < D) (γ : ℝ)
    (hγ : γ < 47203 / 80000) (δ : ℝ := 1 / 1000) (hδ : 0 < δ := by norm_num only) :
    ∀ᶠ X : ℝ in Filter.atTop,
      ∀ x : ℝ,
        X ^ (1 - θ) ≤ x →
          x ≤ X →
          ∀ {R q : ℕ} {σ₀ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
            0 < q →
              S ⊆ occurrenceLedger R σ₀ (⌈x⌉₊ + 2) →
              (∀ o ∈ S, o.1.val + 1 ∣ q) →
              (q : ℝ) * X ^ (1 - θ) ≤ x →
              (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
              (∑
                  o ∈
                    S.filter
                      (fun o ↦
                        ¬inConductorEdge x δ o ∧
                          1 - δ < Real.log (o.1.val + 1 : ℕ) / Real.log x + (occurrenceValue o).re ∧
                          (γ < (occurrenceValue o).re ∨
                            initialPacketHeight (o.1.val + 1) <
                                (⌈|(occurrenceValue o).im|⌉₊ : ℝ) + 1 / 4 ∧
                              (117 / 200 < (occurrenceValue o).re ∨
                                ((o.1.val + 1 : ℕ) : ℝ) ^ (1 / 2000 : ℝ) <
                                  (⌈|(occurrenceValue o).im|⌉₊ : ℝ) + 1 / 4))),
                  x ^ (occurrenceValue o).re / ‖occurrenceValue o‖) ≤
                x / D →
              ∑ o ∈ S, x ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤ x / 5760 := by
  have hε := sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num only : (0 : ℝ) < 5760) hD)
  filter_upwards [coupled_edge_remainder hθ hε γ hγ δ hδ] with X he
  intro x hl hu R q σ₀ S hq hS hd hm hlo hb
  have h := he x hl hu S hq hS hd hm hlo
  exact (h.trans (add_le_add_right hb _)).trans_eq (by ring)

/-- A divisor-filtered ledger with any conductor cutoff is bounded by the full sum
over divisors of the positive level. Each conductor index maps injectively to its modulus. -/
theorem divisor_ledger_le_sum (R n : ℕ) (hn : 0 < n) (σ : ℝ) (T : ℕ) :
    (((occurrenceLedger R σ T).filter (fun o ↦ o.1.val + 1 ∣ n)).card : ℝ) ≤
      ∑ d ∈ n.divisors,
        (if h : 0 < d then primitiveHeightZeros d ⟨d - 1, Nat.pred_lt h.ne'⟩ σ T else 0) := by
  classical
  let S := Finset.univ.filter (fun j : Fin R ↦ j.val + 1 ∣ n)
  let f (d : ℕ) := if h : 0 < d then primitiveHeightZeros d ⟨d - 1, Nat.pred_lt h.ne'⟩ σ T else 0
  have hi : Set.InjOn (fun j : Fin R ↦ j.val + 1) S := fun x _ y _ h ↦
    Fin.ext (Nat.add_right_cancel h)
  have hsub : S.image (fun j ↦ j.val + 1) ⊆ n.divisors := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hj).2, hn.ne'⟩
  rw [divisor_ledger_card, ← Finset.sum_filter]
  calc
    _ = ∑ j ∈ S, f (j.val + 1) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [f, dite_eq_left (Nat.succ_pos j.val)]
      rfl
    _ = ∑ d ∈ S.image (fun j ↦ j.val + 1), f d := (Finset.sum_image hi).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro d hd _
      have hp := Nat.pos_of_mem_divisors hd
      simp only [f, dite_eq_left hp, primitiveHeightZeros]
      apply Finset.sum_nonneg
      intro χ _
      split_ifs with hχ hp'
      · exact DirichletL.completedZeroCount_nonneg χ hχ _ _
      all_goals exact le_rfl

/-- On the initial strip and at bounded natural heights, the selected occurrence count
at a positive level satisfies the density bound whenever every conductor divides the level.
The original ledger may have arbitrary height and conductor cutoff. -/
theorem initial_divisor_occurrence_bound (H : ℝ) (hH : 0 ≤ H) :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {R n L T : ℕ} {σ₀ σ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
          0 < n →
            S ⊆ occurrenceLedger R σ₀ L →
            (∀ o ∈ S, o.1.val + 1 ∣ n) →
            73 / 125 ≤ σ →
            σ ≤ 59 / 100 →
            (T : ℝ) ≤ H →
            (((S.filter (fun o ↦ σ ≤ (occurrenceValue o).re)).filter
                    (fun o ↦ |(occurrenceValue o).im| ≤ T)).card :
                ℝ) ≤
              K * (n : ℝ) ^ (2401 / 1000 * (1 - σ)) := by
  obtain ⟨K, hk, hcount⟩ := primitive_divisor_height_bound H hH
  refine ⟨K, hk, ?_⟩
  intro R n L T σ₀ σ S hn hS hd hlo hhi hT
  have hsub := ledger_filter_subset (σ := σ) (n := T) S hS
  apply
    le_trans _
      ((divisor_ledger_le_sum R n hn σ T).trans (hcount n σ T hlo hhi (Nat.cast_nonneg _) hT))
  apply Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro o ho
  obtain ⟨ho', ht⟩ := Finset.mem_filter.mp ho
  obtain ⟨hs, hr⟩ := Finset.mem_filter.mp ho'
  exact Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mpr ⟨hs, hr, ht⟩), hd o hs⟩

/-- At bounded height, divisor-conductor packets in the initial strip satisfy the
AGP weighted zero-sum estimate at level exponent 83/200. The density input is supplied
by the primitive rectangle counts, uniformly in the original ledger and the positive level. -/
theorem initial_divisor_weighted_sum (H : ℕ) :
    ∃ C : ℝ,
      0 < C ∧
        ∀ {R n L : ℕ} {σ₀ y b : ℝ} (S : Finset (FamilyZeroOccurrence R)),
          0 < n →
            S ⊆ occurrenceLedger R σ₀ L →
            (∀ o ∈ S, o.1.val + 1 ∣ n) →
            1 < y →
            (n : ℝ) ≤ y ^ (83 / 200 : ℝ) →
            0 ≤ b →
            (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
            (∀ o ∈ S, (occurrenceValue o).re ≤ 59 / 100) →
            (∀ o ∈ S, (occurrenceValue o).re ≤ 1 - b / Real.log y) →
            (∀ o ∈ S, |(occurrenceValue o).im| ≤ H) →
            ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
              (6 * C / (1 - (2 : ℝ) ^ ((2401 / 1000 : ℝ) * (1 - 73 / 125)) * (1 / 2))) *
                (Real.exp 1 / (1 - Real.exp (-(3 / 1000)))) *
                y *
                Real.exp (-(3 / 1000) * b) := by
  obtain ⟨C, hc, hcount⟩ := initial_divisor_occurrence_bound H (Nat.cast_nonneg _)
  refine ⟨C, hc, ?_⟩
  intro R n L σ₀ y b S hn hS hd hy hmod hb hlo hstrip hhi him
  have hn₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  apply level_middle_zero_sum_231 S hy hn₁ hmod hc.le hb hlo hhi
  intro σ hs hs' j
  let B :=
    (S.filter (fun o ↦ σ ≤ (occurrenceValue o).re)).filter
      (fun o ↦ |(occurrenceValue o).im| ≤ (2 ^ (j + 1) : ℕ))
  change (B.card : ℝ) ≤ _
  by_cases hh : σ ≤ 59 / 100
  · have hsub :
      B ⊆
        (S.filter (fun o ↦ σ ≤ (occurrenceValue o).re)).filter
          (fun o ↦ |(occurrenceValue o).im| ≤ H) := by
      intro o ho
      have h := (Finset.mem_filter.mp ho).1
      exact Finset.mem_filter.mpr ⟨h, him o (Finset.mem_filter.mp h).1⟩
    have h :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hcount S hn hS hd hs hh (le_refl (H : ℝ)))
    rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hn₁)] at h
    have he : Real.log n * (2401 / 1000 * (1 - σ)) = 2401 / 1000 * Real.log n * (1 - σ) := by ring
    rw [he] at h
    apply h.trans (le_mul_of_one_le_right (mul_nonneg hc.le (Real.exp_pos _).le) ?_)
    exact
      Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.pow_pos (by decide : 0 < 2)))
        (mul_nonneg (by norm_num only) (sub_nonneg.mpr hs'))
  · have hem : B = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun o ho ↦ by
        obtain ⟨h, _⟩ := Finset.mem_filter.mp ho
        obtain ⟨hoS, hσ⟩ := Finset.mem_filter.mp h
        exact hh (hσ.trans (hstrip o hoS))
    rw [hem, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg hc.le (Real.exp_pos _).le) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Initial-strip packets at bounded height contribute at most a constant times
y to the power 99877/100000. Taking the upper edge 59/100 as the zero gap removes
the free gap parameter from the weighted sum. -/
theorem initial_divisor_power_sum (H : ℕ) :
    ∃ K : ℝ,
      ∀ {R n L : ℕ} {σ₀ y : ℝ} (S : Finset (FamilyZeroOccurrence R)),
        0 < n →
          S ⊆ occurrenceLedger R σ₀ L →
          (∀ o ∈ S, o.1.val + 1 ∣ n) →
          1 < y →
          (n : ℝ) ≤ y ^ (83 / 200 : ℝ) →
          (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
          (∀ o ∈ S, (occurrenceValue o).re ≤ 59 / 100) →
          (∀ o ∈ S, |(occurrenceValue o).im| ≤ H) →
          ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
            K * y ^ (99877 / 100000 : ℝ) := by
  obtain ⟨C, _, h⟩ := initial_divisor_weighted_sum H
  let K :=
    (6 * C / (1 - (2 : ℝ) ^ ((2401 / 1000 : ℝ) * (1 - 73 / 125)) * (1 / 2))) *
      (Real.exp 1 / (1 - Real.exp (-(3 / 1000))))
  refine ⟨K, ?_⟩
  intro R n L σ₀ y S hn hS hd hy hmod hlo hhi him
  let b := 41 / 100 * Real.log y
  have hl := Real.log_pos hy
  have he : 1 - b / Real.log y = 59 / 100 := by
    dsimp only [b]
    rw [mul_div_cancel_right₀ _ hl.ne']
    norm_num only
  have hb : 0 ≤ b := mul_nonneg (by norm_num only) hl.le
  apply (h S hn hS hd hy hmod hb hlo hhi (fun o ho ↦ he ▸ hhi o ho) him).trans_eq
  change K * y * Real.exp (-(3 / 1000) * b) = _
  have hp := zero_lt_one.trans hy
  have hex : -(3 / 1000) * b = Real.log y * (-(123 / 100000)) := by
    dsimp only [b]; ring
  rw [hex, ← Real.rpow_def_of_pos hp, mul_assoc,
    show (99877 / 100000 : ℝ) = 1 + -(123 / 100000) by norm_num only, Real.rpow_add hp,
    Real.rpow_one]

/-- For a bounded-height packet above 0.59, the density estimate at its left edge
controls the weighted sum up to any upper edge β. The modulus contributes exponent
0.40853015 at level 83/200, so an upper edge below 0.59146985 gives a power saving. -/
theorem divisor_edge_weighted_bound (H : ℕ) :
    ∃ C : ℝ,
      0 < C ∧
        ∀ {R n L : ℕ} {σ₀ y β : ℝ} (S : Finset (FamilyZeroOccurrence R)),
          0 < n →
            S ⊆ occurrenceLedger R σ₀ L →
            (∀ o ∈ S, o.1.val + 1 ∣ n) →
            1 ≤ y →
            (n : ℝ) ≤ y ^ (83 / 200 : ℝ) →
            (∀ o ∈ S, 59 / 100 ≤ (occurrenceValue o).re) →
            (∀ o ∈ S, (occurrenceValue o).re ≤ β) →
            (∀ o ∈ S, |(occurrenceValue o).im| ≤ H) →
            ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
              C * y ^ (β + 8170603 / 20000000) := by
  classical
  obtain ⟨K, hk, hcount⟩ := initial_divisor_occurrence_bound H (Nat.cast_nonneg _)
  refine ⟨2 * K, mul_pos zero_lt_two hk, ?_⟩
  intro R n L σ₀ y β S hn hS hd hy hmod hlo hhi him
  have hc :=
    hcount S hn hS hd (by norm_num only : (73 / 125 : ℝ) ≤ 59 / 100) le_rfl (le_refl (H : ℝ))
  rw [Finset.filter_true_of_mem hlo, Finset.filter_true_of_mem him] at hc
  let a : ℝ := 2401 / 1000 * (1 - 59 / 100)
  have hn' := Real.rpow_le_rpow (Nat.cast_nonneg n) hmod (show 0 ≤ a by norm_num only [a])
  have hp := zero_lt_one.trans_le hy
  rw [← Real.rpow_mul hp.le] at hn'
  have hterm (o) (ho : o ∈ S) : y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤ 2 * y ^ β := by
    have hnorm := (hlo o ho).trans (Complex.re_le_norm (occurrenceValue o))
    have hpos : 0 < ‖occurrenceValue o‖ := lt_of_lt_of_le (by norm_num only) hnorm
    apply (div_le_iff₀ hpos).mpr
    apply (Real.rpow_le_rpow_of_exponent_le hy (hhi o ho)).trans
    nlinarith only [mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg hp.le β),
      Real.rpow_nonneg hp.le β]
  calc
    _ ≤ ∑ _o ∈ S, 2 * y ^ β := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (2 * y ^ β) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K * y ^ ((83 / 200) * a)) * (2 * y ^ β) := by
      exact
        mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_left hn' hk.le))
          (mul_nonneg (by norm_num only) (Real.rpow_nonneg hp.le β))
    _ = _ := by
      rw [Real.rpow_add hp]
      have he : 83 / 200 * a = 8170603 / 20000000 := by norm_num only [a]
      rw [he]
      ring

/-- For any upper edge β the bounded-height packet has exponent given by the larger
of the initial-strip exponent and the endpoint-count exponent. The constant is uniform in β. -/
theorem divisor_variable_edge_power_sum (H : ℕ) :
    ∃ K : ℝ,
      ∀ {R n L : ℕ} {σ₀ y β : ℝ} (S : Finset (FamilyZeroOccurrence R)),
        0 < n →
          S ⊆ occurrenceLedger R σ₀ L →
          (∀ o ∈ S, o.1.val + 1 ∣ n) →
          1 < y →
          (n : ℝ) ≤ y ^ (83 / 200 : ℝ) →
          (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
          (∀ o ∈ S, (occurrenceValue o).re ≤ β) →
          (∀ o ∈ S, |(occurrenceValue o).im| ≤ H) →
          ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
            K * y ^ max (99877 / 100000 : ℝ) (β + 8170603 / 20000000) := by
  classical
  obtain ⟨A, hA⟩ := initial_divisor_power_sum H
  obtain ⟨B, hB₀, hB⟩ := divisor_edge_weighted_bound H
  refine ⟨max A 0 + B, ?_⟩
  intro R n L σ₀ y β S hn hS hd hy hmod hlo hhi him
  let p (o : FamilyZeroOccurrence R) := (occurrenceValue o).re ≤ 59 / 100
  have ha := Finset.filter_subset p S
  have hb := Finset.filter_subset (fun o ↦ ¬p o) S
  have h₁ :=
    hA (S.filter p) hn (ha.trans hS) (fun o ho ↦ hd o (ha ho)) hy hmod (fun o ho ↦ hlo o (ha ho))
      (fun _ ho ↦ (Finset.mem_filter.mp ho).2) (fun o ho ↦ him o (ha ho))
  have h₂ :=
    hB (S.filter (fun o ↦ ¬p o)) hn (hb.trans hS) (fun o ho ↦ hd o (hb ho)) hy.le hmod
      (fun _ ho ↦ (lt_of_not_ge (Finset.mem_filter.mp ho).2).le) (fun o ho ↦ hhi o (hb ho))
      (fun o ho ↦ him o (hb ho))
  rw [← Finset.sum_filter_add_sum_filter_not S p, add_mul]
  apply add_le_add (h₁.trans ?_) (h₂.trans ?_)
  · exact
      mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hy.le (le_max_left _ _))
        (Real.rpow_nonneg (zero_lt_one.trans hy).le _) (le_max_right _ _)
  · exact
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy.le (le_max_right _ _)) hB₀.le

/-- Across the initial strip extended through 0.591, the bounded-height weighted sum
has exponent 0.99953015. Split the packet at 0.59 and use the endpoint count on the right. -/
theorem divisor_extended_power_sum (H : ℕ) :
    ∃ K : ℝ,
      ∀ {R n L : ℕ} {σ₀ y : ℝ} (S : Finset (FamilyZeroOccurrence R)),
        0 < n →
          S ⊆ occurrenceLedger R σ₀ L →
          (∀ o ∈ S, o.1.val + 1 ∣ n) →
          1 < y →
          (n : ℝ) ≤ y ^ (83 / 200 : ℝ) →
          (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
          (∀ o ∈ S, (occurrenceValue o).re ≤ 591 / 1000) →
          (∀ o ∈ S, |(occurrenceValue o).im| ≤ H) →
          ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
            K * y ^ (19990603 / 20000000 : ℝ) := by
  obtain ⟨K, h⟩ := divisor_variable_edge_power_sum H
  refine ⟨K, ?_⟩
  intro R n L σ₀ y S hn hS hd hy hmod hlo hhi him
  have he : max (99877 / 100000 : ℝ) (591 / 1000 + 8170603 / 20000000) = 19990603 / 20000000 := by
    rw [max_eq_right (by norm_num only)]; norm_num only
  rw [← he]
  exact h S hn hS hd hy hmod hlo hhi him

/-- At every fixed upper edge strictly below 0.59146985, the bounded-height
contribution is eventually at most ε times the main scale, uniformly over divisor packets. -/
theorem divisor_variable_edge_remainder (H : ℕ) {β ε : ℝ} (hβ : β < 11829397 / 20000000)
    (hε : 0 < ε) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ {R n L : ℕ} {σ₀ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
        0 < n →
          S ⊆ occurrenceLedger R σ₀ L →
          (∀ o ∈ S, o.1.val + 1 ∣ n) →
          (n : ℝ) ≤ y ^ (83 / 200 : ℝ) →
          (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
          ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
            ε * y +
              ∑ o ∈ S.filter (fun o ↦ β < (occurrenceValue o).re ∨ H < |(occurrenceValue o).im|),
                y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  classical
  obtain ⟨K, hK⟩ := divisor_variable_edge_power_sum H
  let a := max (99877 / 100000 : ℝ) (β + 8170603 / 20000000)
  have ha : a < 1 := max_lt (by norm_num only) (by linarith only [hβ])
  have ht := (tendsto_rpow_atTop (sub_pos.mpr ha)).eventually_ge_atTop (K / ε)
  filter_upwards [ht, Filter.eventually_gt_atTop (1 : ℝ)] with y hy hy₁
  intro R n L σ₀ S hn hS hd hmod hlo
  let p (o : FamilyZeroOccurrence R) := (occurrenceValue o).re ≤ β ∧ |(occurrenceValue o).im| ≤ H
  have hs := Finset.filter_subset p S
  have h :=
    hK (S.filter p) hn (hs.trans hS) (fun o ho ↦ hd o (hs ho)) hy₁ hmod (fun o ho ↦ hlo o (hs ho))
      (fun _ ho ↦ (Finset.mem_filter.mp ho).2.1) (fun _ ho ↦ (Finset.mem_filter.mp ho).2.2)
  have hp := zero_lt_one.trans hy₁
  have hk := (div_le_iff₀ hε).mp hy
  have he : K * y ^ a ≤ ε * y := by
    calc
      _ ≤ (y ^ (1 - a) * ε) * y ^ a := mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hp.le _)
      _ = ε * (y ^ (1 - a) * y ^ a) := by ring
      _ = _ := by rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
  have hsplit :=
    Finset.sum_filter_add_sum_filter_not S p
      (fun o ↦ y ^ (occurrenceValue o).re / ‖occurrenceValue o‖)
  rw [← hsplit]
  have hrest :
    S.filter (fun o ↦ ¬p o) =
      S.filter (fun o ↦ β < (occurrenceValue o).re ∨ H < |(occurrenceValue o).im|) := by
    ext o
    simp only [Finset.mem_filter, p, not_and_or, not_le]
  rw [hrest]
  exact add_le_add_left (h.trans he) _

/-- For every fixed height and admissible right edge, the union of the fixed-height
and conductor-dependent strips costs at most εy eventually. Splitting the error budget
in half leaves the intersection of the two complementary packets with full multiplicity. -/
theorem divisor_joint_remainder (H : ℕ) {β ε : ℝ} (hβ : β < 11829397 / 20000000) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ {R n L : ℕ} {σ₀ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
        0 < n →
          S ⊆ occurrenceLedger R σ₀ L →
          (∀ o ∈ S, o.1.val + 1 ∣ n) →
          (n : ℝ) ≤ y ^ (83 / 200 : ℝ) →
          (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
          ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
            ε * y +
              ∑
                o ∈
                  S.filter
                    (fun o ↦
                      (β < (occurrenceValue o).re ∨ H < |(occurrenceValue o).im|) ∧
                        (11824397 / 20000000 < (occurrenceValue o).re ∨
                          initialPacketHeight (o.1.val + 1) <
                            (⌈|(occurrenceValue o).im|⌉₊ : ℝ) + 1 / 4)),
                y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  classical
  have hh := half_pos hε
  filter_upwards [divisor_variable_edge_remainder H hβ hh, log_height_remainder hh] with y hf hg
  intro R n L σ₀ S hn hS hd hmod hlo
  let p (o : FamilyZeroOccurrence R) := β < (occurrenceValue o).re ∨ H < |(occurrenceValue o).im|
  let w (o : FamilyZeroOccurrence R) := y ^ (occurrenceValue o).re / ‖occurrenceValue o‖
  have hs := Finset.filter_subset p S
  have h₁ := hf S hn hS hd hmod hlo
  have h₂ :=
    hg (S.filter p) hn (hs.trans hS) (fun o ho ↦ hd o (hs ho)) hmod (fun o ho ↦ hlo o (hs ho))
  rw [Finset.filter_filter] at h₂
  change ∑ o ∈ S, w o ≤ ε / 2 * y + ∑ o ∈ S.filter p, w o at h₁
  linarith only [h₁, h₂]

/-- At level exponent 83/200, removing the strip through 0.591 up to any fixed height costs
at most ε times the main scale for sufficiently large y. The remaining packet retains
every occurrence above the strip or above the height, with its multiplicity index. -/
theorem divisor_packet_extended_remainder (H : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ {R n L : ℕ} {σ₀ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
        0 < n →
          S ⊆ occurrenceLedger R σ₀ L →
          (∀ o ∈ S, o.1.val + 1 ∣ n) →
          (n : ℝ) ≤ y ^ (83 / 200 : ℝ) →
          (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
          ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
            ε * y +
              ∑
                o ∈
                  S.filter
                    (fun o ↦ 591 / 1000 < (occurrenceValue o).re ∨ H < |(occurrenceValue o).im|),
                y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  exact divisor_variable_edge_remainder H (by norm_num only) hε

/-- At level exponent 83/200, removing the initial strip up to any fixed height costs
at most ε times the main scale for sufficiently large y. The remaining packet retains
every occurrence above the strip or above the height, with its multiplicity index. -/
theorem divisor_packet_initial_remainder (H : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in Filter.atTop,
      ∀ {R n L : ℕ} {σ₀ : ℝ} (S : Finset (FamilyZeroOccurrence R)),
        0 < n →
          S ⊆ occurrenceLedger R σ₀ L →
          (∀ o ∈ S, o.1.val + 1 ∣ n) →
          (n : ℝ) ≤ y ^ (83 / 200 : ℝ) →
          (∀ o ∈ S, 73 / 125 ≤ (occurrenceValue o).re) →
          ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
            ε * y +
              ∑
                o ∈
                  S.filter
                    (fun o ↦ 59 / 100 < (occurrenceValue o).re ∨ H < |(occurrenceValue o).im|),
                y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  filter_upwards [divisor_packet_extended_remainder H hε, Filter.eventually_ge_atTop (0 : ℝ)] with y
    h hy
  intro R n L σ₀ S hn hS hd hmod hlo
  apply (h S hn hS hd hmod hlo).trans (add_le_add_right ?_ _)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro o ho
    obtain ⟨hs, h⟩ := Finset.mem_filter.mp ho
    exact Finset.mem_filter.mpr ⟨hs, h.imp_left (fun hr ↦ lt_trans (by norm_num only) hr)⟩
  · intro o _ _
    exact div_nonneg (Real.rpow_nonneg hy _) (norm_nonneg _)

/-- Off the exceptional conductors, the upper-zero packet is reduced to its middle
strip and the high-ordinate part of its strip through β. Each discarded part costs at
most half the prescribed error, uniformly for polynomial ledger heights. -/
theorem divisor_variable_middle_remainder {β b k ε : ℝ} (hβ : β < 11829397 / 20000000) (hb : 0 < b)
    (hε : 0 < ε) :
    ∃ H : ℕ,
      0 < H ∧
        ∃ Y : ℝ,
          ∀ᶠ R : ℕ in Filter.atTop,
            ∀ y : ℝ,
              Y ≤ y →
                ∀ {n T : ℕ} (S : Finset (FamilyZeroOccurrence R)),
                  0 < n →
                    2 ≤ T →
                    (T : ℝ) ≤ (R : ℝ) ^ k →
                    (n : ℝ) ≤ y ^ (83 / 200 : ℝ) →
                    (∀ e ∈ exceptionalConductorsAtHeight R H (1 - b / Real.log R), ¬e ∣ n) →
                    S ⊆ occurrenceLedger R (73 / 125) T →
                    (∀ o ∈ S, o.1.val + 1 ∣ n) →
                    ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
                      ε * y +
                        ∑
                          o ∈
                            S.filter
                              (fun o ↦
                                (occurrenceValue o).re < 1 - b / Real.log R ∧
                                  (β < (occurrenceValue o).re ∨ H < |(occurrenceValue o).im|)),
                          y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  classical
  obtain ⟨H, hH, hu⟩ := eventually_near_one_off_small (k := k) hb (half_pos hε)
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp (divisor_variable_edge_remainder H hβ (half_pos hε))
  refine ⟨H, hH, max Y 1, ?_⟩
  filter_upwards [hu] with R hR
  intro y hy' n T S hn hT hTk hmod hav hS hd
  have hy := (le_max_right Y 1).trans hy'
  let p (o : FamilyZeroOccurrence R) := 1 - b / Real.log R ≤ (occurrenceValue o).re
  let A := S.filter p
  let B := S.filter (fun o ↦ ¬p o)
  let w (o : FamilyZeroOccurrence R) := y ^ (occurrenceValue o).re / ‖occurrenceValue o‖
  have ha : A ⊆ occurrenceLedger R (1 - b / Real.log R) T := by
    intro o ho
    obtain ⟨hs, hp⟩ := Finset.mem_filter.mp ho
    exact ledger_filter_subset S hS (Finset.mem_filter.mpr ⟨hs, hp, occurrence_height_le (hS hs)⟩)
  have h₁ := hR T hT hTk y hy n hav A ha (fun o ho ↦ hd o (Finset.mem_filter.mp ho).1)
  have hs := Finset.filter_subset (fun o ↦ ¬p o) S
  have h₂ :=
    hY y ((le_max_left Y 1).trans hy') B hn (hs.trans hS) (fun o ho ↦ hd o (hs ho)) hmod
      (fun _ ho ↦ occurrence_re_ge (by norm_num only) (hS (hs ho)))
  have hsplit := Finset.sum_filter_add_sum_filter_not S p w
  change ∑ o ∈ S, w o ≤ _
  rw [← hsplit]
  change (∑ o ∈ A, w o) + (∑ o ∈ B, w o) ≤ _
  apply (add_le_add h₁ h₂).trans_eq
  simp only [B, Finset.filter_filter, p, not_le]
  ring

/-- Off the exceptional conductors, the upper-zero packet is reduced to its middle
strip and the high-ordinate part of its strip through 0.591. Each discarded part costs at
most half the prescribed error, uniformly for polynomial ledger heights. -/
theorem divisor_middle_remainder_591 {b k ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ H : ℕ,
      0 < H ∧
        ∃ Y : ℝ,
          ∀ᶠ R : ℕ in Filter.atTop,
            ∀ y : ℝ,
              Y ≤ y →
                ∀ {n T : ℕ} (S : Finset (FamilyZeroOccurrence R)),
                  0 < n →
                    2 ≤ T →
                    (T : ℝ) ≤ (R : ℝ) ^ k →
                    (n : ℝ) ≤ y ^ (83 / 200 : ℝ) →
                    (∀ e ∈ exceptionalConductorsAtHeight R H (1 - b / Real.log R), ¬e ∣ n) →
                    S ⊆ occurrenceLedger R (73 / 125) T →
                    (∀ o ∈ S, o.1.val + 1 ∣ n) →
                    ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
                      ε * y +
                        ∑
                          o ∈
                            S.filter
                              (fun o ↦
                                (occurrenceValue o).re < 1 - b / Real.log R ∧
                                  (591 / 1000 < (occurrenceValue o).re ∨
                                    H < |(occurrenceValue o).im|)),
                          y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  exact divisor_variable_middle_remainder (by norm_num only) hb hε

/-- Off the exceptional conductors, the upper-zero packet is reduced to its middle
strip and the high-ordinate part of its initial strip. Each discarded part costs at
most half the prescribed error, uniformly for polynomial ledger heights. -/
theorem divisor_middle_remainder {b k ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ H : ℕ,
      0 < H ∧
        ∃ Y : ℝ,
          ∀ᶠ R : ℕ in Filter.atTop,
            ∀ y : ℝ,
              Y ≤ y →
                ∀ {n T : ℕ} (S : Finset (FamilyZeroOccurrence R)),
                  0 < n →
                    2 ≤ T →
                    (T : ℝ) ≤ (R : ℝ) ^ k →
                    (n : ℝ) ≤ y ^ (83 / 200 : ℝ) →
                    (∀ e ∈ exceptionalConductorsAtHeight R H (1 - b / Real.log R), ¬e ∣ n) →
                    S ⊆ occurrenceLedger R (73 / 125) T →
                    (∀ o ∈ S, o.1.val + 1 ∣ n) →
                    ∑ o ∈ S, y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ ≤
                      ε * y +
                        ∑
                          o ∈
                            S.filter
                              (fun o ↦
                                (occurrenceValue o).re < 1 - b / Real.log R ∧
                                  (59 / 100 < (occurrenceValue o).re ∨
                                    H < |(occurrenceValue o).im|)),
                          y ^ (occurrenceValue o).re / ‖occurrenceValue o‖ := by
  obtain ⟨H, hH, Y, h⟩ := divisor_middle_remainder_591 (k := k) hb hε
  refine ⟨H, hH, max Y 0, ?_⟩
  filter_upwards [h] with R hR
  intro y hy' n T S hn hT hTk hmod hav hS hd
  have hy := (le_max_right Y 0).trans hy'
  apply
    (hR y ((le_max_left Y 0).trans hy') S hn hT hTk hmod hav hS hd).trans (add_le_add_right ?_ _)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro o ho
    obtain ⟨hs, h⟩ := Finset.mem_filter.mp ho
    exact Finset.mem_filter.mpr ⟨hs, h.1, h.2.imp_left (fun hr ↦ lt_trans (by norm_num only) hr)⟩
  · intro o _ _
    exact div_nonneg (Real.rpow_nonneg hy _) (norm_nonneg _)

end PseudoPrime.AnalyticNumberTheory.LogFreeDensity
