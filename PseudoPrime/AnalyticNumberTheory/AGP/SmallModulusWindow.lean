/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.DistributionErrorTransfer
import PseudoPrime.AnalyticNumberTheory.AGP.UnconditionalNarrowThetaSupply

/-! # Small moduli in the AGP distribution window -/

public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- For any fixed modulus cutoff, one exceptional set of bounded size suffices for
all smaller moduli at every sufficiently large argument. Its cardinal bound is independent
of the cutoff, since the polynomial theta supply uses the same exceptional-family bound. -/
theorem eventually_small_moduli_theta :
    ∃ D : ℕ,
      ∀ N : ℕ,
        ∃ E : Finset ℕ,
          E.card ≤ D ∧
            (∀ e ∈ E, 1 < e ∧ ¬e ∣ 4) ∧
            ∀ᶠ x : ℝ in Filter.atTop,
              ∀ q a : ℕ,
                0 < q →
                  q ≤ N →
                  a.Coprime q →
                  (∀ e ∈ E, ¬e ∣ q) → x / (2 * (q.totient : ℝ)) ≤ thetaInProgressionReal x q a := by
  obtain ⟨b, _, R₀, X, _, _, hθ⟩ := exists_uniform_polynomial_theta_supply
  obtain ⟨_, _, _, _, hc⟩ := DirichletLFunction.LogFreeDensity.exists_exceptFourCap
  obtain ⟨D, hD⟩ := hc 1 zero_lt_one
  refine ⟨D, fun N => ?_⟩
  let H := max (max 3 (N ^ 2)) ⌈max R₀ (Real.exp 2)⌉₊
  have hH : 3 ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have hR : max R₀ (Real.exp 2) ≤ ((H + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (Nat.le_succ H)))
  have hpos : (0 : ℝ) < ((H + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hl := (Real.le_log_iff_exp_le hpos).mpr ((le_max_right _ _).trans hR)
  obtain ⟨hcard, he⟩ :=
    hD (H + 1) ((by decide : 2 ≤ 3).trans (hH.trans (Nat.le_succ _)))
      (by simpa only [mul_one] using hl)
  refine ⟨_, hcard, he, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max X (((H + 1 : ℕ) : ℝ) ^ (8 * b)))] with x hx
  intro q a hq hN ha hav
  let : NeZero q := ⟨hq.ne'⟩
  have hsq : q ^ 2 ≤ H + 1 :=
    (Nat.pow_le_pow_left hN 2).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (Nat.le_succ H)))
  apply
    hθ H hH ((le_max_left _ _).trans hR) q a ha ((Nat.le_self_pow (by decide : 2 ≠ 0) q).trans hsq)
      _ hav x ((le_max_left _ _).trans hx) ((le_max_right _ _).trans hx)
  exact (Real.le_sqrt (Nat.cast_nonneg _) hpos.le).mpr (by exact_mod_cast hsq)

/-- For coefficient 2.31 one may omit all moduli up to any fixed cutoff N from the
distribution hypothesis. Polynomial theta supply treats them with a bounded exceptional set. -/
theorem theta_window_of_large_moduli (N B : ℕ)
    (hw :
      ∀ᶠ X : ℝ in Filter.atTop,
        ∃ E : Finset ℕ,
          E.card ≤ B ∧
            (∀ e ∈ E, 1 < e ∧ ¬e ∣ 4) ∧
            ∀ x : ℝ,
              X ^ (1 - 83 / 200 : ℝ) ≤ x →
                x ≤ X →
                ∀ q a : ℕ,
                  N < q →
                    (q : ℝ) * X ^ (1 - 83 / 200 : ℝ) ≤ x →
                    (∀ e ∈ E, ¬e ∣ q) →
                    a.Coprime q → x / (2 * (q.totient : ℝ)) ≤ thetaInProgressionReal x q a) :
    ∃ D : ℕ,
      ∀ᶠ X : ℝ in Filter.atTop,
        ∃ E : Finset ℕ,
          E.card ≤ D ∧
            (∀ e ∈ E, 1 < e) ∧ (∀ e ∈ E, ¬e ∣ 4) ∧ ThetaOutsideWindow (83 / 200) X E := by
  obtain ⟨D, hD⟩ := eventually_small_moduli_theta
  obtain ⟨F, hF, heF, hm⟩ := hD N
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp hm
  refine ⟨D + B, ?_⟩
  filter_upwards [hw,
    (tendsto_rpow_atTop (by norm_num only : (0 : ℝ) < 1 - 83 / 200)).eventually_ge_atTop Y] with X
    hX hscale
  obtain ⟨E, hE, heE, hlarge⟩ := hX
  have he (e : ℕ) (h : e ∈ F ∪ E) := (Finset.mem_union.mp h).elim (heF e) (heE e)
  refine
    ⟨F ∪ E, (Finset.card_union_le _ _).trans (Nat.add_le_add hF hE), fun e h => (he e h).1,
      fun e h => (he e h).2, ?_⟩
  intro x hx hxu q a hq hprod hav ha
  by_cases h : q ≤ N
  · exact hY x (hscale.trans hx) q a hq h ha fun e he => hav e (Finset.mem_union_left _ he)
  · exact
      hlarge x hx hxu q a (lt_of_not_ge h) hprod (fun e he => hav e (Finset.mem_union_right _ he))
        ha

/-- For all sufficiently large N, a bounded exceptional set works simultaneously at every
argument x at least N^(16b) and for every reduced class of modulus at most N. -/
theorem polynomial_small_moduli_theta :
    ∃ b D : ℕ,
      1 ≤ b ∧
        ∀ᶠ N : ℕ in Filter.atTop,
          ∃ E : Finset ℕ,
            E.card ≤ D ∧
              (∀ e ∈ E, 1 < e ∧ ¬e ∣ 4) ∧
              ∀ x : ℝ,
                (N : ℝ) ^ (16 * b) ≤ x →
                  ∀ q a : ℕ,
                    0 < q →
                      q ≤ N →
                      a.Coprime q →
                      (∀ e ∈ E, ¬e ∣ q) →
                      x / (2 * (q.totient : ℝ)) ≤ thetaInProgressionReal x q a := by
  obtain ⟨b, hb, R₀, X, _, _, hθ⟩ := exists_uniform_polynomial_theta_supply
  obtain ⟨_, _, _, _, hc⟩ := DirichletLFunction.LogFreeDensity.exists_exceptFourCap
  obtain ⟨D, hD⟩ := hc 1 zero_lt_one
  refine ⟨b, D, hb, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (max X (max R₀ (Real.exp 2)))] with N hN hcut
  have hNs : N ≤ N ^ 2 := Nat.le_self_pow (by decide) _
  have h₄ := hN.trans hNs
  have hpos := (by decide : 0 < 4).trans_le h₄
  have heq := Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)
  have hR := hcut.trans (Nat.cast_le.mpr hNs)
  have hl :=
    (Real.le_log_iff_exp_le (Nat.cast_pos.mpr hpos)).mpr
      ((le_max_right _ _).trans ((le_max_right _ _).trans hR))
  obtain ⟨hcard, he⟩ := hD (N ^ 2) ((by decide : 2 ≤ 4).trans h₄) (by simpa only [mul_one] using hl)
  refine ⟨_, hcard, he, fun x hx q a hq hqN ha hav => ?_⟩
  let : NeZero q := ⟨hq.ne'⟩
  have hbound := hθ (N ^ 2 - 1) (Nat.le_sub_of_add_le h₄)
  rw [heq] at hbound
  have hpow : (N : ℝ) ^ 1 ≤ (N : ℝ) ^ (16 * b) :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr ((by decide : 1 ≤ 4).trans hN))
      ((by decide : 1 ≤ 16 * 1).trans (Nat.mul_le_mul_left 16 hb))
  rw [pow_one] at hpow
  have hNx := hpow.trans hx
  apply
    hbound ((le_max_left _ _).trans ((le_max_right _ _).trans hR)) q a ha (hqN.trans hNs)
      ((Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
        (by exact_mod_cast Nat.pow_le_pow_left hqN 2))
      hav x ((le_max_left _ _).trans (hcut.trans hNx))
  simpa only [Nat.cast_pow, ← pow_mul, ← Nat.mul_assoc, Nat.reduceMul] using hx

/-- For every positive height exponent, the polynomial small-modulus estimate covers
all moduli below a fixed positive power of the outer scale. -/
theorem power_window_small_moduli_at {σ : ℝ} (hσ : 0 < σ) :
    ∃ c : ℝ,
      0 < c ∧
        ∃ D : ℕ,
          ∀ᶠ X : ℝ in Filter.atTop,
            ∃ E : Finset ℕ,
              E.card ≤ D ∧
                (∀ e ∈ E, 1 < e ∧ ¬e ∣ 4) ∧
                ∀ x : ℝ,
                  X ^ σ ≤ x →
                    ∀ q a : ℕ,
                      0 < q →
                        (q : ℝ) ≤ X ^ c →
                        a.Coprime q →
                        (∀ e ∈ E, ¬e ∣ q) →
                        x / (2 * (q.totient : ℝ)) ≤ thetaInProgressionReal x q a := by
  obtain ⟨b, D, hb, hsmall⟩ := polynomial_small_moduli_theta
  let c := σ / (16 * b)
  have hden : (0 : ℝ) < 16 * b := mul_pos (by norm_num only) (Nat.cast_pos.mpr hb)
  have hc : 0 < c := div_pos hσ hden
  refine ⟨c, hc, D, ?_⟩
  have ht := tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop hc)
  filter_upwards [ht.eventually hsmall, Filter.eventually_gt_atTop (0 : ℝ)] with X hX hpos
  obtain ⟨E, hE, he, hθ⟩ := hX
  refine ⟨E, hE, he, fun x hx q a hq hcut ha hav => ?_⟩
  apply hθ x _ q a hq (Nat.le_floor hcut) ha hav
  have hp :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_pos_of_pos hpos c).le) (16 * b)
  apply hp.trans
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, Nat.cast_mul, Nat.cast_ofNat,
    show c * (16 * (b : ℝ)) = σ from div_mul_cancel₀ _ hden.ne']
  exact hx

/-- A positive power of the window scale is covered unconditionally: a single exceptional
set works at every admissible argument and for every modulus below that power. -/
theorem power_window_small_moduli :
    ∃ c : ℝ,
      0 < c ∧
        ∃ D : ℕ,
          ∀ᶠ X : ℝ in Filter.atTop,
            ∃ E : Finset ℕ,
              E.card ≤ D ∧
                (∀ e ∈ E, 1 < e ∧ ¬e ∣ 4) ∧
                ∀ x : ℝ,
                  X ^ (1 - 83 / 200 : ℝ) ≤ x →
                    ∀ q a : ℕ,
                      0 < q →
                        (q : ℝ) ≤ X ^ c →
                        a.Coprime q →
                        (∀ e ∈ E, ¬e ∣ q) →
                        x / (2 * (q.totient : ℝ)) ≤ thetaInProgressionReal x q a := by
  exact power_window_small_moduli_at (by norm_num only)

/-- There is a fixed positive exponent c such that the remaining window estimate need
only treat moduli strictly above X^c. Both exceptional sets have uniformly bounded size. -/
theorem theta_window_above_power :
    ∃ c : ℝ,
      0 < c ∧
        ∀ B : ℕ,
          (∀ᶠ X : ℝ in Filter.atTop,
              ∃ E : Finset ℕ,
                E.card ≤ B ∧
                  (∀ e ∈ E, 1 < e ∧ ¬e ∣ 4) ∧
                  ∀ x : ℝ,
                    X ^ (1 - 83 / 200 : ℝ) ≤ x →
                      x ≤ X →
                      ∀ q a : ℕ,
                        X ^ c < (q : ℝ) →
                          (q : ℝ) * X ^ (1 - 83 / 200 : ℝ) ≤ x →
                          (∀ e ∈ E, ¬e ∣ q) →
                          a.Coprime q → x / (2 * (q.totient : ℝ)) ≤ thetaInProgressionReal x q a) →
            ∃ D : ℕ,
              ∀ᶠ X : ℝ in Filter.atTop,
                ∃ E : Finset ℕ,
                  E.card ≤ D ∧
                    (∀ e ∈ E, 1 < e) ∧ (∀ e ∈ E, ¬e ∣ 4) ∧ ThetaOutsideWindow (83 / 200) X E := by
  obtain ⟨c, hc, D, hsmall⟩ := power_window_small_moduli
  refine ⟨c, hc, fun B hw => ⟨D + B, ?_⟩⟩
  filter_upwards [hw, hsmall] with X hX hF
  obtain ⟨F, hF, heF, hm⟩ := hF
  obtain ⟨E, hE, heE, hlarge⟩ := hX
  have he (e : ℕ) (h : e ∈ F ∪ E) := (Finset.mem_union.mp h).elim (heF e) (heE e)
  refine
    ⟨F ∪ E, (Finset.card_union_le _ _).trans (Nat.add_le_add hF hE), fun e h => (he e h).1,
      fun e h => (he e h).2, ?_⟩
  intro x hx hxu q a hq hprod hav ha
  by_cases h : (q : ℝ) ≤ X ^ c
  · exact hm x hx q a hq h ha fun e he => hav e (Finset.mem_union_left _ he)
  · exact
      hlarge x hx hxu q a (lt_of_not_ge h) hprod (fun e he => hav e (Finset.mem_union_right _ he))
        ha

end PseudoPrime.AnalyticNumberTheory.AGP
