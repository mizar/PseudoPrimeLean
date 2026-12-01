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
    ∃ D : ℕ, ∀ N : ℕ, ∃ E : Finset ℕ, E.card ≤ D ∧ (∀ e ∈ E, 1 < e ∧ ¬e ∣ 4) ∧
      ∀ᶠ x : ℝ in Filter.atTop, ∀ q a : ℕ, 0 < q → q ≤ N → a.Coprime q →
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
  obtain ⟨hcard, he⟩ := hD (H + 1) ((by decide : 2 ≤ 3).trans (hH.trans (Nat.le_succ _)))
    (by simpa only [mul_one] using hl)
  refine ⟨_, hcard, he, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max X (((H + 1 : ℕ) : ℝ) ^ (8 * b)))] with x hx
  intro q a hq hN ha hav
  let : NeZero q := ⟨hq.ne'⟩
  have hsq : q ^ 2 ≤ H + 1 := (Nat.pow_le_pow_left hN 2).trans
    ((le_max_right _ _).trans ((le_max_left _ _).trans (Nat.le_succ H)))
  apply hθ H hH ((le_max_left _ _).trans hR) q a ha
    ((Nat.le_self_pow (by decide : 2 ≠ 0) q).trans hsq) _ hav x
    ((le_max_left _ _).trans hx) ((le_max_right _ _).trans hx)
  exact (Real.le_sqrt (Nat.cast_nonneg _) hpos.le).mpr (by exact_mod_cast hsq)

/-- For coefficient 2.31 one may omit all moduli up to any fixed cutoff N from the
distribution hypothesis. Polynomial theta supply treats them with a bounded exceptional set. -/
theorem theta_window_of_large_moduli (N B : ℕ)
    (hw : ∀ᶠ X : ℝ in Filter.atTop, ∃ E : Finset ℕ, E.card ≤ B ∧
      (∀ e ∈ E, 1 < e ∧ ¬e ∣ 4) ∧ ∀ x : ℝ, X ^ (1 - 83 / 200 : ℝ) ≤ x → x ≤ X →
      ∀ q a : ℕ, N < q → (q : ℝ) * X ^ (1 - 83 / 200 : ℝ) ≤ x →
      (∀ e ∈ E, ¬e ∣ q) → a.Coprime q →
      x / (2 * (q.totient : ℝ)) ≤ thetaInProgressionReal x q a) :
    ∃ D : ℕ, ∀ᶠ X : ℝ in Filter.atTop, ∃ E : Finset ℕ, E.card ≤ D ∧
      (∀ e ∈ E, 1 < e) ∧ (∀ e ∈ E, ¬e ∣ 4) ∧ ThetaOutsideWindow (83 / 200) X E := by
  obtain ⟨D, hD⟩ := eventually_small_moduli_theta
  obtain ⟨F, hF, heF, hm⟩ := hD N
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp hm
  refine ⟨D + B, ?_⟩
  filter_upwards [hw, (tendsto_rpow_atTop (by norm_num only : (0 : ℝ) < 1 - 83 / 200)
    ).eventually_ge_atTop Y] with X hX hscale
  obtain ⟨E, hE, heE, hlarge⟩ := hX
  have he (e : ℕ) (h : e ∈ F ∪ E) := (Finset.mem_union.mp h).elim (heF e) (heE e)
  refine ⟨F ∪ E, (Finset.card_union_le _ _).trans (Nat.add_le_add hF hE),
    fun e h => (he e h).1, fun e h => (he e h).2, ?_⟩
  intro x hx hxu q a hq hprod hav ha
  by_cases h : q ≤ N
  · exact hY x (hscale.trans hx) q a hq h ha fun e he => hav e (Finset.mem_union_left _ he)
  · exact hlarge x hx hxu q a (lt_of_not_ge h) hprod
      (fun e he => hav e (Finset.mem_union_right _ he)) ha

end PseudoPrime.AnalyticNumberTheory.AGP
