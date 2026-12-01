/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.SmallModulusWindow
public import PseudoPrime.AnalyticNumberTheory.AGP.ThirdDivisorCount

/-! # Large divisor estimates for the two AGP stages -/

public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- Above the power cutoff, the primorial stage needs only the residue one at d times
the lower window endpoint for smooth divisors of the primorial at scale z. -/
abbrev LargePrimorialTheta (c : ℝ) (B : ℕ) : Prop :=
  ∀ᶠ z : ℕ in Filter.atTop,
    let X := Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))
    ∃ E : Finset ℕ, E.card ≤ B ∧
      (∀ e ∈ E, 1 < e) ∧ ∀ d : ℕ, X ^ c < d →
      d ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
      (∀ p ∈ d.primeFactors, Real.log (p : ℝ) ^ 2 < Real.log d) → (d : ℝ) ≤ X ^ (83 / 200 : ℝ) →
      (∀ e ∈ E, ¬e ∣ d) → X ^ (1 - 83 / 200 : ℝ) / 2 ≤
        thetaInProgressionReal ((d : ℝ) * X ^ (1 - 83 / 200 : ℝ)) d 1

/-- Above the power cutoff, the seed stage needs the single CRT class modulo 4d at
argument d times u cubed on eligible divisors of the selected seed. The exceptional set may
depend on the seed; its size bound is uniform. -/
abbrev LargeSeedTheta (c : ℝ) (B : ℕ) : Prop :=
  ∀ᶠ u : ℕ in Filter.atTop, ∀ x s L : ℕ, 2 ≤ s → u = ⌈Real.sqrt (x : ℝ)⌉₊ ^ s →
    (Real.log x) ^ 2 ≤ s → Squarefree L → L.Coprime 4 →
    (∀ p ∈ L.primeFactors, 60 * L.primeFactors.card < p ∧ p ≤ x) →
    ∃ E : Finset ℕ, E.card ≤ B ∧
      (∀ e ∈ E, 1 < e ∧ ¬e ∣ 4) ∧ ∀ d : ℕ, ((u : ℝ) ^ 5) ^ c < (d * 4 : ℕ) →
      d ∣ L → ⌊Real.exp (s : ℝ)⌋₊ < d → d ≤ u ^ 2 → (∀ e ∈ E, ¬e ∣ d * 4) → ∀ hd : d.Coprime 4,
      ((d * u ^ 3 : ℕ) : ℝ) / (2 * ((d * 4).totient : ℝ)) ≤
        thetaInProgressionReal ((d * u ^ 3 : ℕ) : ℝ) (d * 4) (progressionCoprimeResidue d 4 3 hd)

/-- For a positive power cutoff, only the first-stage residue one and the second-stage
CRT residue are required above the cutoff. Small moduli use unconditional theta supply. -/
theorem divisor_estimates_above_power :
    ∃ c : ℝ, 0 < c ∧ ∀ B : ℕ,
    LargePrimorialTheta c B → LargeSeedTheta c B →
    ∃ D : ℕ, (∀ᶠ z : ℕ in Filter.atTop, PrimorialDivisorTheta z) ∧
      ∀ᶠ u : ℕ in Filter.atTop, SeedDivisorTheta u D := by
  obtain ⟨c, hc, D, hsmall⟩ := power_window_small_moduli
  refine ⟨c, hc, fun B hf hs => ⟨D + B, ?_, ?_⟩⟩
  · let X (z : ℕ) := Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))
    have ht : Filter.Tendsto X Filter.atTop Filter.atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num only))
    filter_upwards [ht.eventually hsmall, hf, eventually_fixed_exception_cost (D + B),
      Filter.eventually_ge_atTop (2 : ℕ)] with z hF hE hcost hz
    obtain ⟨F, hF, heF, hlow⟩ := hF
    obtain ⟨E, hE, heE, hhigh⟩ := hE
    refine ⟨F ∪ E, 0, hcost _ ((Finset.card_union_le _ _).trans (Nat.add_le_add hF hE)),
      fun e he => (Finset.mem_union.mp he).elim (fun h => (heF e h).1) (heE e), ?_, ?_⟩
    · rw [Nat.cast_zero, zero_add]
      exact Real.one_le_exp (mul_nonneg (by norm_num only) (div_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans hz)))))
    · intro d hd hdN hsmooth hdx hav
      by_cases h : (d : ℝ) ≤ X z ^ c
      · let t := X z ^ (1 - 83 / 200 : ℝ)
        have ht₀ : 0 ≤ t := Real.rpow_nonneg (Real.exp_pos _).le _
        have hl := hlow ((d : ℝ) * t) (le_mul_of_one_le_left ht₀ (Nat.one_le_cast.mpr hd))
          d 1 hd h (Nat.coprime_one_left _) (fun e he => hav e (Finset.mem_union_left _ he))
        apply le_trans _ hl
        have hφ := Nat.cast_pos (α := ℝ) |>.mpr (Nat.totient_pos.mpr hd)
        apply (le_div_iff₀ (mul_pos (by norm_num only) hφ)).mpr
        have hv := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr (Nat.totient_le d)) ht₀
        change t / 2 * _ ≤ _
        linarith only [hv]
      · exact hhigh d (lt_of_not_ge h) hdN hsmooth hdx
          (fun e he => hav e (Finset.mem_union_right _ he))
  · have ht := (tendsto_rpow_atTop (by norm_num only : (0 : ℝ) < 5)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hsmall' : ∀ᶠ u : ℕ in Filter.atTop, _ := ht.eventually hsmall
    filter_upwards [hsmall', hs, Filter.eventually_ge_atTop (1 : ℕ)] with u hF hE hu
    obtain ⟨F, hF, heF, hlow⟩ := hF
    intro x s L hs₂ huform hlog hsq hcop hfac
    obtain ⟨E, hE, heE, hhigh⟩ := hE x s L hs₂ huform hlog hsq hcop hfac
    refine ⟨F ∪ E, (Finset.card_union_le _ _).trans (Nat.add_le_add hF hE),
      fun e he => (Finset.mem_union.mp he).elim (fun h => (heF e h).1) (fun h => (heE e h).1),
      fun e he => (Finset.mem_union.mp he).elim (fun h => (heF e h).2) (fun h => (heE e h).2), ?_⟩
    intro d hdL hd hdu hav hd4
    have hd₀ := (Nat.zero_le _).trans_lt hd
    by_cases h : ((d * 4 : ℕ) : ℝ) ≤ ((u : ℝ) ^ 5) ^ c
    · have hu₁ : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr hu
      have harg : ((u : ℝ) ^ 5) ^ (1 - 83 / 200 : ℝ) ≤ ((d * u ^ 3 : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast_mul (zero_le_one.trans hu₁), Nat.cast_ofNat,
          Nat.cast_mul, Nat.cast_pow]
        exact (Real.rpow_le_rpow_of_exponent_le hu₁
          (by norm_num only : 5 * (1 - 83 / 200 : ℝ) ≤ 3)).trans
          (by
            rw [Real.rpow_ofNat]
            exact le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hu₁) _)
              (Nat.one_le_cast.mpr hd₀))
      simp only [Function.comp_apply, Real.rpow_ofNat] at hlow
      exact hlow _ harg _ _ (Nat.mul_pos hd₀ (by decide)) h
        (progressionCoprimeResidue_spec d 4 3 hd4 (by decide)).2.2
        (fun e he => hav e (Finset.mem_union_left _ he))
    · exact hhigh d (lt_of_not_ge h) hdL hd hdu
        (fun e he => hav e (Finset.mem_union_right _ he)) hd4

end PseudoPrime.AnalyticNumberTheory.AGP
