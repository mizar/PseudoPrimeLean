/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.SmallModulusWindow
public import PseudoPrime.AnalyticNumberTheory.AGP.ThirdDivisorCount
import all PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.DivisorConductorDensity

/-! # Large divisor estimates for the two AGP stages -/

public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- Above the power cutoff, the primorial stage needs only the residue one at d times
the lower window endpoint for smooth divisors of the primorial at scale z. -/
abbrev LargePrimorialTheta (c : ℝ) (B : ℕ) : Prop :=
  ∀ᶠ z : ℕ in Filter.atTop,
    let X := Real.exp ((200 / 249 + 1 / 100000) * (z : ℝ))
    ∃ E : Finset ℕ,
      E.card ≤ B ∧
        (∀ e ∈ E, 1 < e) ∧
        ∀ d : ℕ,
          X ^ c < d →
            d ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
            (∀ p ∈ d.primeFactors, Real.log (p : ℝ) ^ 2 < Real.log d) →
            (d : ℝ) ≤ X ^ (83 / 200 : ℝ) →
            (∀ e ∈ E, ¬e ∣ d) →
            X ^ (1 - 83 / 200 : ℝ) / 2 ≤
              thetaInProgressionReal ((d : ℝ) * X ^ (1 - 83 / 200 : ℝ)) d 1

/-- Above the power cutoff, the seed stage needs the single CRT class modulo 4d at
argument d times u cubed on eligible divisors of the selected seed. The exceptional set may
depend on the seed; its size bound is uniform. -/
abbrev LargeSeedTheta (c : ℝ) (B : ℕ) : Prop :=
  ∀ᶠ u : ℕ in Filter.atTop,
    ∀ x s L : ℕ,
      2 ≤ s →
        u = ⌈Real.sqrt (x : ℝ)⌉₊ ^ s →
        (Real.log x) ^ 2 ≤ s →
        Squarefree L →
        L.Coprime 4 →
        (∀ p ∈ L.primeFactors, 60 * L.primeFactors.card < p ∧ p ≤ x) →
        ∃ E : Finset ℕ,
          E.card ≤ B ∧
            (∀ e ∈ E, 1 < e ∧ ¬e ∣ 4) ∧
            ∀ d : ℕ,
              ((u : ℝ) ^ 5) ^ c < (d * 4 : ℕ) →
                d ∣ L →
                ⌊Real.exp (s : ℝ)⌋₊ < d →
                d ≤ u ^ 2 →
                (∀ e ∈ E, ¬e ∣ d * 4) →
                ∀ hd : d.Coprime 4,
                  ((d * u ^ 3 : ℕ) : ℝ) / (2 * ((d * 4).totient : ℝ)) ≤
                    thetaInProgressionReal ((d * u ^ 3 : ℕ) : ℝ) (d * 4)
                      (progressionCoprimeResidue d 4 3 hd)

/-- A single distribution window at the outer scale supplies the smooth primorial
divisors at any smaller exponent, uniformly over positive exponential seed scales. -/
theorem smooth_primorial_theta_of_window {ρ θ α : ℝ} {D : ℕ} (hρ : 0 < ρ) (ht : θ ≤ α)
    (hw :
      ∀ᶠ X : ℝ in Filter.atTop,
        ∃ E : Finset ℕ, E.card ≤ D ∧ (∀ e ∈ E, 1 < e) ∧ ThetaOutsideWindow α X E) :
    ∀ᶠ z : ℕ in Filter.atTop, SmoothPrimorialTheta ρ θ D z := by
  have hX := Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hρ)
  filter_upwards [hX.eventually hw] with z h
  obtain ⟨E, hD, he, hθ⟩ := h
  have hx := Real.one_le_exp (mul_nonneg hρ.le (Nat.cast_nonneg z))
  exact
    ⟨E, hD, he, fun d hd _ _ hdx hav =>
      divisor_theta_of_window hx (theta_window_of_le hx ht hθ) ((Nat.zero_le _).trans_lt hd) hdx
        hav⟩

/-- Above the power cutoff the general first stage uses only the residue one at
smooth primorial divisors beyond the logarithmic-square threshold. -/
abbrev LargeSmoothPrimorialTheta (ρ θ c : ℝ) (B : ℕ) : Prop :=
  ∀ᶠ z : ℕ in Filter.atTop,
    let X := Real.exp (ρ * (z : ℝ))
    ∃ E : Finset ℕ,
      E.card ≤ B ∧
        (∀ e ∈ E, 1 < e) ∧
        ∀ d : ℕ,
          X ^ c < d →
            ⌊Real.exp (Real.log (z : ℝ) ^ 2)⌋₊ < d →
            d ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
            (∀ p ∈ d.primeFactors, Real.log (p : ℝ) ^ 2 < Real.log d) →
            (d : ℝ) ≤ X ^ θ →
            (∀ e ∈ E, ¬e ∣ d) → X ^ (1 - θ) / 2 ≤ thetaInProgressionReal ((d : ℝ) * X ^ (1 - θ)) d 1

/-- For any fixed distribution exponent below one, small moduli are supplied
unconditionally. Only the smooth primorial theta estimate above a positive power
remains, with the same power cutoff for all positive exponential seed scales. -/
theorem smooth_primorial_theta_above_power {θ : ℝ} (ht : θ < 1) :
    ∃ c : ℝ,
      0 < c ∧
        ∃ D : ℕ,
          ∀ ρ : ℝ,
            0 < ρ →
              ∀ B : ℕ,
                LargeSmoothPrimorialTheta ρ θ c B →
                  ∀ᶠ z : ℕ in Filter.atTop, SmoothPrimorialTheta ρ θ (D + B) z := by
  obtain ⟨c, hc, D, hsmall⟩ := power_window_small_moduli_at (sub_pos.mpr ht)
  refine ⟨c, hc, D, fun ρ hρ B hlarge => ?_⟩
  let X (z : ℕ) := Real.exp (ρ * (z : ℝ))
  have hX : Filter.Tendsto X Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hρ)
  filter_upwards [hX.eventually hsmall, hlarge] with z hf he
  obtain ⟨F, hF, heF, hlow⟩ := hf
  obtain ⟨E, hE, heE, hhigh⟩ := he
  refine
    ⟨F ∪ E, (Finset.card_union_le _ _).trans (Nat.add_le_add hF hE), fun e h =>
      (Finset.mem_union.mp h).elim (fun h => (heF e h).1) (heE e), ?_⟩
  intro d hd hdN hs hcut hav
  by_cases h : (d : ℝ) ≤ X z ^ c
  · let t := X z ^ (1 - θ)
    have ht₀ : 0 ≤ t := Real.rpow_nonneg (Real.exp_pos _).le _
    have hd₀ := (Nat.zero_le _).trans_lt hd
    have hl :=
      hlow ((d : ℝ) * t) (le_mul_of_one_le_left ht₀ (Nat.one_le_cast.mpr hd₀)) d 1 hd₀ h
        (Nat.coprime_one_left _) (fun e he => hav e (Finset.mem_union_left _ he))
    apply le_trans _ hl
    have hφ := Nat.cast_pos (α := ℝ) |>.mpr (Nat.totient_pos.mpr hd₀)
    apply (le_div_iff₀ (mul_pos (by norm_num only) hφ)).mpr
    have hv := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr (Nat.totient_le d)) ht₀
    change t / 2 * _ ≤ _
    linarith only [hv]
  · exact hhigh d (lt_of_not_ge h) hd hdN hs hcut (fun e he => hav e (Finset.mem_union_right _ he))

/-- Combining small-modulus supply with the large seed estimate yields the
second-stage theta estimate after taking the union of both exceptional sets. -/
private theorem seed_theta_of_power_window {c : ℝ} {D B : ℕ}
    (hsmall :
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
                    (∀ e ∈ E, ¬e ∣ q) → x / (2 * (q.totient : ℝ)) ≤ thetaInProgressionReal x q a)
    (hs : LargeSeedTheta c B) : ∀ᶠ u : ℕ in Filter.atTop, SeedDivisorTheta u (D + B) := by
  have ht :=
    (tendsto_rpow_atTop (by norm_num only : (0 : ℝ) < 5)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall' : ∀ᶠ u : ℕ in Filter.atTop, _ := ht.eventually hsmall
  filter_upwards [hsmall', hs, Filter.eventually_ge_atTop (1 : ℕ)] with u hF hE hu
  obtain ⟨F, hF, heF, hlow⟩ := hF
  intro x s L hs₂ huform hlog hsq hcop hfac
  obtain ⟨E, hE, heE, hhigh⟩ := hE x s L hs₂ huform hlog hsq hcop hfac
  refine
    ⟨F ∪ E, (Finset.card_union_le _ _).trans (Nat.add_le_add hF hE), fun e he =>
      (Finset.mem_union.mp he).elim (fun h => (heF e h).1) (fun h => (heE e h).1), fun e he =>
      (Finset.mem_union.mp he).elim (fun h => (heF e h).2) (fun h => (heE e h).2), ?_⟩
  intro d hdL hd hdu hav hd4
  have hd₀ := (Nat.zero_le _).trans_lt hd
  by_cases h : ((d * 4 : ℕ) : ℝ) ≤ ((u : ℝ) ^ 5) ^ c
  · have hu₁ : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr hu
    have harg : ((u : ℝ) ^ 5) ^ (1 - 83 / 200 : ℝ) ≤ ((d * u ^ 3 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast_mul (zero_le_one.trans hu₁), Nat.cast_ofNat, Nat.cast_mul,
        Nat.cast_pow]
      exact
        (Real.rpow_le_rpow_of_exponent_le hu₁ (by norm_num only : 5 * (1 - 83 / 200 : ℝ) ≤ 3)).trans
          (by
            rw [Real.rpow_ofNat]
            exact
              le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hu₁) _)
                (Nat.one_le_cast.mpr hd₀))
    simp only [Function.comp_apply, Real.rpow_ofNat] at hlow
    exact
      hlow _ harg _ _ (Nat.mul_pos hd₀ (by decide)) h
        (progressionCoprimeResidue_spec d 4 3 hd4 (by decide)).2.2
        (fun e he => hav e (Finset.mem_union_left _ he))
  · exact hhigh d (lt_of_not_ge h) hdL hd hdu (fun e he => hav e (Finset.mem_union_right _ he)) hd4

/-- A single positive power cutoff suffices for the second stage independently of
the seed scale and the first-stage distribution exponent. -/
theorem seed_theta_above_power :
    ∃ c : ℝ,
      0 < c ∧
        ∃ D : ℕ,
          ∀ B : ℕ, LargeSeedTheta c B → ∀ᶠ u : ℕ in Filter.atTop, SeedDivisorTheta u (D + B) := by
  obtain ⟨c, hc, D, hw⟩ := power_window_small_moduli
  exact ⟨c, hc, D, fun _ hs => seed_theta_of_power_window hw hs⟩

/-- For a positive power cutoff, only the first-stage residue one and the second-stage
CRT residue are required above the cutoff. Small moduli use unconditional theta supply. -/
theorem divisor_estimates_above_power :
    ∃ c : ℝ,
      0 < c ∧
        ∀ B : ℕ,
          LargePrimorialTheta c B →
            LargeSeedTheta c B →
            ∃ D : ℕ,
              (∀ᶠ z : ℕ in Filter.atTop, PrimorialDivisorTheta z) ∧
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
    refine
      ⟨F ∪ E, 0, hcost _ ((Finset.card_union_le _ _).trans (Nat.add_le_add hF hE)), fun e he =>
        (Finset.mem_union.mp he).elim (fun h => (heF e h).1) (heE e), ?_, ?_⟩
    · rw [Nat.cast_zero, zero_add]
      exact
        Real.one_le_exp
          (mul_nonneg (by norm_num only)
            (div_nonneg (Nat.cast_nonneg _)
              (Real.log_nonneg (Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans hz)))))
    · intro d hd hdN hsmooth hdx hav
      by_cases h : (d : ℝ) ≤ X z ^ c
      · let t := X z ^ (1 - 83 / 200 : ℝ)
        have ht₀ : 0 ≤ t := Real.rpow_nonneg (Real.exp_pos _).le _
        have hl :=
          hlow ((d : ℝ) * t) (le_mul_of_one_le_left ht₀ (Nat.one_le_cast.mpr hd)) d 1 hd h
            (Nat.coprime_one_left _) (fun e he => hav e (Finset.mem_union_left _ he))
        apply le_trans _ hl
        have hφ := Nat.cast_pos (α := ℝ) |>.mpr (Nat.totient_pos.mpr hd)
        apply (le_div_iff₀ (mul_pos (by norm_num only) hφ)).mpr
        have hv := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr (Nat.totient_le d)) ht₀
        change t / 2 * _ ≤ _
        linarith only [hv]
      · exact
          hhigh d (lt_of_not_ge h) hdN hsmooth hdx (fun e he => hav e (Finset.mem_union_right _ he))
  · exact seed_theta_of_power_window hsmall hs

/-- Above an exponential modulus cutoff, raising T to max(T,z) costs at most
a factor (qT)^δ uniformly for all positive integer heights. -/
theorem eventually_smooth_height_cost {v δ : ℝ} (hv : 0 < v) (hδ : 0 < δ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      ∀ q T : ℕ, Real.exp (v * z) ≤ q → 0 < T → (q : ℝ) * max T z ≤ ((q : ℝ) * T) ^ (1 + δ) := by
  filter_upwards [eventually_linear_exp_le (b := 0) (mul_pos hv hδ)] with z hz
  intro q T hq hT
  have hz' : (z : ℝ) ≤ Real.exp ((v * δ) * z) := by
    simpa only [zero_mul, Real.exp_zero, mul_one] using hz
  have hqpos := (Real.exp_pos _).trans_le hq
  have hT₁ := Nat.one_le_cast (α := ℝ).mpr hT
  have hqT := le_mul_of_one_le_right hqpos.le hT₁
  have he := Real.rpow_le_rpow (Real.exp_pos _).le (hq.trans hqT) hδ.le
  rw [← Real.exp_mul, show v * (z : ℝ) * δ = v * δ * z by ring] at he
  have hzT := hz'.trans he
  have hq₁ : (1 : ℝ) ≤ q := (Real.one_le_exp (mul_nonneg hv.le (Nat.cast_nonneg _))).trans hq
  have hbudget := Real.one_le_rpow (hq₁.trans hqT) hδ.le
  rw [Real.rpow_add (hqpos.trans_le hqT), Real.rpow_one, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hqpos.le
  rw [Nat.cast_max]
  exact
    max_le (le_mul_of_one_le_right (Nat.cast_nonneg _) hbudget)
      (hzT.trans (le_mul_of_one_le_left (Real.rpow_nonneg (hqpos.le.trans hqT) _) hT₁))

/-- At primorial divisors above the power cutoff, a density estimate at smooth heights
implies the same estimate at every positive height with exponent inflated by 1 + δ.
Counting the same occurrence labels preserves zero multiplicities. -/
theorem eventually_smooth_rectangle_transfer {v δ : ℝ} (hv : 0 < v) (hδ : 0 < δ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      ∀ q T : ℕ,
        Real.exp (v * z) ≤ q →
          0 < T →
          q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
          ∀ σ C e : ℝ,
            σ ≤ 1 →
              0 ≤ C →
              0 ≤ e →
              (∀ J : ℕ,
                T ≤ J →
                  (∀ p ∈ q.primeFactors, p ≤ J) →
                  (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                          (fun o ↦ o.1.val + 1 ∣ q)).card :
                      ℝ) ≤
                    C * ((q : ℝ) * J) ^ e) →
              (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ T).filter
                      (fun o ↦ o.1.val + 1 ∣ q)).card :
                  ℝ) ≤
                C * ((q : ℝ) * T) ^ ((1 + δ) * e) := by
  filter_upwards [eventually_smooth_height_cost hv hδ] with z hcost
  intro q T hq hT hd σ C e hσ hC he hrect
  let J := max T z
  have hbound :=
    hrect J (le_max_left _ _)
      (fun p hp =>
        ((NumberTheory.PrimeProducts.dvd_primeProductLE_iff.mp hd).2 p hp).trans (le_max_right _ _))
  have hsub :
    ((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ T).filter (fun o ↦ o.1.val + 1 ∣ q)) ⊆
      ((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
        (fun o ↦ o.1.val + 1 ∣ q)) := by
    intro o ho
    obtain ⟨hm, hlevel⟩ := Finset.mem_filter.mp ho
    refine Finset.mem_filter.mpr ⟨?_, hlevel⟩
    apply DirichletLFunction.LogFreeDensity.ledger_filter_subset _ (Finset.Subset.refl _)
    exact
      Finset.mem_filter.mpr
        ⟨hm, DirichletLFunction.LogFreeDensity.occurrence_re_ge hσ hm,
          (DirichletLFunction.LogFreeDensity.occurrence_height_le hm).trans
            (Nat.cast_le.mpr (le_max_left T z))⟩
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hbound.trans ?_)
  apply mul_le_mul_of_nonneg_left _ hC
  rw [Real.rpow_mul (mul_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg T))]
  exact Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg J)) (hcost q T hq hT) he

/-- On the lower strip ending at 4/5, the rational height and density losses
of one part in 10^8 fit the fixed exponent 2.307693 at every positive height. -/
theorem eventually_smooth_lower_strip {v : ℝ} (hv : 0 < v) :
    ∀ᶠ z : ℕ in Filter.atTop,
      ∀ q T : ℕ,
        Real.exp (v * z) ≤ q →
          0 < T →
          q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
          ∀ σ C : ℝ,
            σ ≤ 4 / 5 →
              0 ≤ C →
              (∀ J : ℕ,
                T ≤ J →
                  (∀ p ∈ q.primeFactors, p ≤ J) →
                  (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                          (fun o ↦ o.1.val + 1 ∣ q)).card :
                      ℝ) ≤
                    C * ((q : ℝ) * J) ^ ((30 / 13) * (1 - σ) + 1 / 100000000)) →
              (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ T).filter
                      (fun o ↦ o.1.val + 1 ∣ q)).card :
                  ℝ) ≤
                C * ((q : ℝ) * T) ^ ((2307693 / 1000000) * (1 - σ)) := by
  filter_upwards [eventually_smooth_rectangle_transfer hv
      (by norm_num only : (0 : ℝ) < 1 / 100000000)] with
    z hrect
  intro q T hq hT hd σ C hσ hC hs
  have hq₁ := (Real.one_le_exp (mul_nonneg hv.le (Nat.cast_nonneg z))).trans hq
  have hqT := one_le_mul_of_one_le_of_one_le hq₁ (Nat.one_le_cast (α := ℝ).mpr hT)
  have h :=
    hrect q T hq hT hd σ C _ (by linarith only [hσ]) hC
      (by linarith only [hσ] : 0 ≤ (30 / 13) * (1 - σ) + 1 / 100000000) hs
  exact
    h.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hqT (by linarith only [hσ])) hC)

/-- The smooth-modulus lower-strip count at the heights where all factors of q fit. -/
abbrev SmoothLowerRectangle (C₁ : ℝ) (q : ℕ) : Prop :=
  ∀ J : ℕ,
    2 ≤ J →
      (∀ p ∈ q.primeFactors, p ≤ J) →
      ∀ σ : ℝ,
        5666669 / 10000000 ≤ σ →
          σ ≤ 4 / 5 →
          (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                  (fun o ↦ o.1.val + 1 ∣ q)).card :
              ℝ) ≤
            C₁ * ((q : ℝ) * J) ^ ((30 / 13) * (1 - σ) + 1 / 100000000)

/-- The upper-strip count outside the logarithmic neighborhood covered unconditionally. -/
abbrev SmoothUpperRectangle (C₂ : ℝ) (q : ℕ) : Prop :=
  ∀ J : ℕ,
    2 ≤ J →
      ∀ σ : ℝ,
        4 / 5 < σ →
          σ < 1 →
          1 < (1 - σ) * Real.log (((q + 1 : ℕ) : ℝ) * J) →
          (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                  (fun o ↦ o.1.val + 1 ∣ q)).card :
              ℝ) ≤
            C₂ * ((q : ℝ) * J) ^ ((21 / 10) * (1 - σ))

/-- Smooth lower-strip density and a log-free upper-strip bound away from the final
logarithmic neighborhood imply the full rectangle estimate on large primorial divisors.
The unconditional family count covers the remaining neighborhood, including σ = 1. -/
theorem eventually_smooth_full_rectangle {v C₁ C₂ : ℝ} (hv : 0 < v) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ᶠ z : ℕ in Filter.atTop,
          ∀ q : ℕ,
            Real.exp (v * z) ≤ q →
              q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
              SmoothLowerRectangle C₁ q →
              SmoothUpperRectangle C₂ q →
              LevelRectangleBound (5666669 / 10000000) (2307693 / 1000000) C q := by
  let F :=
    DirichletLFunction.LogFreeDensity.familyDensityCoeff *
      Real.exp DirichletLFunction.LogFreeDensity.familyDensityExponent
  let C := max (max C₁ C₂) F
  have hC := hC₁.trans ((le_max_left C₁ C₂).trans (le_max_left _ F))
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_smooth_lower_strip hv] with z hlow
  intro q hq hd h₁ h₂ J hJ σ hlo hhi
  have hT := (by decide : 0 < 2).trans_le hJ
  have hbase :=
    one_le_mul_of_one_le_of_one_le
      ((Real.one_le_exp (mul_nonneg hv.le (Nat.cast_nonneg z))).trans hq)
      (Nat.one_le_cast (α := ℝ).mpr hT)
  have he : 0 ≤ (2307693 / 1000000 : ℝ) * (1 - σ) := by linarith only [hhi]
  have hge := Real.one_le_rpow hbase he
  by_cases hs : σ ≤ 4 / 5
  · exact
      (hlow q J hq hT hd σ C₁ hs hC₁ (fun j hj hp => h₁ j (hJ.trans hj) hp σ hlo hs)).trans
        (mul_le_mul_of_nonneg_right ((le_max_left C₁ C₂).trans (le_max_left _ F))
          (zero_le_one.trans hge))
  by_cases hg : (1 - σ) * Real.log (((q + 1 : ℕ) : ℝ) * J) ≤ 1
  · have hh := level_rectangle_near_one hJ (by linarith only [hlo]) hhi hg
    dsimp only at hh
    rw [mul_one] at hh
    exact (hh.trans (le_max_right _ F)).trans (le_mul_of_one_le_right hC hge)
  have hlt : σ < 1 :=
    lt_of_le_of_ne hhi
      (fun h =>
        hg
          (by
            rw [h, sub_self, zero_mul]; norm_num only))
  refine (h₂ J hJ σ (lt_of_not_ge hs) hlt (lt_of_not_ge hg)).trans ?_
  exact
    mul_le_mul ((le_max_right C₁ C₂).trans (le_max_left _ F))
      (Real.rpow_le_rpow_of_exponent_le hbase (by linarith only [hhi]))
      (Real.rpow_nonneg (zero_le_one.trans hbase) _) hC

/-- At the smooth coefficient parameters, fixed-level rectangles are needed only for
the large eligible primorial divisors and heights through the outer ceiling plus two.
The half-scale estimate chooses one bounded
exceptional family at each outer scale, independently of the modulus. -/
theorem large_smooth_theta_of_bounded_counts {ρ c C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hc :
      ∀ᶠ z : ℕ in Filter.atTop,
        let X := Real.exp (ρ * (z : ℝ))
        ∀ q : ℕ,
          X ^ c < q →
            q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
            (q : ℝ) ≤ X ^ (433333 / 1000000 : ℝ) →
            ∀ J : ℕ,
              2 ≤ J →
                J ≤ ⌈X⌉₊ + 2 →
                ∀ σ : ℝ,
                  5666669 / 10000000 ≤ σ →
                    σ ≤ 1 →
                    (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                            (fun o ↦ o.1.val + 1 ∣ q)).card :
                        ℝ) ≤
                      C * ((q : ℝ) * J) ^ ((2307693 / 1000000) * (1 - σ))) :
    ∃ B : ℕ, LargeSmoothPrimorialTheta ρ (433333 / 1000000) c B := by
  let θ : ℝ := 433333 / 1000000
  obtain ⟨B, hw⟩ :=
    eventually_theta_of_local_density (θ := θ) (τ := 5666669 / 10000000) (A := 2307693 / 1000000)
      (d := 1 / 10000000) hC (by norm_num only [θ]) (by norm_num only) (by norm_num only [θ])
      (by norm_num only) (by norm_num only) (by norm_num only [θ]) (by norm_num only)
  refine ⟨B, ?_⟩
  have hlim :=
    Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hρ)
  filter_upwards [hc, hlim.eventually hw] with z hrect he
  obtain ⟨E, hB, hE, _, hw⟩ := he
  let X := Real.exp (ρ * (z : ℝ))
  refine ⟨E, hB, hE, ?_⟩
  intro q hlarge hcut hd _ hq hav
  have hp : 0 < q := (Nat.zero_le _).trans_lt hcut
  have hx := Real.exp_pos (ρ * (z : ℝ))
  have hu := Real.rpow_nonneg hx.le (1 - θ)
  have hlo := le_mul_of_one_le_left hu (Nat.one_le_cast (α := ℝ).mpr hp)
  have hhi : (q : ℝ) * X ^ (1 - θ) ≤ X :=
    (mul_le_mul_of_nonneg_right hq hu).trans_eq
      (by rw [← Real.rpow_add hx, show θ + (1 - θ) = 1 by ring, Real.rpow_one])
  have hnR :=
    Nat.cast_le.mp
      ((Nat.cast_le (α := ℝ)).mpr (le_refl q) |>.trans
        ((le_mul_of_one_le_right (Nat.cast_nonneg q)
              (Real.one_le_rpow (Real.one_le_exp (mul_nonneg hρ.le (Nat.cast_nonneg z)))
                (by norm_num only [θ] : 0 ≤ 1 - θ))).trans
          (hhi.trans (Nat.le_ceil X))))
  have hh :=
    hw _ hlo hhi q 1 hp le_rfl hav (Nat.coprime_one_left _)
      (dyadic_of_bounded_rectangle (by norm_num only) hC hp hnR (Nat.le_add_left 2 _)
        (fun J hJ hJT ↦
          hrect q hlarge hd hq J hJ (hJT.trans (Nat.add_le_add_right (Nat.ceil_mono hhi) 2))))
  refine le_trans ?_ hh
  apply (le_div_iff₀ (mul_pos (by norm_num only) (Nat.cast_pos.mpr (Nat.totient_pos.mpr hp)))).mpr
  have hφ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr (Nat.totient_le q)) hu
  calc
    _ = (q.totient : ℝ) * X ^ (1 - θ) := by
      change X ^ (1 - θ) / 2 * _ = _; ring
    _ ≤ _ := hφ

/-- At the smooth coefficient parameters, fixed-level rectangles are needed only for
the large eligible primorial divisors. The half-scale estimate chooses one bounded
exceptional family at each outer scale, independently of the modulus. -/
theorem large_smooth_theta_of_rectangles {ρ c C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hc :
      ∀ᶠ z : ℕ in Filter.atTop,
        let X := Real.exp (ρ * (z : ℝ))
        ∀ q : ℕ,
          X ^ c < q →
            q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
            (q : ℝ) ≤ X ^ (433333 / 1000000 : ℝ) →
            LevelRectangleBound (5666669 / 10000000) (2307693 / 1000000) C q) :
    ∃ B : ℕ, LargeSmoothPrimorialTheta ρ (433333 / 1000000) c B := by
  apply large_smooth_theta_of_bounded_counts hρ hC
  filter_upwards [hc] with z hz
  intro X q hq hd hqX J hJ _ σ hlo hhi
  exact hz q hq hd hqX J hJ σ hlo hhi

/-- For each positive seed scale there is a power cutoff above which the two
strip estimates on eligible primorial divisors suffice for first-stage theta supply.
The small-modulus window supplies all levels below that cutoff. -/
theorem smooth_theta_of_strip_counts {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c > (0 : ℝ),
      ∀ C₁ C₂ : ℝ,
        0 ≤ C₁ →
          (∀ᶠ z : ℕ in Filter.atTop,
              let X := Real.exp (ρ * (z : ℝ))
              ∀ q : ℕ,
                X ^ c < q →
                  q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
                  (q : ℝ) ≤ X ^ (433333 / 1000000 : ℝ) →
                  SmoothLowerRectangle C₁ q ∧ SmoothUpperRectangle C₂ q) →
            ∃ D : ℕ, ∀ᶠ z : ℕ in Filter.atTop, SmoothPrimorialTheta ρ (433333 / 1000000) D z := by
  obtain ⟨c, hc, D, hsmall⟩ :=
    smooth_primorial_theta_above_power (by norm_num only : (433333 / 1000000 : ℝ) < 1)
  refine ⟨c, hc, ?_⟩
  intro C₁ C₂ hC₁ hcounts
  obtain ⟨C, hC, hrect⟩ := eventually_smooth_full_rectangle (C₂ := C₂) (mul_pos hρ hc) hC₁
  obtain ⟨B, hB⟩ :=
    large_smooth_theta_of_rectangles hρ hC (c := c)
      (by
        filter_upwards [hcounts, hrect] with z hz hr
        intro X q hq hd hqX
        obtain ⟨hl, hu⟩ := hz q hq hd hqX
        apply hr q _ hd hl hu
        rw [mul_right_comm, Real.exp_mul]
        exact hq.le)
  exact ⟨D + B, hsmall ρ hρ B hB⟩

/-- The height-padding transfer uses only the rectangle at max(T,z). -/
private theorem smooth_rectangle_at_max {v δ : ℝ} (hv : 0 < v) (hδ : 0 < δ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      ∀ q T : ℕ,
        Real.exp (v * z) ≤ q →
          0 < T →
          ∀ σ C e : ℝ,
            σ ≤ 1 →
              0 ≤ C →
              0 ≤ e →
              (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ (max T z)).filter
                      (fun o ↦ o.1.val + 1 ∣ q)).card :
                  ℝ) ≤
                C * ((q : ℝ) * max T z) ^ e →
              (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ T).filter
                      (fun o ↦ o.1.val + 1 ∣ q)).card :
                  ℝ) ≤
                C * ((q : ℝ) * T) ^ ((1 + δ) * e) := by
  filter_upwards [eventually_smooth_height_cost hv hδ] with z hcost
  intro q T hq hT σ C e hσ hC he hrect
  let J := max T z
  have hbound := hrect
  have hsub :
    ((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ T).filter (fun o ↦ o.1.val + 1 ∣ q)) ⊆
      ((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
        (fun o ↦ o.1.val + 1 ∣ q)) := by
    intro o ho
    obtain ⟨hm, hlevel⟩ := Finset.mem_filter.mp ho
    refine Finset.mem_filter.mpr ⟨?_, hlevel⟩
    apply DirichletLFunction.LogFreeDensity.ledger_filter_subset _ (Finset.Subset.refl _)
    exact
      Finset.mem_filter.mpr
        ⟨hm, DirichletLFunction.LogFreeDensity.occurrence_re_ge hσ hm,
          (DirichletLFunction.LogFreeDensity.occurrence_height_le hm).trans
            (Nat.cast_le.mpr (le_max_left T z))⟩
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hbound.trans ?_)
  apply mul_le_mul_of_nonneg_left _ hC
  rw [Real.rpow_mul (mul_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg T))]
  exact Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg J)) (hcost q T hq hT) he

/-- The lower-strip exponent absorbs padding from T to max(T,z). -/
private theorem smooth_lower_at_max {v : ℝ} (hv : 0 < v) :
    ∀ᶠ z : ℕ in Filter.atTop,
      ∀ q T : ℕ,
        Real.exp (v * z) ≤ q →
          0 < T →
          ∀ σ C : ℝ,
            σ ≤ 4 / 5 →
              0 ≤ C →
              (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ (max T z)).filter
                      (fun o ↦ o.1.val + 1 ∣ q)).card :
                  ℝ) ≤
                C * ((q : ℝ) * max T z) ^ ((30 / 13) * (1 - σ) + 1 / 100000000) →
              (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ T).filter
                      (fun o ↦ o.1.val + 1 ∣ q)).card :
                  ℝ) ≤
                C * ((q : ℝ) * T) ^ ((2307693 / 1000000) * (1 - σ)) := by
  filter_upwards [smooth_rectangle_at_max hv (by norm_num only : (0 : ℝ) < 1 / 100000000)] with z
    hrect
  intro q T hq hT σ C hσ hC hs
  have hq₁ := (Real.one_le_exp (mul_nonneg hv.le (Nat.cast_nonneg z))).trans hq
  have hqT := one_le_mul_of_one_le_of_one_le hq₁ (Nat.one_le_cast (α := ℝ).mpr hT)
  have h :=
    hrect q T hq hT σ C _ (by linarith only [hσ]) hC
      (by linarith only [hσ] : 0 ≤ (30 / 13) * (1 - σ) + 1 / 100000000) hs
  exact
    h.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hqT (by linarith only [hσ])) hC)

/-- Lower-strip bound for heights through H containing all prime factors. -/
abbrev SmoothLowerRectangleUpTo (C₁ : ℝ) (H q : ℕ) : Prop :=
  ∀ J : ℕ,
    2 ≤ J →
      J ≤ H →
      (∀ p ∈ q.primeFactors, p ≤ J) →
      ∀ σ : ℝ,
        5666669 / 10000000 ≤ σ →
          σ ≤ 4 / 5 →
          (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                  (fun o ↦ o.1.val + 1 ∣ q)).card :
              ℝ) ≤
            C₁ * ((q : ℝ) * J) ^ ((30 / 13) * (1 - σ) + 1 / 100000000)

/-- The height denominators for five lower-strip rectangles, ordered by increasing
right endpoint. Further left, the conductor exponent pays for greater height. -/
def leftPacketDenominator (i : Fin 5) : ℕ :=
  ![210, 300, 500, 880, 2000] i

/-- The real-part cutoff at which the corresponding height denominator meets the target. -/
noncomputable def leftPacketThreshold (i : Fin 5) : ℝ :=
  ![5669 / 10000, 28407 / 50000, 5693 / 10000, 142513 / 250000, 2853 / 5000] i

/-- The common-height numerator chosen for each rectangle after charging most
of the small-conductor height factor to the target density bound. -/
noncomputable def leftCommonNumerator (i : Fin 5) : ℝ :=
  ![9992 / 10000, 9963 / 10000, 9937 / 10000, 9919 / 10000, 9907 / 10000] i

/-- Each choice satisfies the two exponent comparisons used for individual conductors
and for the small-conductor remainder of the common-height proof. -/
private theorem left_packet_parameters (i : Fin 5) :
    let k := leftPacketDenominator i
    let τ := leftPacketThreshold i
    let ρ := leftCommonNumerator i
    0 < k ∧
      τ ≤ 59 / 100 ∧
      DirichletLFunction.LogFreeDensity.leftPowerExponent (1 / (k : ℝ)) τ ≤ 30 / 13 * (1 - τ) ∧
      ρ ∈ Set.Icc (99 / 100) 1 ∧ ρ + ρ / (100 * (k : ℝ)) + 1 / 5000 ≤ 30 / 13 * (1 - τ) := by
  fin_cases i <;>
    norm_num only [leftPacketDenominator, leftPacketThreshold, leftCommonNumerator, Set.mem_Icc,
      DirichletLFunction.LogFreeDensity.leftPowerExponent, Matrix.cons_val_zero',
      Matrix.cons_val_succ', and_self]

/-- Largest integral height admitted by a rectangle for the given conductor. -/
noncomputable def leftPacketHeight (w : Fin 5) (d : ℕ) : ℕ :=
  ⌊(d : ℝ) ^ (1 / (leftPacketDenominator w : ℝ)) - 1 / 5⌋₊

/-- A lower-strip occurrence whose own ordinate is in a proved rectangle.
The ambient ledger may extend above its conductor's height cutoff. -/
noncomputable abbrev leftPacketRegion {q : ℕ} (σ : ℝ)
    (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) : Prop :=
  ∃ w : Fin 5,
    σ ≤ leftPacketThreshold w ∧
      |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ leftPacketHeight w (o.1.val + 1)

/-- The integral cutoff fits inside the admissible power height for positive conductors. -/
private theorem left_packet_height_le (w : Fin 5) {d : ℕ} (hd : 0 < d) :
    (leftPacketHeight w d : ℝ) + 1 / 5 ≤ (d : ℝ) ^ (1 / (leftPacketDenominator w : ℝ)) := by
  have hpow :=
    Real.one_le_rpow (Nat.one_le_cast (α := ℝ).mpr hd)
      (div_nonneg zero_le_one (Nat.cast_nonneg (leftPacketDenominator w)))
  exact (le_sub_iff_add_le).mp (Nat.floor_le (by linarith only [hpow]))

/-- The whole lower-strip ledger is already supplied at common heights in any rectangle. -/
noncomputable abbrev leftCommonHeight (q J : ℕ) (σ : ℝ) : Prop :=
  ∃ w : Fin 5,
    σ ≤ leftPacketThreshold w ∧
      (J : ℝ) + 1 / 5 ≤ (q : ℝ) ^ (leftCommonNumerator w / (leftPacketDenominator w : ℝ))

/-- Sum the individual-height estimates, using a union so that each
occurrence is counted only once on the left-hand side. -/
private theorem left_packet_union_count :
    ∃ K : ℝ,
      0 < K ∧
        ∀ (q J : ℕ) (σ : ℝ),
          0 < q →
            1 ≤ J →
            5666669 / 10000000 ≤ σ →
            ((((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                        (fun o ↦ o.1.val + 1 ∣ q)).filter
                    (leftPacketRegion σ)).card :
                ℝ) ≤
              K * ((q : ℝ) * J) ^ (30 / 13 * (1 - σ) + 1 / 100000000) := by
  classical
  have hc (w : Fin 5) :=
    let hp := left_packet_parameters w
    let hk₀ := Nat.cast_pos (α := ℝ).mpr hp.1
    DirichletLFunction.LogFreeDensity.left_power_packet_density (div_pos zero_lt_one hk₀)
      ((div_le_one hk₀).mpr (Nat.one_le_cast.mpr (Nat.succ_le_of_lt hp.1))) hp.2.1 hp.2.2.1
      (by norm_num only : (0 : ℝ) < 1 / 100000000)
  choose K hK using hc
  refine ⟨∑ w, K w, Finset.sum_pos (fun w _ ↦ (hK w).1) ⟨0, Finset.mem_univ _⟩, ?_⟩
  intro q J σ hq hJ hlo
  let S :=
    (DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter (fun o ↦ o.1.val + 1 ∣ q)
  let U (w : Fin 5) :=
    S.filter
      (fun o ↦
        σ ≤ leftPacketThreshold w ∧
          |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤
            leftPacketHeight w (o.1.val + 1))
  have hsub : S.filter (leftPacketRegion σ) ⊆ Finset.univ.biUnion U := by
    intro o ho
    obtain ⟨hoS, w, hw⟩ := Finset.mem_filter.mp ho
    exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hoS, hw⟩⟩
  have hcard : ((S.filter (leftPacketRegion σ)).card : ℝ) ≤ ∑ w : Fin 5, ((U w).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [Finset.sum_mul]
  apply hcard.trans (Finset.sum_le_sum (fun w _ ↦ ?_))
  by_cases hσ : σ ≤ leftPacketThreshold w
  · have hU : U w ⊆ DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hσ₁ : σ ≤ 1 := by
      have hw := (left_packet_parameters w).2.1
      linarith only [hw, hσ]
    have h :=
      (hK w).2 (leftPacketHeight w) (U w) hq hU (by linarith only [hlo]) hσ
        (fun _ ho ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp ho).1).2)
        (fun _ ho ↦ DirichletLFunction.LogFreeDensity.occurrence_re_ge hσ₁ (hU ho))
        (fun _ ho ↦ (Finset.mem_filter.mp ho).2.2)
        (fun o _ ↦ left_packet_height_le w (Nat.succ_pos o.1.val))
    exact
      h.trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg q)
            (le_mul_of_one_le_right (Nat.cast_nonneg q) (Nat.one_le_cast.mpr hJ))
            (by linarith only [hσ₁]))
          (hK w).1.le)
  · simp only [U, hσ, false_and, Finset.filter_false, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (hK w).1.le (Real.rpow_nonneg (by positivity) _)

/-- The portion of the lower-strip density input left after the proved power-height count.
Only occurrences outside the proved height rectangles require a bound. -/
abbrev SmoothLowerRemainderUpTo (C : ℝ) (H q : ℕ) : Prop :=
  ∀ J : ℕ,
    2 ≤ J →
      J ≤ H →
      (∀ p ∈ q.primeFactors, p ≤ J) →
      ∀ σ : ℝ,
        5666669 / 10000000 ≤ σ →
          σ ≤ 4 / 5 →
          ((((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                      (fun o ↦ o.1.val + 1 ∣ q)).filter
                  (fun o ↦ ¬leftPacketRegion σ o)).card :
              ℝ) ≤
            C * ((q : ℝ) * J) ^ (30 / 13 * (1 - σ) + 1 / 100000000)

/-- Add the proved low-height packet to the remaining lower-strip count.
The constant for the proved packet is independent of both the level and the height cap. -/
theorem smooth_lower_of_remainder :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {C : ℝ} {H q : ℕ},
          0 < q → SmoothLowerRemainderUpTo C H q → SmoothLowerRectangleUpTo (C + K) H q := by
  classical
  obtain ⟨K, hk, hK⟩ := left_packet_union_count
  refine ⟨K, hk, ?_⟩
  intro C H q hq hrem J hJ hH hprime σ hlo hhi
  let S :=
    (DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter (fun o ↦ o.1.val + 1 ∣ q)
  let P := leftPacketRegion (q := q) σ
  let A := ((q : ℝ) * J) ^ (30 / 13 * (1 - σ) + 1 / 100000000)
  have hrest : ((S.filter (fun o ↦ ¬P o)).card : ℝ) ≤ C * A := hrem J hJ hH hprime σ hlo hhi
  have hgood : ((S.filter P).card : ℝ) ≤ K * A := hK q J σ hq ((by decide : 1 ≤ 2).trans hJ) hlo
  have hc := congrArg (fun n : ℕ ↦ (n : ℝ)) (Finset.card_filter_add_card_filter_not (s := S) P)
  rw [Nat.cast_add] at hc
  change (S.card : ℝ) ≤ (C + K) * A
  rw [← hc, add_mul, add_comm (C * A)]
  exact add_le_add hgood hrest

/-- Lower-strip density still needed after the conductor-specific and common-height
bounds. The input counts only zeros outside the supplied rectangles. -/
abbrev SmoothLowerDensityInput (C : ℝ) (H q : ℕ) : Prop :=
  ∀ J : ℕ,
    2 ≤ J →
      J ≤ H →
      (∀ p ∈ q.primeFactors, p ≤ J) →
      ∀ σ : ℝ,
        5666669 / 10000000 ≤ σ →
          σ ≤ 4 / 5 →
          ¬leftCommonHeight q J σ →
          ((((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                      (fun o ↦ o.1.val + 1 ∣ q)).filter
                  (fun o ↦ ¬leftPacketRegion σ o)).card :
              ℝ) ≤
            C * ((q : ℝ) * J) ^ (30 / 13 * (1 - σ) + 1 / 100000000)

/-- Supply the lower-strip bound from its remaining heights and conductors.
On the left strip at small common height the whole divisor ledger is covered by the proved count. -/
theorem eventually_smooth_lower_of_remaining :
    ∃ K : ℝ,
      0 < K ∧
        ∀ᶠ q : ℕ in Filter.atTop,
          ∀ {C : ℝ} {H : ℕ},
            0 ≤ C → SmoothLowerDensityInput C H q → SmoothLowerRectangleUpTo (C + K) H q := by
  classical
  have hc (w : Fin 5) :=
    let hp := left_packet_parameters w
    DirichletLFunction.LogFreeDensity.left_divisor_ledger_small_height hp.1 hp.2.1 hp.2.2.1
      hp.2.2.2.1 hp.2.2.2.2
  choose A hA hsmall using hc
  let D := ∑ w, A w
  have hD : 0 < D := Finset.sum_pos (fun w _ ↦ hA w) ⟨0, Finset.mem_univ _⟩
  obtain ⟨B, hb, hB⟩ := smooth_lower_of_remainder
  refine ⟨D + B, add_pos hD hb, ?_⟩
  have hall := Filter.eventually_all.mpr hsmall
  filter_upwards [hall, Filter.eventually_ge_atTop (1 : ℕ)] with q hsq hq
  intro C H hC hrem
  rw [← add_assoc]
  apply hB hq
  intro J hJ hH hprime σ hlo hhi
  let e := 30 / 13 * (1 - σ) + 1 / 100000000
  have he : 0 ≤ ((q : ℝ) * J) ^ e := Real.rpow_nonneg (by positivity) _
  by_cases hs : leftCommonHeight q J σ
  · obtain ⟨w, hσ, hheight⟩ := hs
    apply (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans
    have hw : A w ≤ D := Finset.single_le_sum (fun i _ ↦ (hA i).le) (Finset.mem_univ w)
    exact
      (hsq w J σ ((by decide : 1 ≤ 2).trans hJ) hlo hσ hheight).trans
        (mul_le_mul_of_nonneg_right (hw.trans (le_add_of_nonneg_left hC)) he)
  · exact
      (hrem J hJ hH hprime σ hlo hhi hs).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) he)

/-- Upper-strip bound for heights through H outside the final logarithmic neighborhood. -/
abbrev SmoothUpperRectangleUpTo (C₂ : ℝ) (H q : ℕ) : Prop :=
  ∀ J : ℕ,
    2 ≤ J →
      J ≤ H →
      ∀ σ : ℝ,
        4 / 5 < σ →
          σ < 1 →
          1 < (1 - σ) * Real.log (((q + 1 : ℕ) : ℝ) * J) →
          (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                  (fun o ↦ o.1.val + 1 ∣ q)).card :
              ℝ) ≤
            C₂ * ((q : ℝ) * J) ^ ((21 / 10) * (1 - σ))

/-- The power cutoff for the small conductor-height rectangle. The floor
is raised to two when needed to apply the diagonal family count. -/
noncomputable def densitySmallCutoff (a : ℝ) (q J : ℕ) : ℕ :=
  max 2 ⌊((q : ℝ) * J) ^ (a / DirichletLFunction.LogFreeDensity.familyDensityExponent)⌋₊

/-- The unconditional diagonal density estimate supplies the target
exponent for zeros whose conductor and ordinate lie below the small cutoff. -/
private theorem smooth_small_packet {a : ℝ} (ha : 0 ≤ a) :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {q J : ℕ} {σ : ℝ},
          0 < q →
            2 ≤ J →
              1 / 2 ≤ σ →
                σ ≤ 1 →
                  let D := densitySmallCutoff a q J
                  (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                            (fun o ↦ o.1.val + 1 ∣ q)).filter
                        (fun o ↦
                          o.1.val + 1 ≤ D ∧
                            |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ D)).card ≤
                    K * ((q : ℝ) * J) ^ (a * (1 - σ)) := by
  classical
  let A := DirichletLFunction.LogFreeDensity.familyDensityExponent
  let C := DirichletLFunction.LogFreeDensity.familyDensityCoeff
  obtain ⟨hA, hC, hcount⟩ := DirichletLFunction.LogFreeDensity.familyDensity_at
  refine ⟨C * (2 : ℝ) ^ A, mul_pos hC (Real.rpow_pos_of_pos (by norm_num only) _), ?_⟩
  intro q J σ hq hJ hlo hhi D
  let Q := (q : ℝ) * J
  let b := a / A
  let e := A * (1 - σ)
  let S :=
    ((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
          (fun o ↦ o.1.val + 1 ∣ q)).filter
      (fun o ↦ o.1.val + 1 ≤ D ∧ |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ D)
  have hS : S ⊆ DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hQ : 1 ≤ Q :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hq)
      (Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans hJ))
  have hb : 0 ≤ b := div_nonneg ha hA.le
  have hbQ : 1 ≤ Q ^ b := Real.one_le_rpow hQ hb
  have hD : (D : ℝ) ≤ 2 * Q ^ b := by
    dsimp only [D, densitySmallCutoff]
    rw [Nat.cast_max, max_le_iff]
    exact
      ⟨by
        norm_num only [Nat.cast_ofNat]; linarith only [hbQ],
        (Nat.floor_le (zero_le_one.trans hbQ)).trans
          (le_mul_of_one_le_left (zero_le_one.trans hbQ) (by norm_num only))⟩
  have hde : 2 ≤ D := le_max_left _ _
  have he : 0 ≤ e := mul_nonneg hA.le (sub_nonneg.mpr hhi)
  have hcap : (D : ℝ) ^ e ≤ (2 : ℝ) ^ A * Q ^ (a * (1 - σ)) := by
    apply (Real.rpow_le_rpow (Nat.cast_nonneg _) hD he).trans
    rw [Real.mul_rpow (by norm_num only) (zero_le_one.trans hbQ), ←
      Real.rpow_mul (zero_le_one.trans hQ)]
    have hbe : b * e = a * (1 - σ) := by
      dsimp only [b, e]
      field_simp [show A ≠ 0 from hA.ne']
    rw [hbe]
    exact
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num only)
          (by
            dsimp only [e]
            nlinarith only [mul_nonneg hA.le ((by norm_num only : (0 : ℝ) ≤ 1 / 2).trans hlo)]))
        (Real.rpow_nonneg (zero_le_one.trans hQ) _)
  calc
    (S.card : ℝ) ≤ DirichletLFunction.LogFreeDensity.familyNatZeros D σ D :=
      DirichletLFunction.LogFreeDensity.packet_card_le_family_rect S hS
        (fun o ho ↦ (Finset.mem_filter.mp ho).2.1)
        (fun _ ho ↦ DirichletLFunction.LogFreeDensity.occurrence_re_ge hhi (hS ho))
        (fun o ho ↦ (Finset.mem_filter.mp ho).2.2)
    _ ≤ C * (D : ℝ) ^ e := by
      rw [DirichletLFunction.LogFreeDensity.familyNatZeros_eq]
      exact hcount D hde σ hlo hhi
    _ ≤ _ := (mul_le_mul_of_nonneg_left hcap hC.le).trans_eq (by rw [mul_assoc])

/-- The product of the conductor and the positive integral height of an occurrence. -/
noncomputable def occurrenceProduct {q : ℕ}
    (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) : ℝ :=
  (o.1.val + 1 : ℕ) * (max 1 ⌈|(DirichletLFunction.LogFreeDensity.occurrenceValue o).im|⌉₊ : ℕ)

/-- The sum of the totient fractions of the divisors of q, used when the
linear-height bound is summed at a common conductor-height product. -/
noncomputable def divisorTotientFraction (q : ℕ) : ℝ :=
  ∑ d ∈ q.divisors, (d.totient : ℝ) / d

/-- Every totient fraction is at most one, so the weighted loss is bounded
by the number of divisors. -/
private theorem divisor_totient_fraction_le (q : ℕ) :
    divisorTotientFraction q ≤ q.divisors.card := by
  unfold divisorTotientFraction
  calc
    _ ≤ ∑ _d ∈ q.divisors, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      have hpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
      exact
        (div_le_iff₀ hpos).mpr
          (by simpa only [one_mul] using (Nat.cast_le.mpr (Nat.totient_le d) : (d.totient : ℝ) ≤ d))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The cost of summing the linear-height bound over divisor conductors.
The logarithm is evaluated at a common upper bound A for the product. -/
noncomputable def divisorProductLoss (q : ℕ) (A : ℝ) : ℝ :=
  divisorTotientFraction q * Real.log (19 * A)

/-- Linear-height cost at conductor d up to the largest integral height
allowed by the product cutoff B and the ledger height J. -/
private noncomputable def conductorProductCost (d J : ℕ) (B : ℝ) : ℝ :=
  let T := min J ⌊B / (d : ℝ)⌋₊
  let c := DirichletLFunction.LogFreeDensity.primitiveHeightCharacterCount d
  (c : ℝ) * T * Real.log (max 2 ((d : ℝ) * (4 * T + 15)))

/-- Sum the individual conductor costs over the divisors of the level. -/
private noncomputable def cappedProductCost (q J : ℕ) (B : ℝ) : ℝ :=
  ∑ d ∈ q.divisors, conductorProductCost d J B

/-- The logarithmic factor is nonnegative at every clipped radius. -/
private theorem product_log_nonneg (P : ℝ) : 0 ≤ Real.log (max 2 P) :=
  Real.log_nonneg ((by norm_num only : (1 : ℝ) ≤ 2).trans (le_max_left _ _))

/-- Dropping the individual caps and using a common logarithm
gives the uniform product bound. -/
private theorem capped_product_cost_le {q J : ℕ} {B A : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A) (hA : 1 ≤ A) :
    cappedProductCost q J B ≤ divisorProductLoss q A * B := by
  unfold cappedProductCost divisorProductLoss divisorTotientFraction
  rw [mul_assoc, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d hd
  let T := min J ⌊B / (d : ℝ)⌋₊
  let P := (d : ℝ) * T
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
  have hT : (T : ℝ) ≤ B / d :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (div_nonneg hB hd₀.le))
  have hP : P ≤ B := by
    dsimp only [P]
    rw [mul_comm]
    exact (le_div_iff₀ hd₀).mp hT
  by_cases ht : T = 0
  · have hlog : 0 ≤ Real.log (19 * A) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num only) hA)
    simpa only [conductorProductCost, ← show T = min J ⌊B / (d : ℝ)⌋₊ from rfl, ht, Nat.cast_zero,
      mul_zero, zero_mul] using
      mul_nonneg (div_nonneg (Nat.cast_nonneg d.totient) hd₀.le) (mul_nonneg hlog hB)
  have ht₁ : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero ht)
  have harg : (d : ℝ) * (4 * T + 15) ≤ 19 * P := by
    dsimp only [P]
    nlinarith only [mul_nonneg hd₀.le (sub_nonneg.mpr ht₁)]
  have hlog : Real.log (max 2 ((d : ℝ) * (4 * T + 15))) ≤ Real.log (19 * A) :=
    Real.log_le_log (lt_of_lt_of_le (by norm_num only) (le_max_left _ _))
      (max_le (by linarith only [hA])
        (harg.trans (mul_le_mul_of_nonneg_left (hP.trans hBA) (by norm_num only))))
  let c := DirichletLFunction.LogFreeDensity.primitiveHeightCharacterCount d
  have hw : 0 ≤ (c : ℝ) / d := div_nonneg (Nat.cast_nonneg _) hd₀.le
  have : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
  have hcd : (c : ℝ) / d ≤ (d.totient : ℝ) / d :=
    div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (DirichletLFunction.LogFreeDensity.primitive_height_character_count_le d))
      hd₀.le
  calc
    conductorProductCost d J B = ((c : ℝ) / d) * (P * Real.log (max 2 ((d : ℝ) * (4 * T + 15)))) :=
      by
      unfold conductorProductCost
      change _ * _ * _ = _ * (((d : ℝ) * (T : ℝ)) * _)
      rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hd₀.ne']
    _ ≤ ((c : ℝ) / d) * (B * Real.log (19 * A)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hP hlog (product_log_nonneg _) hB) hw
    _ ≤ ((d.totient : ℝ) / d) * (B * Real.log (19 * A)) :=
      mul_le_mul_of_nonneg_right hcd (mul_nonneg hB ((product_log_nonneg _).trans hlog))
    _ = _ := by rw [mul_comm B]

/-- The Jensen cost per unit height is 21/20, 51/25, four or five,
depending on the real strip. -/
private noncomputable def productHeightFactor (σ : ℝ) : ℝ :=
  if 19 / 20 ≤ σ then 21 / 20 else if 16 / 25 ≤ σ then 51 / 25 else if 73 / 125 ≤ σ then 4 else 5

/-- Count a divisor-supported product region up to B, retaining each
conductor's totient fraction, capped height and logarithmic factor. -/
private theorem smooth_product_count {q J : ℕ} {σ τ B : ℝ} (hq : 0 < q) (hJ : 2 ≤ J)
    (hlo : 17 / 30 ≤ τ) (hhi : τ ≤ 1) :
    (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
              (fun o ↦ o.1.val + 1 ∣ q)).filter
          (fun o ↦
            occurrenceProduct o ≤ B ∧
              τ ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re)).card ≤
      cappedProductCost q J B * (productHeightFactor τ / Real.log (30 / 29)) := by
  classical
  let S :=
    ((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
          (fun o ↦ o.1.val + 1 ∣ q)).filter
      (fun o ↦
        occurrenceProduct o ≤ B ∧ τ ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re)
  let I := S.image Sigma.fst
  let w (d : ℕ) := conductorProductCost d J B
  let T (i : Fin q) : ℕ := min J ⌊B / (i.val + 1 : ℕ)⌋₊
  have hS : S ⊆ DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hfloor (o) (ho : o ∈ S) :
    max 1 ⌈|(DirichletLFunction.LogFreeDensity.occurrenceValue o).im|⌉₊ ≤
      ⌊B / (o.1.val + 1 : ℕ)⌋₊ := by
    apply Nat.le_floor
    apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos o.1.val))).mpr
    rw [mul_comm]
    exact (Finset.mem_filter.mp ho).2.1
  have hT (o) (ho : o ∈ S) :
    max 1 ⌈|(DirichletLFunction.LogFreeDensity.occurrenceValue o).im|⌉₊ ≤ T o.1 := by
    refine le_min (max_le ((by decide : 1 ≤ 2).trans hJ) ?_) (hfloor o ho)
    exact Nat.ceil_le.mpr (DirichletLFunction.LogFreeDensity.occurrence_height_le (hS ho))
  have hI : (∑ i ∈ I, w (i.val + 1)) ≤ cappedProductCost q J B := by
    have hi : Set.InjOn (fun i : Fin q ↦ i.val + 1) I := fun _ _ _ _ h ↦
      Fin.ext (Nat.add_right_cancel h)
    have hs : I.image (fun i ↦ i.val + 1) ⊆ q.divisors := by
      intro d hm
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hi
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ho).1).2, hq.ne'⟩
    rw [← Finset.sum_image hi]
    exact
      Finset.sum_le_sum_of_subset_of_nonneg hs
        (fun d _ _ ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (product_log_nonneg _))
  have hcount :=
    DirichletLFunction.LogFreeDensity.packet_card_le_rectangles (σ := τ) T S hS
      (fun _ ho ↦ (Finset.mem_filter.mp ho).2.2)
      (fun o ho ↦ (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans (hT o ho))))
  have hsingle (i : Fin q) (hi : i ∈ I) :
    DirichletLFunction.LogFreeDensity.primitiveHeightZeros q i τ (T i) ≤
      w (i.val + 1) * (productHeightFactor τ / Real.log (30 / 29)) := by
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hi
    have ht : 1 ≤ T o.1 := (le_max_left 1 _).trans (hT o ho)
    let d := o.1.val + 1
    have hsingle' :
      DirichletLFunction.LogFreeDensity.primitiveHeightZeros q o.1 τ (T o.1) ≤
        (DirichletLFunction.LogFreeDensity.primitiveHeightCharacterCount d : ℝ) *
          (productHeightFactor τ * (T o.1 : ℝ) *
            (Real.log (max 2 ((d : ℝ) * (4 * T o.1 + 15))) / Real.log (30 / 29))) := by
      by_cases hu : (19 / 20 : ℝ) ≤ τ
      · simpa only [productHeightFactor, ite_eq_left hu] using
          DirichletLFunction.LogFreeDensity.unit_primitive_height_sharp o.1 hu hhi
            (zero_lt_one.trans_le ht)
      · by_cases hf : (16 / 25 : ℝ) ≤ τ
        · simpa only [productHeightFactor, ite_eq_right hu, ite_eq_left hf] using
            DirichletLFunction.LogFreeDensity.half_primitive_height_sharp o.1 hf hhi
              (zero_lt_one.trans_le ht)
        · by_cases hσ : (73 / 125 : ℝ) ≤ τ
          · simpa only [productHeightFactor, ite_eq_right hu, ite_eq_right hf, ite_eq_left hσ] using
              DirichletLFunction.LogFreeDensity.right_primitive_height_sharp o.1 hσ hhi
                (zero_lt_one.trans_le ht)
          · simpa only [productHeightFactor, ite_eq_right hu, ite_eq_right hf,
              ite_eq_right hσ] using
              DirichletLFunction.LogFreeDensity.left_primitive_height_sharp o.1 hlo hhi
                (zero_lt_one.trans_le ht)
    refine hsingle'.trans_eq ?_
    unfold w conductorProductCost
    dsimp only
    dsimp only [d]
    ring
  have hfactor : 0 ≤ productHeightFactor τ := by
    unfold productHeightFactor
    split_ifs <;> norm_num only
  have hnonneg : 0 ≤ productHeightFactor τ / Real.log (30 / 29) :=
    div_nonneg hfactor (Real.log_pos (by norm_num only)).le
  calc
    _ ≤ _ := hcount.trans (Finset.sum_le_sum hsingle)
    _ = (∑ i ∈ I, w (i.val + 1)) * _ := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hI hnonneg

/-- The largest integral product cutoff within the ledger and budget. -/
private noncomputable def integralProductCutoff (q J : ℕ) (Y : ℝ) : ℕ := by
  classical exact Nat.findGreatest (fun t ↦ cappedProductCost q J t ≤ Y) (q * J)

/-- Zero has no cost, so the largest integral cutoff satisfies the budget. -/
private theorem integral_product_cutoff_le {q J : ℕ} {Y : ℝ} (hY : 0 ≤ Y) :
    cappedProductCost q J (integralProductCutoff q J Y) ≤ Y := by
  classical
  unfold integralProductCutoff
  apply Nat.findGreatest_spec (P := fun t ↦ cappedProductCost q J t ≤ Y) (Nat.zero_le (q * J))
  have hz : cappedProductCost q J 0 = 0 := by
    unfold cappedProductCost conductorProductCost
    exact
      Finset.sum_eq_zero
        (fun _ _ ↦ by
          simp only [zero_div, Nat.floor_zero, min_zero, Nat.cast_zero, mul_zero, zero_mul])
  simpa only [Nat.cast_zero, hz] using hY

/-- Use the larger of the exponent-based cutoff and the greatest cutoff
whose totient-weighted linear-height cost fits the target power. -/
noncomputable def divisorProductCutoff (q J : ℕ) (σ e E : ℝ) : ℝ :=
  let X := (q : ℝ) * J
  max (X ^ e) (integralProductCutoff q J (X ^ E * (5 / productHeightFactor σ)) : ℝ)

/-- At exponent E, both the exponent-based and adaptive product cutoffs
admit a common zero count bound. Their union is the larger of the two. -/
private theorem smooth_linear_product :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {q J : ℕ} {σ τ e E : ℝ},
          0 < q →
            2 ≤ J →
            17 / 30 ≤ τ →
            τ ≤ 1 →
            e ≤ 1 →
            e + 1 / 100000000 ≤ E →
            (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                      (fun o ↦ o.1.val + 1 ∣ q)).filter
                  (fun o ↦
                    occurrenceProduct o ≤ divisorProductCutoff q J τ e E ∧
                      τ ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re)).card ≤
              K * ((q : ℝ) * J) ^ E := by
  let ε : ℝ := 1 / 200000000
  obtain ⟨C, hC, hτ⟩ :=
    NumberTheory.Heilbronn.exists_uniform_maxDivisorCount_rpow_bound
      (show 0 < ε by norm_num only [ε])
  let K := max (C * (4 / ε) * (5 / Real.log (30 / 29))) (5 / Real.log (30 / 29))
  have hnorm : 0 < (5 / Real.log (30 / 29) : ℝ) := by positivity
  refine ⟨K, hnorm.trans_le (le_max_right _ _), ?_⟩
  intro q J σ τ e E hq hJ hlo hhi he hE
  let X := (q : ℝ) * J
  have hX : 1 ≤ X :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hq)
      (Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans hJ))
  have hX₀ := zero_lt_one.trans_le hX
  have hlog : 0 < Real.log (19 * X) :=
    Real.log_pos
      ((by norm_num only : (1 : ℝ) < 19).trans_le (le_mul_of_one_le_right (by norm_num only) hX))
  have hqX : (q : ℝ) ≤ X :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans hJ))
  have hτ' : (q.divisors.card : ℝ) ≤ C * X ^ ε := by
    apply
      (Nat.cast_le.mpr (NumberTheory.Heilbronn.divisors_card_le_maxDivisorCount (le_refl q))).trans
    exact
      (hτ q).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hqX (by norm_num only [ε])) hC.le)
  have hlog' : Real.log (19 * X) ≤ (4 / ε) * X ^ ε := by
    have hε : 0 < ε := by norm_num only [ε]
    have hxε := Real.one_le_rpow hX hε.le
    have h19 := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 19)
    have h19₀ := Real.log_nonneg (by norm_num only : (1 : ℝ) ≤ 19)
    have hb := mul_le_mul_of_nonneg_left hxε h19₀
    have hc : Real.log 19 + 1 / ε ≤ 4 / ε := by
      norm_num only [ε]
      linarith only [h19]
    rw [Real.log_mul (by norm_num only) hX₀.ne']
    exact
      (show Real.log 19 + Real.log X ≤ (Real.log 19 + 1 / ε) * X ^ ε by
            nlinarith only [hb, Real.log_le_rpow_div hX₀.le hε,
              show X ^ ε / ε = (1 / ε) * X ^ ε by ring]).trans
        (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hX₀.le _))
  let k := productHeightFactor τ
  have hk : 0 < k := by
    unfold k productHeightFactor
    split_ifs <;> norm_num only
  have hk₅ : k ≤ 5 := by
    unfold k productHeightFactor
    split_ifs <;> norm_num only
  have hlog₀ : 0 < Real.log (30 / 29) := Real.log_pos (by norm_num only)
  let B : ℝ := integralProductCutoff q J (X ^ E * (5 / k))
  have hB : cappedProductCost q J B ≤ X ^ E * (5 / k) :=
    integral_product_cutoff_le
      (mul_nonneg (Real.rpow_nonneg hX₀.le _) (div_nonneg (by norm_num only) hk.le))
  have hkn : 0 ≤ k / Real.log (30 / 29) := div_nonneg hk.le hlog₀.le
  have hXe : X ^ e ≤ X := (Real.rpow_le_rpow_of_exponent_le hX he).trans_eq (Real.rpow_one _)
  have hcutoff : divisorProductCutoff q J τ e E = max (X ^ e) B := rfl
  rw [hcutoff]
  by_cases hcut : B ≤ X ^ e
  · rw [max_eq_left hcut]
    refine (smooth_product_count hq hJ hlo hhi).trans ?_
    have hcost : divisorProductLoss q X ≤ (C * (4 / ε)) * (X ^ ε * X ^ ε) := by
      unfold divisorProductLoss
      exact
        (mul_le_mul ((divisor_totient_fraction_le q).trans hτ') hlog' hlog.le
              (by positivity)).trans_eq
          (by ring)
    calc
      _ ≤ cappedProductCost q J (X ^ e) * (5 / Real.log (30 / 29)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk₅ hlog₀.le)
          (Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (product_log_nonneg _))
      _ ≤ divisorProductLoss q X * X ^ e * (5 / Real.log (30 / 29)) := by
        exact
          mul_le_mul_of_nonneg_right (capped_product_cost_le (Real.rpow_nonneg hX₀.le _) hXe hX)
            hnorm.le
      _ ≤ (C * (4 / ε) * (5 / Real.log (30 / 29))) * X ^ (e + 1 / 100000000) := by
        have hp : X ^ ε * X ^ ε * X ^ e = X ^ (e + 1 / 100000000) := by
          rw [← Real.rpow_add hX₀, ← Real.rpow_add hX₀]
          congr 1
          dsimp only [ε]
          ring
        rw [← hp]
        exact
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost (Real.rpow_nonneg hX₀.le _))
                hnorm.le).trans_eq
            (by ring)
      _ ≤ _ :=
        mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hX hE)
          (Real.rpow_nonneg hX₀.le _) (hnorm.le.trans (le_max_right _ _))
  · rw [max_eq_right (le_of_not_ge hcut)]
    refine (smooth_product_count hq hJ hlo hhi).trans ?_
    calc
      _ ≤ (X ^ E * (5 / k)) * (k / Real.log (30 / 29)) := mul_le_mul_of_nonneg_right hB hkn
      _ = X ^ E * (5 / Real.log (30 / 29)) := by
        rw [mul_assoc, ← mul_div_assoc, div_mul_cancel₀ _ hk.ne']
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hX₀.le _)

/-- Allow either the target budget itself or the aggregate budget from the
previous uniform per-conductor estimate. -/
private noncomputable def powerHeightBudget (q J : ℕ) (E : ℝ) : ℝ :=
  let X := (q : ℝ) * J
  max (X ^ E) (q.divisors.card * (X ^ E / (q : ℝ) ^ (1 / 100000000 : ℝ)))

/-- Conductors of actual occurrences satisfying the cell's real-part and height constraints. -/
noncomputable def heightPacketConductors (q J : ℕ) (σ τ : ℝ) (height : ℕ → ℕ) : Finset ℕ := by
  classical
    exact
    ((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
          (fun o ↦
            o.1.val + 1 ∣ q ∧
              |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ height (o.1.val + 1) ∧
              τ ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re)).image
      (fun o ↦ o.1.val + 1)

/-- The cumulative power cost through D, over the conductors represented in a cell. -/
private noncomputable def powerHeightPrefix (A : Finset ℕ) (a : ℝ) (D : ℕ) : ℝ :=
  ∑ d ∈ A.filter (· ≤ D), (d : ℝ) ^ a

/-- Choose the largest conductor cutoff whose cumulative cost fits the available budget. -/
noncomputable def powerHeightCutoff (q J : ℕ) (A : Finset ℕ) (a E : ℝ) : ℕ := by
  classical exact Nat.findGreatest (fun D ↦ powerHeightPrefix A a D ≤ powerHeightBudget q J E) q

/-- The chosen cutoff fits the budget when every represented conductor is positive. -/
private theorem power_height_cutoff_le (q J : ℕ) (A : Finset ℕ) (a E : ℝ) (hA : 0 ∉ A) :
    powerHeightPrefix A a (powerHeightCutoff q J A a E) ≤ powerHeightBudget q J E := by
  classical
  unfold powerHeightCutoff
  apply
    Nat.findGreatest_spec (P := fun D ↦ powerHeightPrefix A a D ≤ powerHeightBudget q J E)
      (Nat.zero_le q)
  have hempty : A.filter (· ≤ 0) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun d hd ↦
      hA (Nat.eq_zero_of_le_zero (Finset.mem_filter.mp hd).2 ▸ (Finset.mem_filter.mp hd).1)
  rw [powerHeightPrefix, hempty, Finset.sum_empty]
  exact (Real.rpow_nonneg (by positivity) E).trans (le_max_left _ _)

/-- Removing conductors from the charged set can only increase the cutoff. This compares
the represented-conductor budget with the budget over all divisors. -/
theorem power_height_cutoff_mono {q J : ℕ} {A B : Finset ℕ} {a E : ℝ} (hAB : A ⊆ B) (hB : 0 ∉ B) :
    powerHeightCutoff q J B a E ≤ powerHeightCutoff q J A a E := by
  classical
  let D := powerHeightCutoff q J B a E
  have hD : D ≤ q := Nat.findGreatest_le _
  have hsub : A.filter (· ≤ D) ⊆ B.filter (· ≤ D) := Finset.filter_subset_filter _ hAB
  have hcost : powerHeightPrefix A a D ≤ powerHeightPrefix B a D :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg d) _)
  exact
    Nat.le_findGreatest (P := fun d ↦ powerHeightPrefix A a d ≤ powerHeightBudget q J E) hD
      (hcost.trans (power_height_cutoff_le q J B a E hB))

/-- The cell charges a subset of the divisors, so its cutoff includes the entire cutoff
computed using all divisors. -/
theorem divisor_cutoff_le_height_packet {q J : ℕ} (hq : 0 < q) (σ τ a E : ℝ) (height : ℕ → ℕ) :
    powerHeightCutoff q J q.divisors a E ≤
      powerHeightCutoff q J (heightPacketConductors q J σ τ height) a E := by
  classical
  apply power_height_cutoff_mono
  · intro d hd
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp ho).2.1, hq.ne'⟩
  · exact fun h ↦ (Nat.pos_of_mem_divisors h).false

/-- Count low-height zeros at divisor conductors within the represented-conductor budget. -/
noncomputable abbrev heightPrefixRegion {q : ℕ} (J : ℕ) (σ τ a E : ℝ) (height : ℕ → ℕ)
    (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) : Prop :=
  let d := o.1.val + 1
  |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ height d ∧
    d ≤ powerHeightCutoff q J (heightPacketConductors q J σ τ height) a E ∧
    τ ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re

/-- Include the clipped ledger threshold, the mesh from 0.570 to 0.950, and the exact point 2/3. -/
noncomputable def leftHeightThreshold (σ : ℝ) (k : Fin 383) : ℝ :=
  if k.val = 0 then min σ (19 / 20) else if k.val = 382 then 2 / 3 else (569 + (k.val : ℝ)) / 1000

/-- Every mesh threshold lies in the interval supported by the narrow Jensen window. -/
private theorem leftHeightThreshold_mem {σ : ℝ} (hσ : 17 / 30 ≤ σ) (k : Fin 383) :
    leftHeightThreshold σ k ∈ Set.Icc (17 / 30 : ℝ) (19 / 20) := by
  by_cases hk : k.val = 0
  · rw [leftHeightThreshold, ite_eq_left hk]
    exact ⟨le_min hσ (by norm_num only), min_le_right _ _⟩
  by_cases he : k.val = 382
  · rw [leftHeightThreshold, ite_eq_right hk, ite_eq_left he]
    exact ⟨by norm_num only, by norm_num only⟩
  rw [leftHeightThreshold, ite_eq_right hk, ite_eq_right he]
  have hlo : (1 : ℝ) ≤ k.val := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hlt : k.val < 382 := lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) he
  have hhi : (k.val : ℝ) ≤ 381 := by exact_mod_cast Nat.le_of_lt_succ hlt
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- The integral height supported at conductor d for a given conductor power δ. -/
noncomputable def narrowPowerHeight (δ : ℝ) (d : ℕ) : ℕ :=
  ⌊(d : ℝ) ^ δ - 1 / 5⌋₊

/-- The cell at one mesh threshold, charged at its own conductor exponent. -/
noncomputable abbrev narrowHeightCell {q : ℕ} (J : ℕ) (σ E δ : ℝ) (k : Fin 383) :=
  let τ := leftHeightThreshold σ k
  heightPrefixRegion (q := q) J σ τ (DirichletLFunction.LogFreeDensity.leftPowerExponent δ τ) E
    (narrowPowerHeight δ)

/-- Sample conductor powers from 1/1000 through 8/1000 to trade height for conductor cost. -/
noncomputable def narrowHeightPower (m : Fin 8) : ℝ :=
  ((m.val : ℝ) + 1) / 1000

/-- Every sampled power is positive and at most one, as required by the raw count. -/
private theorem narrowHeightPower_bounds (m : Fin 8) : narrowHeightPower m ∈ Set.Ioc (0 : ℝ) 1 := by
  have hlo := Nat.cast_nonneg (α := ℝ) m.val
  have hhi : (m.val : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ m.isLt
  unfold narrowHeightPower
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- A zero qualifies when some pair of real-part threshold and height power places it within
that cell's conductor budget. -/
noncomputable abbrev powerHeightDensityRegion {q : ℕ} (J : ℕ) (σ E : ℝ)
    (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) : Prop :=
  ∃ i : Fin 8 × Fin 383, narrowHeightCell J σ E (narrowHeightPower i.1) i.2 o

/-- Height radius for the higher strip, including the larger power
rectangle available in its shorter lower interval. -/
private noncomputable def initialDivisorRadius (σ : ℝ) (d : ℕ) : ℝ :=
  max (DirichletLFunction.LogFreeDensity.initialPacketHeight d)
    (if σ ≤ 117 / 200 then (d : ℝ) ^ (1 / 2000 : ℝ) else 0)

/-- Integral height for the higher-strip rectangles supported at threshold σ. -/
noncomputable def initialDivisorHeight (σ : ℝ) (d : ℕ) : ℕ :=
  ⌊initialDivisorRadius σ d - 1 / 4⌋₊

/-- Real threshold for the higher-strip count, clipped to the interval
where the estimate is available. -/
noncomputable def initialHeightThreshold (σ : ℝ) : ℝ :=
  max (73 / 125) (min σ (59 / 100))

/-- Exponent for the log-or-power rectangles at the clipped threshold. -/
noncomputable def initialHeightExponent (σ : ℝ) : ℝ :=
  2401 / 1000 * (1 - initialHeightThreshold σ) - 1 / 2000

/-- Count the low-height zeros whose real parts reach the higher strip,
even when the ledger starts to its left. -/
noncomputable abbrev initialHeightDensityRegion {q : ℕ} (J : ℕ) (σ E : ℝ) :=
  heightPrefixRegion (q := q) J σ (initialHeightThreshold σ) (initialHeightExponent σ) E
    (initialDivisorHeight σ)

/-- Sum the individually admissible height packets over the divisors of q. -/
private theorem smooth_height_prefix (height : ℝ → ℕ → ℕ) (τ a : ℝ → ℝ) (lo : ℝ) {C : ℝ}
    (hC : 1 ≤ C)
    (hc :
      ∀ (q : ℕ) (i : Fin q) (σ : ℝ),
        lo ≤ σ →
          DirichletLFunction.LogFreeDensity.primitiveHeightZeros q i (τ σ) (height σ (i.val + 1)) ≤
            C * ((i.val + 1 : ℕ) : ℝ) ^ a σ) :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {q J : ℕ} {σ E : ℝ},
          0 < q →
            2 ≤ J →
            lo ≤ σ →
            (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                      (fun o ↦ o.1.val + 1 ∣ q)).filter
                  (heightPrefixRegion J σ (τ σ) (a σ) E (height σ))).card ≤
              K * ((q : ℝ) * J) ^ E := by
  classical
  let ε : ℝ := 1 / 100000000
  have hε : 0 < ε := by norm_num only [ε]
  obtain ⟨D, hD, hd⟩ := NumberTheory.Heilbronn.exists_uniform_maxDivisorCount_rpow_bound hε
  refine
    ⟨C * max 1 D, mul_pos (zero_lt_one.trans_le hC) (zero_lt_one.trans_le (le_max_left _ _)), ?_⟩
  intro q J σ E hq hJ hσ
  let X := (q : ℝ) * J
  let S :=
    ((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
          (fun o ↦ o.1.val + 1 ∣ q)).filter
      (heightPrefixRegion J σ (τ σ) (a σ) E (height σ))
  let I := S.image Sigma.fst
  let T (i : Fin q) := height σ (i.val + 1)
  have hS : S ⊆ DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hq₀ : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hX : 0 < X := mul_pos hq₀ (Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le hJ))
  let A := heightPacketConductors q J σ (τ σ) (height σ)
  have hA : 0 ∉ A := by
    intro h
    obtain ⟨o, _, ho⟩ := Finset.mem_image.mp h
    exact Nat.succ_ne_zero o.1.val ho
  have hI :
    (∑ i ∈ I, ((i.val + 1 : ℕ) : ℝ) ^ a σ) ≤
      powerHeightPrefix A (a σ) (powerHeightCutoff q J A (a σ) E) := by
    have hi : Set.InjOn (fun i : Fin q ↦ i.val + 1) I := fun _ _ _ _ h ↦
      Fin.ext (Nat.add_right_cancel h)
    have hs : I.image (fun i ↦ i.val + 1) ⊆ A.filter (· ≤ powerHeightCutoff q J A (a σ) E) := by
      intro d hm
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨ho', him, hle, hre⟩ := Finset.mem_filter.mp ho
      obtain ⟨hoLedger, hdvd⟩ := Finset.mem_filter.mp ho'
      exact
        Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨o, Finset.mem_filter.mpr ⟨hoLedger, hdvd, him, hre⟩, rfl⟩, hle⟩
    rw [← Finset.sum_image hi (f := fun d : ℕ ↦ (d : ℝ) ^ a σ)]
    exact
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun d _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg d) _)
  have hbudget : powerHeightBudget q J E ≤ max 1 D * X ^ E := by
    unfold powerHeightBudget
    apply max_le (le_mul_of_one_le_left (Real.rpow_nonneg hX.le _) (le_max_left _ _))
    have hcard : (q.divisors.card : ℝ) ≤ D * (q : ℝ) ^ ε :=
      (Nat.cast_le.mpr (NumberTheory.Heilbronn.divisors_card_le_maxDivisorCount (le_refl q))).trans
        (hd q)
    have hεq : 0 < (q : ℝ) ^ ε := Real.rpow_pos_of_pos hq₀ _
    calc
      _ ≤ (D * (q : ℝ) ^ ε) * (X ^ E / (q : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_right hcard (div_nonneg (Real.rpow_nonneg hX.le _) hεq.le)
      _ = D * X ^ E := by rw [mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hεq.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hX.le _)
  have hcount :=
    DirichletLFunction.LogFreeDensity.packet_card_le_rectangles (σ := τ σ) T S hS
      (fun _ ho ↦ (Finset.mem_filter.mp ho).2.2.2) (fun _ ho ↦ (Finset.mem_filter.mp ho).2.1)
  have hsingle (i : Fin q) (_hi : i ∈ I) :
    DirichletLFunction.LogFreeDensity.primitiveHeightZeros q i (τ σ) (T i) ≤
      C * ((i.val + 1 : ℕ) : ℝ) ^ a σ :=
    hc q i σ hσ
  calc
    _ ≤ _ := hcount.trans (Finset.sum_le_sum hsingle)
    _ = C * (∑ i ∈ I, ((i.val + 1 : ℕ) : ℝ) ^ a σ) := by rw [Finset.mul_sum]
    _ ≤ C * powerHeightBudget q J E :=
      mul_le_mul_of_nonneg_left (hI.trans (power_height_cutoff_le q J A (a σ) E hA))
        (zero_le_one.trans hC)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hbudget (zero_le_one.trans hC)).trans_eq (by rw [mul_assoc])

/-- Apply the left-strip estimate at one threshold of the mesh. -/
private theorem smooth_power_height_cell {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (k : Fin 383) :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {q J : ℕ} {σ E : ℝ},
          0 < q →
            2 ≤ J →
            17 / 30 ≤ σ →
            (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                      (fun o ↦ o.1.val + 1 ∣ q)).filter
                  (narrowHeightCell J σ E δ k)).card ≤
              K * ((q : ℝ) * J) ^ E := by
  obtain ⟨C, hC, hc⟩ := DirichletLFunction.LogFreeDensity.primitive_left_height_raw hδ hδ₁
  apply
    smooth_height_prefix (fun _ ↦ narrowPowerHeight δ) (fun σ ↦ leftHeightThreshold σ k)
      (fun σ ↦ DirichletLFunction.LogFreeDensity.leftPowerExponent δ (leftHeightThreshold σ k))
      (17 / 30) hC
  intro q i σ hσ
  have hmem := leftHeightThreshold_mem hσ k
  have hpow := Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.succ_pos i.val)) hδ.le
  have ht : (narrowPowerHeight δ (i.val + 1) : ℝ) + 1 / 5 ≤ ((i.val + 1 : ℕ) : ℝ) ^ δ :=
    (le_sub_iff_add_le).mp (Nat.floor_le (by linarith only [hpow]))
  exact hc q i _ _ hmem.1 hmem.2 (Nat.cast_nonneg _) ht

/-- Sum the cell estimates to bound the union, counting overlapping zeros at most once
in the region being bounded. -/
private theorem smooth_power_height_region :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {q J : ℕ} {σ E : ℝ},
          0 < q →
            2 ≤ J →
            17 / 30 ≤ σ →
            (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                      (fun o ↦ o.1.val + 1 ∣ q)).filter
                  (powerHeightDensityRegion J σ E)).card ≤
              K * ((q : ℝ) * J) ^ E := by
  classical
  have hc (i : Fin 8 × Fin 383) :=
    smooth_power_height_cell (narrowHeightPower_bounds i.1).1 (narrowHeightPower_bounds i.1).2 i.2
  choose K hK using hc
  refine ⟨∑ k, K k, Finset.sum_pos (fun k _ ↦ (hK k).1) ⟨(0, 0), Finset.mem_univ _⟩, ?_⟩
  intro q J σ E hq hJ hσ
  let S :=
    (DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter (fun o ↦ o.1.val + 1 ∣ q)
  let U (i : Fin 8 × Fin 383) := S.filter (narrowHeightCell J σ E (narrowHeightPower i.1) i.2)
  have hsub : S.filter (powerHeightDensityRegion J σ E) ⊆ Finset.univ.biUnion U := by
    intro o ho
    obtain ⟨hoS, k, hk⟩ := Finset.mem_filter.mp ho
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hoS, hk⟩⟩
  have hcard :
    ((S.filter (powerHeightDensityRegion J σ E)).card : ℝ) ≤
      ∑ i : Fin 8 × Fin 383, ((U i).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [Finset.sum_mul]
  exact hcard.trans (Finset.sum_le_sum (fun k _ ↦ (hK k).2 hq hJ hσ))

/-- Apply the higher-strip log-or-power estimate with its smaller exponent. -/
private theorem smooth_initial_height_region :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {q J : ℕ} {σ E : ℝ},
          0 < q →
            2 ≤ J →
            17 / 30 ≤ σ →
            (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                      (fun o ↦ o.1.val + 1 ∣ q)).filter
                  (initialHeightDensityRegion J σ E)).card ≤
              K * ((q : ℝ) * J) ^ E := by
  obtain ⟨C, hC, hc⟩ := DirichletLFunction.LogFreeDensity.primitive_packet_height_bound
  obtain ⟨A, _, ha⟩ := DirichletLFunction.LogFreeDensity.primitive_lower_power_height_bound
  apply
    smooth_height_prefix initialDivisorHeight initialHeightThreshold initialHeightExponent (17 / 30)
      (hC.trans (le_max_left C A))
  intro q i σ _
  let d := i.val + 1
  let t := initialDivisorHeight σ d
  have hbase : 1 ≤ DirichletLFunction.LogFreeDensity.initialPacketHeight d := by
    unfold DirichletLFunction.LogFreeDensity.initialPacketHeight
    exact
      (Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.succ_pos i.val)) (by norm_num only)).trans
        (le_max_right _ _)
  have hr : 1 ≤ initialDivisorRadius σ d := hbase.trans (le_max_left _ _)
  have ht : (t : ℝ) + 1 / 4 ≤ initialDivisorRadius σ d :=
    (le_sub_iff_add_le).mp (Nat.floor_le (by linarith only [hr]))
  have hlo : (73 / 125 : ℝ) ≤ initialHeightThreshold σ := le_max_left _ _
  have hhi : initialHeightThreshold σ ≤ 59 / 100 := max_le (by norm_num only) (min_le_right _ _)
  have hfac : 0 ≤ (d : ℝ) ^ initialHeightExponent σ := Real.rpow_nonneg (Nat.cast_nonneg d) _
  by_cases hσ' : σ ≤ 117 / 200
  · unfold initialDivisorRadius at ht
    rw [ite_eq_left hσ'] at ht
    have hτ : initialHeightThreshold σ ≤ 117 / 200 :=
      max_le (by norm_num only) ((min_le_left _ _).trans hσ')
    rcases le_max_iff.mp ht with h | h
    · exact
        (hc q i _ t hlo hhi (Nat.cast_nonneg _) h).trans
          (mul_le_mul_of_nonneg_right (le_max_left C A) hfac)
    · exact
        (ha q i _ t hlo hτ (Nat.cast_nonneg _) h).trans
          (mul_le_mul_of_nonneg_right (le_max_right C A) hfac)
  · unfold initialDivisorRadius at ht
    rw [ite_eq_right hσ', max_eq_left (zero_le_one.trans hbase)] at ht
    exact
      (hc q i _ t hlo hhi (Nat.cast_nonneg _) ht).trans
        (mul_le_mul_of_nonneg_right (le_max_left C A) hfac)

/-- Use the product budget at the ledger threshold and at each stronger Jensen strip. -/
noncomputable abbrev productDensityRegion {q : ℕ} (J : ℕ) (σ e E : ℝ)
    (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) : Prop :=
  occurrenceProduct o ≤ divisorProductCutoff q J σ e E ∨
    (occurrenceProduct o ≤ divisorProductCutoff q J (73 / 125) e E ∧
      73 / 125 ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re) ∨
    (occurrenceProduct o ≤ divisorProductCutoff q J (16 / 25) e E ∧
      16 / 25 ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re) ∨
    (occurrenceProduct o ≤ divisorProductCutoff q J (19 / 20) e E ∧
      19 / 20 ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re)

/-- Combine the family rectangle and the divisor-supported regions. -/
noncomputable abbrev smallDensityRegion {q : ℕ} (J : ℕ) (σ a e E : ℝ)
    (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) : Prop :=
  let D := densitySmallCutoff a q J
  (o.1.val + 1 ≤ D ∧ |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ D) ∨
    productDensityRegion J σ e E o ∨
    (powerHeightDensityRegion J σ E o ∨ initialHeightDensityRegion J σ E o)

/-- Bound the union of the family rectangle, product region and both low-height
regions at an exponent that pays for their counts. -/
private theorem smooth_small_region {a : ℝ} (ha : 0 ≤ a) :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {q J : ℕ} {σ e E : ℝ},
          0 < q →
            2 ≤ J →
            17 / 30 ≤ σ →
            σ ≤ 1 →
            e ≤ 1 →
            a * (1 - σ) ≤ E →
            e + 1 / 100000000 ≤ E →
            (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                      (fun o ↦ o.1.val + 1 ∣ q)).filter
                  (smallDensityRegion J σ a e E)).card ≤
              K * ((q : ℝ) * J) ^ E := by
  classical
  obtain ⟨K, hK, hs⟩ := smooth_small_packet ha
  obtain ⟨L, hL, hl⟩ := smooth_linear_product
  obtain ⟨M, hM, hm⟩ := smooth_power_height_region
  obtain ⟨N, hN, hn⟩ := smooth_initial_height_region
  refine
    ⟨K + (L + L + L + L) + (M + N),
      add_pos (add_pos hK (add_pos (add_pos (add_pos hL hL) hL) hL)) (add_pos hM hN), ?_⟩
  intro q J σ e E hq hJ hlo hhi he hE₁ hE₂
  let S :=
    (DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter (fun o ↦ o.1.val + 1 ∣ q)
  let D := densitySmallCutoff a q J
  let P (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) :=
    o.1.val + 1 ≤ D ∧ |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ D
  let Q := productDensityRegion (q := q) J σ e E
  have hx : 1 ≤ (q : ℝ) * J :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hq)
      (Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans hJ))
  let R (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) :=
    powerHeightDensityRegion J σ E o ∨ initialHeightDensityRegion J σ E o
  have hsub : S.filter (smallDensityRegion J σ a e E) ⊆ (S.filter P ∪ S.filter Q) ∪ S.filter R := by
    intro o ho
    obtain ⟨hoS, h⟩ := Finset.mem_filter.mp ho
    obtain hp | hq | hr := h
    · exact
        Finset.mem_union.mpr
          (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hoS, hp⟩))))
    · exact
        Finset.mem_union.mpr
          (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hoS, hq⟩))))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hoS, hr⟩))
  have hP : ((S.filter P).card : ℝ) ≤ K * ((q : ℝ) * J) ^ E :=
    (hs (σ := σ) hq hJ (by linarith only [hlo]) hhi).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hE₁) hK.le)
  have hQ : ((S.filter Q).card : ℝ) ≤ (L + L + L + L) * ((q : ℝ) * J) ^ E := by
    let Q₁ (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) :=
      occurrenceProduct o ≤ divisorProductCutoff q J σ e E ∧
        σ ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re
    let Q₂ (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) :=
      occurrenceProduct o ≤ divisorProductCutoff q J (73 / 125) e E ∧
        73 / 125 ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re
    let Q₃ (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) :=
      occurrenceProduct o ≤ divisorProductCutoff q J (16 / 25) e E ∧
        16 / 25 ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re
    let Q₄ (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) :=
      occurrenceProduct o ≤ divisorProductCutoff q J (19 / 20) e E ∧
        19 / 20 ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re
    let U := S.filter Q₁ ∪ S.filter Q₂
    let V := S.filter Q₃ ∪ S.filter Q₄
    have hsubQ : S.filter Q ⊆ U ∪ V := by
      intro o ho
      obtain ⟨hoS, h₁ | h₂ | h₃ | h₄⟩ := Finset.mem_filter.mp ho
      · have hr :=
          DirichletLFunction.LogFreeDensity.occurrence_re_ge hhi (Finset.mem_filter.mp hoS).1
        exact
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hoS, h₁, hr⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hoS, h₂⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hoS, h₃⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hoS, h₄⟩))
    have h₁ : ((S.filter Q₁).card : ℝ) ≤ L * ((q : ℝ) * J) ^ E := hl hq hJ hlo hhi he hE₂
    have h₂ : ((S.filter Q₂).card : ℝ) ≤ L * ((q : ℝ) * J) ^ E :=
      hl hq hJ (by norm_num only) (by norm_num only) he hE₂
    have h₃ : ((S.filter Q₃).card : ℝ) ≤ L * ((q : ℝ) * J) ^ E :=
      hl hq hJ (by norm_num only) (by norm_num only) he hE₂
    have h₄ : ((S.filter Q₄).card : ℝ) ≤ L * ((q : ℝ) * J) ^ E :=
      hl hq hJ (by norm_num only) (by norm_num only) he hE₂
    have hsum {A B : Finset (DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q)} :
      ((A ∪ B).card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by exact_mod_cast Finset.card_union_le A B
    have hU : (U.card : ℝ) ≤ 2 * (L * ((q : ℝ) * J) ^ E) := by
      exact (hsum.trans (add_le_add h₁ h₂)).trans_eq (two_mul _).symm
    have hV : (V.card : ℝ) ≤ 2 * (L * ((q : ℝ) * J) ^ E) := by
      exact (hsum.trans (add_le_add h₃ h₄)).trans_eq (two_mul _).symm
    exact
      ((Nat.cast_le.mpr (Finset.card_le_card hsubQ)).trans (hsum.trans (add_le_add hU hV))).trans_eq
        (by ring)
  have hR : ((S.filter R).card : ℝ) ≤ (M + N) * ((q : ℝ) * J) ^ E := by
    have hM' : ((S.filter (powerHeightDensityRegion J σ E)).card : ℝ) ≤ M * ((q : ℝ) * J) ^ E :=
      hm hq hJ hlo
    have hN' := hn (E := E) hq hJ hlo
    have heq :
      S.filter R =
        S.filter (powerHeightDensityRegion J σ E) ∪
          S.filter (initialHeightDensityRegion J σ E) := by
      ext o
      simp only [R, Finset.mem_filter, Finset.mem_union, and_or_left]
    rw [heq, add_mul]
    have hcard :=
      (Nat.cast_le (α := ℝ)).mpr
        (Finset.card_union_le (S.filter (powerHeightDensityRegion J σ E))
          (S.filter (initialHeightDensityRegion J σ E)))
    rw [Nat.cast_add] at hcard
    exact hcard.trans (add_le_add hM' hN')
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hpair := Finset.card_union_le (S.filter P) (S.filter Q)
  have htotal := hcard.trans (Nat.add_le_add_right hpair _)
  rw [add_mul, add_mul (a := K)]
  apply (Nat.cast_le.mpr htotal).trans
  rw [Nat.cast_add, Nat.cast_add]
  exact add_le_add (add_le_add hP hQ) hR

/-- The upper-strip density input beyond a fixed logarithmic width.
The input omits the family rectangle, divisor-supported regions and the fixed band. -/
abbrev SmoothUpperDensityBeyond (M C : ℝ) (H q : ℕ) : Prop :=
  ∀ J : ℕ,
    2 ≤ J →
      J ≤ H →
      ∀ σ : ℝ,
        4 / 5 < σ →
          σ < 1 →
          M < (1 - σ) * Real.log (((q + 1 : ℕ) : ℝ) * J) →
          ((((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                      (fun o ↦ o.1.val + 1 ∣ q)).filter
                  (fun o ↦
                    ¬smallDensityRegion J σ (21 / 10) ((21 / 10) * (1 - σ) - 1 / 100000000)
                        ((21 / 10) * (1 - σ)) o)).card :
              ℝ) ≤
            C * ((q : ℝ) * J) ^ ((21 / 10) * (1 - σ))

/-- For any fixed width, the unconditional family density estimate bounds
the number of zeros in the logarithmic band by an absolute constant. Add
the remaining upper-strip estimate to cover every required rectangle. -/
theorem smooth_upper_of_beyond (M : ℝ) :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {C : ℝ} {H q : ℕ},
          0 < q →
            SmoothUpperDensityBeyond M C H q → SmoothUpperRectangleUpTo (max C K + K) H q := by
  classical
  obtain ⟨A, B, hA, hB, hfamily⟩ := DirichletLFunction.LogFreeDensity.exists_familyDensity
  obtain ⟨L, hL, hsmall⟩ := smooth_small_region (by norm_num only : (0 : ℝ) ≤ 21 / 10)
  let K := B * Real.exp (A * M) + L
  have hnear : 0 < B * Real.exp (A * M) := mul_pos hB (Real.exp_pos _)
  have hK : 0 < K := add_pos hnear hL
  refine ⟨K, hK, ?_⟩
  intro C H q hq hrem J hJ hH σ hσ₀ hσ₁ _
  let e := 21 / 10 * (1 - σ)
  let Q := (q : ℝ) * J
  let T := ((q + 1 : ℕ) : ℝ) * J
  have hQ : 1 ≤ Q :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hq)
      (Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans hJ))
  have he : 0 ≤ e := by
    dsimp only [e]; linarith only [hσ₁]
  have hpow : 1 ≤ Q ^ e := Real.one_le_rpow hQ he
  by_cases hband : (1 - σ) * Real.log T ≤ M
  · have hδ : 0 ≤ A * (1 - σ) := mul_nonneg hA.le (sub_nonneg.mpr hσ₁.le)
    have hT : 0 < T := by
      dsimp only [T]; positivity
    have hf :=
      DirichletLFunction.LogFreeDensity.familyNat_rpow_le q J σ B (A * (1 - σ)) hσ₁.le hB.le hδ hJ
        (fun N hN ↦ hfamily N hN σ (by linarith only [hσ₀]) hσ₁.le)
    have hf' : DirichletLFunction.LogFreeDensity.familyNatZeros q σ J ≤ B * T ^ (A * (1 - σ)) := by
      dsimp only [T]
      rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← mul_assoc]
      exact hf
    have hcount :=
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)) :
        (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                (fun o ↦ o.1.val + 1 ∣ q)).card :
            ℝ) ≤
          ((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).card : ℝ))
    rw [← DirichletLFunction.LogFreeDensity.familyNat_ledger_card q σ J] at hcount
    have hTpow : T ^ (A * (1 - σ)) ≤ Real.exp (A * M) := by
      rw [Real.rpow_def_of_pos hT]
      apply Real.exp_le_exp.mpr
      calc
        Real.log T * (A * (1 - σ)) = A * ((1 - σ) * Real.log T) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hband hA.le
    have hle : B * Real.exp (A * M) ≤ max C K + K :=
      ((le_add_of_nonneg_right hL.le).trans (le_max_right C K)).trans (le_add_of_nonneg_right hK.le)
    exact
      ((hcount.trans hf').trans (mul_le_mul_of_nonneg_left hTpow hB.le)).trans
        (hle.trans (le_mul_of_one_le_right (hnear.le.trans hle) hpow))
  · let S :=
      (DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter (fun o ↦ o.1.val + 1 ∣ q)
    let P := smallDensityRegion (q := q) J σ (21 / 10) (e - 1 / 100000000) e
    have hp₀ : 0 ≤ Q ^ e := Real.rpow_nonneg (zero_le_one.trans hQ) e
    have hgood : ((S.filter P).card : ℝ) ≤ L * Q ^ e :=
      hsmall (σ := σ) (e := e - 1 / 100000000) (E := e) hq hJ (by linarith only [hσ₀]) hσ₁.le
        (by
          dsimp only [e]; linarith only [hσ₀])
        le_rfl (by linarith only)
    have hbad : ((S.filter (fun o ↦ ¬P o)).card : ℝ) ≤ C * Q ^ e :=
      hrem J hJ hH σ hσ₀ hσ₁ (lt_of_not_ge hband)
    have hsum := congrArg (fun n : ℕ ↦ (n : ℝ)) (Finset.card_filter_add_card_filter_not (s := S) P)
    rw [Nat.cast_add] at hsum
    change (S.card : ℝ) ≤ (max C K + K) * Q ^ e
    rw [← hsum, add_mul, add_comm (max C K * Q ^ e)]
    exact
      add_le_add (hgood.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hnear.le) hp₀))
        (hbad.trans (mul_le_mul_of_nonneg_right (le_max_left C K) hp₀))

/-- Lower-strip density input outside the proved power-height region and
the family rectangle, product region and individual power-height packets. In the known common-height
range no lower-strip input is required. -/
abbrev SmoothLowerDensityBeyond (C : ℝ) (H q : ℕ) : Prop :=
  ∀ J : ℕ,
    2 ≤ J →
      J ≤ H →
      (∀ p ∈ q.primeFactors, p ≤ J) →
      ∀ σ : ℝ,
        5666669 / 10000000 ≤ σ →
          σ ≤ 4 / 5 →
          ¬leftCommonHeight q J σ →
          (((((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                          (fun o ↦ o.1.val + 1 ∣ q)).filter
                      (fun o ↦ ¬leftPacketRegion σ o)).filter
                  (fun o ↦
                    ¬smallDensityRegion J σ (30 / 13) (30 / 13 * (1 - σ))
                        (30 / 13 * (1 - σ) + 1 / 100000000) o)).card :
              ℝ) ≤
            C * ((q : ℝ) * J) ^ (30 / 13 * (1 - σ) + 1 / 100000000)

/-- Recover the previous lower-strip input by adding the proved rectangles and packets.
Restrict its count to the complement of the proved power-height region
before adding the remaining count. -/
theorem smooth_lower_input_of_beyond :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {C : ℝ} {H q : ℕ},
          0 < q → SmoothLowerDensityBeyond C H q → SmoothLowerDensityInput (C + K) H q := by
  classical
  obtain ⟨K, hK, hsmall⟩ := smooth_small_region (by norm_num only : (0 : ℝ) ≤ 30 / 13)
  refine ⟨K, hK, ?_⟩
  intro C H q hq hrem J hJ hH hprime σ hlo hhi hregion
  let X := (q : ℝ) * J
  let e := 30 / 13 * (1 - σ)
  let U :=
    (DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter (fun o ↦ o.1.val + 1 ∣ q)
  let S := U.filter (fun o ↦ ¬leftPacketRegion σ o)
  let P := smallDensityRegion (q := q) J σ (30 / 13) e (e + 1 / 100000000)
  have hsmall' : ((U.filter P).card : ℝ) ≤ K * X ^ (e + 1 / 100000000) :=
    hsmall (σ := σ) (e := e) (E := e + 1 / 100000000) hq hJ (by linarith only [hlo])
      (by linarith only [hhi])
      (by
        dsimp only [e]; linarith only [hlo])
      (le_add_of_nonneg_right (by norm_num only)) le_rfl
  have hsub : S.filter P ⊆ U.filter P := Finset.filter_subset_filter P (Finset.filter_subset _ _)
  have hgood := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hsmall'
  have hbad : ((S.filter (fun o ↦ ¬P o)).card : ℝ) ≤ C * X ^ (e + 1 / 100000000) :=
    hrem J hJ hH hprime σ hlo hhi hregion
  have hsum := congrArg (fun n : ℕ ↦ (n : ℝ)) (Finset.card_filter_add_card_filter_not (s := S) P)
  rw [Nat.cast_add] at hsum
  change (S.card : ℝ) ≤ (C + K) * X ^ (e + 1 / 100000000)
  rw [← hsum, add_mul, add_comm (C * X ^ (e + 1 / 100000000))]
  exact add_le_add hgood hbad

/-- On large primorial divisors, lower and upper density counts bounded by a
common height cap give the full strip below that cap. -/
theorem eventually_smooth_rectangle_upto {v C₁ C₂ : ℝ} (H : ℕ → ℕ) (hv : 0 < v) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ᶠ z : ℕ in Filter.atTop,
          ∀ q : ℕ,
            Real.exp (v * z) ≤ q →
              q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
              z ≤ H z →
              SmoothLowerRectangleUpTo C₁ (H z) q →
              SmoothUpperRectangleUpTo C₂ (H z) q →
              ∀ J : ℕ,
                2 ≤ J →
                  J ≤ H z →
                  ∀ σ : ℝ,
                    5666669 / 10000000 ≤ σ →
                      σ ≤ 1 →
                      (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                              (fun o ↦ o.1.val + 1 ∣ q)).card :
                          ℝ) ≤
                        C * ((q : ℝ) * J) ^ ((2307693 / 1000000) * (1 - σ)) := by
  let F :=
    DirichletLFunction.LogFreeDensity.familyDensityCoeff *
      Real.exp DirichletLFunction.LogFreeDensity.familyDensityExponent
  let C := max (max C₁ C₂) F
  have hC := hC₁.trans ((le_max_left C₁ C₂).trans (le_max_left _ F))
  refine ⟨C, hC, ?_⟩
  filter_upwards [smooth_lower_at_max hv] with z hlow
  intro q hq hd hz h₁ h₂ J hJ hJH σ hlo hhi
  have hT := (by decide : 0 < 2).trans_le hJ
  have hbase :=
    one_le_mul_of_one_le_of_one_le
      ((Real.one_le_exp (mul_nonneg hv.le (Nat.cast_nonneg z))).trans hq)
      (Nat.one_le_cast (α := ℝ).mpr hT)
  have he : 0 ≤ (2307693 / 1000000 : ℝ) * (1 - σ) := by linarith only [hhi]
  have hge := Real.one_le_rpow hbase he
  by_cases hs : σ ≤ 4 / 5
  · exact
      (hlow q J hq hT σ C₁ hs hC₁
            (h₁ (max J z) (hJ.trans (le_max_left _ _)) (max_le hJH hz)
              (fun p hp ↦
                ((NumberTheory.PrimeProducts.dvd_primeProductLE_iff.mp hd).2 p hp).trans
                  (le_max_right _ _))
              σ hlo hs)).trans
        (mul_le_mul_of_nonneg_right ((le_max_left C₁ C₂).trans (le_max_left _ F))
          (zero_le_one.trans hge))
  by_cases hg : (1 - σ) * Real.log (((q + 1 : ℕ) : ℝ) * J) ≤ 1
  · have hh := level_rectangle_near_one hJ (by linarith only [hlo]) hhi hg
    dsimp only at hh
    rw [mul_one] at hh
    exact (hh.trans (le_max_right _ F)).trans (le_mul_of_one_le_right hC hge)
  have hlt : σ < 1 :=
    lt_of_le_of_ne hhi
      (fun h =>
        hg
          (by
            rw [h, sub_self, zero_mul]; norm_num only))
  refine (h₂ J hJ hJH σ (lt_of_not_ge hs) hlt (lt_of_not_ge hg)).trans ?_
  exact
    mul_le_mul ((le_max_right C₁ C₂).trans (le_max_left _ F))
      (Real.rpow_le_rpow_of_exponent_le hbase (by linarith only [hhi]))
      (Real.rpow_nonneg (zero_le_one.trans hbase) _) hC

/-- The two smooth density strips are needed only through the ceiling of
the outer cutoff plus two to construct the first-stage prime supply. -/
theorem smooth_theta_of_bounded_strips {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c > (0 : ℝ),
      ∀ C₁ C₂ : ℝ,
        0 ≤ C₁ →
          (∀ᶠ z : ℕ in Filter.atTop,
              let X := Real.exp (ρ * (z : ℝ))
              let H := ⌈X⌉₊ + 2
              ∀ q : ℕ,
                X ^ c < q →
                  q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
                  (q : ℝ) ≤ X ^ (433333 / 1000000 : ℝ) →
                  SmoothLowerRectangleUpTo C₁ H q ∧ SmoothUpperRectangleUpTo C₂ H q) →
            ∃ D : ℕ, ∀ᶠ z : ℕ in Filter.atTop, SmoothPrimorialTheta ρ (433333 / 1000000) D z := by
  obtain ⟨c, hc, D, hsmall⟩ :=
    smooth_primorial_theta_above_power (by norm_num only : (433333 / 1000000 : ℝ) < 1)
  refine ⟨c, hc, ?_⟩
  intro C₁ C₂ hC₁ hcounts
  let H := fun z : ℕ ↦ ⌈Real.exp (ρ * (z : ℝ))⌉₊ + 2
  have hH : ∀ᶠ z : ℕ in Filter.atTop, z ≤ H z := by
    filter_upwards [Filter.eventually_ge_atTop ⌈2 / ρ ^ 2⌉₊] with z hz
    have hcast : 2 / ρ ^ 2 ≤ (z : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hz)
    have hsize := (div_le_iff₀ (pow_pos hρ 2)).mp hcast
    have hTaylor := Real.pow_div_factorial_le_exp (ρ * z) (mul_nonneg hρ.le (Nat.cast_nonneg z)) 2
    norm_num only [Nat.factorial] at hTaylor
    have hzρ : (z : ℝ) ≤ Real.exp (ρ * z) := by
      nlinarith only [hTaylor, mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg z)]
    exact (Nat.cast_le.mp (hzρ.trans (Nat.le_ceil _))).trans (Nat.le_add_right _ _)
  obtain ⟨C, hC, hrect⟩ := eventually_smooth_rectangle_upto (C₂ := C₂) H (mul_pos hρ hc) hC₁
  obtain ⟨B, hB⟩ :=
    large_smooth_theta_of_bounded_counts hρ hC (c := c)
      (by
        filter_upwards [hcounts, hrect, hH] with z hz hr hzh
        intro X q hq hd hqX
        obtain ⟨hl, hu⟩ := hz q hq hd hqX
        apply hr q _ hd hzh hl hu
        rw [mul_right_comm, Real.exp_mul]
        exact hq.le)
  exact ⟨D + B, hsmall ρ hρ B hB⟩

end PseudoPrime.AnalyticNumberTheory.AGP
