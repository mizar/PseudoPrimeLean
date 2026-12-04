/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.SmallModulusWindow
public import PseudoPrime.AnalyticNumberTheory.AGP.ThirdDivisorCount
import all PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.DivisorConductorDensity
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.FamilyWeightedReindex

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

/-- The height denominators for fifteen lower-strip rectangles, ordered by increasing
right endpoint. Further left, the conductor exponent pays for greater height. -/
def leftPacketDenominator (i : Fin 15) : ℕ :=
  ![199, 210, 239, 300, 371, 499, 647, 877, 1171, 1968, 6181, 59572, 95866, 214881, 842309] i

/-- The real-part cutoff at which the corresponding height denominator meets the target. -/
noncomputable def leftPacketThreshold (i : Fin 15) : ℝ :=
  ![566667 / 1000000, 5669 / 10000, 2837 / 5000, 28407 / 50000, 5687 / 10000, 5693 / 10000,
      5697 / 10000, 142513 / 250000, 5703 / 10000, 2853 / 5000, 5709 / 10000, 1142051 / 2000000,
      571031 / 1000000, 142759 / 250000, 571039 / 1000000]
    i

/-- The common-height numerator chosen for each rectangle after charging most
of the small-conductor height factor to the target density bound. -/
noncomputable def leftCommonNumerator (i : Fin 15) : ℝ :=
  ![999798 / 1000000, 999258 / 1000000, 998099 / 1000000, 996388 / 1000000, 995094 / 1000000,
      993710 / 1000000, 992788 / 1000000, 991978 / 1000000, 991408 / 1000000, 990718 / 1000000,
      990029 / 1000000, 989740 / 1000000, 989728 / 1000000, 989716 / 1000000, 989709 / 1000000]
    i

/-- Each choice satisfies the two exponent comparisons used for individual conductors
and for the small-conductor remainder of the common-height proof. -/
private theorem left_packet_parameters (i : Fin 15) :
    let k := leftPacketDenominator i
    let τ := leftPacketThreshold i
    let ρ := leftCommonNumerator i
    0 < k ∧
      τ ≤ 59 / 100 ∧
      DirichletLFunction.LogFreeDensity.leftPowerExponent (1 / (k : ℝ)) τ ≤ 30 / 13 * (1 - τ) ∧
      ρ ∈ Set.Icc 0 1 ∧ ρ + ρ * (1 - ρ) / (k : ℝ) + 1 / 5000 ≤ 30 / 13 * (1 - τ) := by
  fin_cases i <;>
    norm_num only [leftPacketDenominator, leftPacketThreshold, leftCommonNumerator, Set.mem_Icc,
      DirichletLFunction.LogFreeDensity.leftPowerExponent, Matrix.cons_val_zero',
      Matrix.cons_val_succ', and_self]

/-- The current individual-conductor exponent exceeds the target on
`[0.571041, 0.59]` even if its height power is zero. Further extension
across this band requires a different density estimate. -/
theorem left_packet_exponent_gap {δ σ : ℝ} (hδ : 0 ≤ δ) (hlo : 571041 / 1000000 ≤ σ)
    (hhi : σ ≤ 59 / 100) :
    30 / 13 * (1 - σ) < DirichletLFunction.LogFreeDensity.leftPowerExponent δ σ := by
  unfold DirichletLFunction.LogFreeDensity.leftPowerExponent
  have hσ : 0 < σ := (by norm_num only : (0 : ℝ) < 571041 / 1000000).trans_le hlo
  have hsum : 0 ≤ 30 / 13 - 2 * (σ + 571041 / 1000000 - 1) := by linarith only [hhi]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) hsum, mul_nonneg hδ (one_div_nonneg.mpr hσ.le)]

/-- Largest integral height admitted by a rectangle for the given conductor. -/
noncomputable def leftPacketHeight (w : Fin 15) (d : ℕ) : ℕ :=
  ⌊(d : ℝ) ^ (1 / (leftPacketDenominator w : ℝ)) - 1 / 5⌋₊

/-- A lower-strip occurrence whose own ordinate is in a proved rectangle.
The ambient ledger may extend above its conductor's height cutoff. -/
noncomputable abbrev leftPacketRegion {q : ℕ} (σ : ℝ)
    (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) : Prop :=
  ∃ w : Fin 15,
    σ ≤ leftPacketThreshold w ∧
      |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ leftPacketHeight w (o.1.val + 1)

/-- The integral cutoff fits inside the admissible power height for positive conductors. -/
private theorem left_packet_height_le (w : Fin 15) {d : ℕ} (hd : 0 < d) :
    (leftPacketHeight w d : ℝ) + 1 / 5 ≤ (d : ℝ) ^ (1 / (leftPacketDenominator w : ℝ)) := by
  have hpow :=
    Real.one_le_rpow (Nat.one_le_cast (α := ℝ).mpr hd)
      (div_nonneg zero_le_one (Nat.cast_nonneg (leftPacketDenominator w)))
  exact (le_sub_iff_add_le).mp (Nat.floor_le (by linarith only [hpow]))

/-- The whole lower-strip ledger is already supplied at common heights in any rectangle. -/
noncomputable abbrev leftCommonHeight (q J : ℕ) (σ : ℝ) : Prop :=
  ∃ w : Fin 15,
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
  have hc (w : Fin 15) :=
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
  let U (w : Fin 15) :=
    S.filter
      (fun o ↦
        σ ≤ leftPacketThreshold w ∧
          |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤
            leftPacketHeight w (o.1.val + 1))
  have hsub : S.filter (leftPacketRegion σ) ⊆ Finset.univ.biUnion U := by
    intro o ho
    obtain ⟨hoS, w, hw⟩ := Finset.mem_filter.mp ho
    exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hoS, hw⟩⟩
  have hcard : ((S.filter (leftPacketRegion σ)).card : ℝ) ≤ ∑ w : Fin 15, ((U w).card : ℝ) := by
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
  have hc (w : Fin 15) :=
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

/-- Round a power cutoff up to at least two for the diagonal family estimate. -/
noncomputable def familyPowerCutoff (b : ℝ) (q J : ℕ) : ℕ :=
  max 2 ⌊((q : ℝ) * J) ^ b⌋₊

/-- The original small conductor-height rectangle at its fixed power. -/
noncomputable def densitySmallCutoff (a : ℝ) (q J : ℕ) : ℕ :=
  familyPowerCutoff (a / DirichletLFunction.LogFreeDensity.familyDensityExponent) q J

/-- A diagonal family rectangle at threshold τ and cutoff exponent b fits
the budget exponent E whenever b times the family exponent at τ is at most E. -/
private theorem smooth_family_packet :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {q J : ℕ} {σ τ b E : ℝ},
          0 < q →
            2 ≤ J →
              τ ∈ Set.Icc (1 / 2 : ℝ) 1 →
                0 ≤ b →
                  b * (DirichletLFunction.LogFreeDensity.familyDensityExponent * (1 - τ)) ≤ E →
                    let D := familyPowerCutoff b q J
                    (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                              (fun o ↦ o.1.val + 1 ∣ q)).filter
                          (fun o ↦
                            o.1.val + 1 ≤ D ∧
                              |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ D ∧
                              τ ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re)).card ≤
                      K * ((q : ℝ) * J) ^ E := by
  classical
  let A := DirichletLFunction.LogFreeDensity.familyDensityExponent
  let C := DirichletLFunction.LogFreeDensity.familyDensityCoeff
  obtain ⟨hA, hC, hcount⟩ := DirichletLFunction.LogFreeDensity.familyDensity_at
  refine ⟨C * (2 : ℝ) ^ A, mul_pos hC (Real.rpow_pos_of_pos (by norm_num only) _), ?_⟩
  intro q J σ τ b E hq hJ hτ hb hbudget D
  let Q := (q : ℝ) * J
  let e := A * (1 - τ)
  let S :=
    ((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
          (fun o ↦ o.1.val + 1 ∣ q)).filter
      (fun o ↦
        o.1.val + 1 ≤ D ∧
          |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ D ∧
          τ ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re)
  have hS : S ⊆ DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hQ : 1 ≤ Q :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hq)
      (Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans hJ))
  have hbQ : 1 ≤ Q ^ b := Real.one_le_rpow hQ hb
  have hD : (D : ℝ) ≤ 2 * Q ^ b := by
    dsimp only [D, familyPowerCutoff]
    rw [Nat.cast_max, max_le_iff]
    exact
      ⟨by
        norm_num only [Nat.cast_ofNat]; linarith only [hbQ],
        (Nat.floor_le (zero_le_one.trans hbQ)).trans
          (le_mul_of_one_le_left (zero_le_one.trans hbQ) (by norm_num only))⟩
  have hde : 2 ≤ D := le_max_left _ _
  have he : 0 ≤ e := mul_nonneg hA.le (sub_nonneg.mpr hτ.2)
  have hcap : (D : ℝ) ^ e ≤ (2 : ℝ) ^ A * Q ^ E := by
    apply (Real.rpow_le_rpow (Nat.cast_nonneg _) hD he).trans
    rw [Real.mul_rpow (by norm_num only) (zero_le_one.trans hbQ), ←
      Real.rpow_mul (zero_le_one.trans hQ)]
    exact
      mul_le_mul
        (Real.rpow_le_rpow_of_exponent_le (by norm_num only)
          (mul_le_of_le_one_right hA.le (sub_le_self _ (by linarith only [hτ.1]))))
        (Real.rpow_le_rpow_of_exponent_le hQ hbudget) (Real.rpow_nonneg (zero_le_one.trans hQ) _)
        (Real.rpow_nonneg (by norm_num only) _)
  calc
    (S.card : ℝ) ≤ DirichletLFunction.LogFreeDensity.familyNatZeros D τ D :=
      DirichletLFunction.LogFreeDensity.packet_card_le_family_rect S hS
        (fun o ho ↦ (Finset.mem_filter.mp ho).2.1) (fun _ ho ↦ (Finset.mem_filter.mp ho).2.2.2)
        (fun o ho ↦ (Finset.mem_filter.mp ho).2.2.1)
    _ ≤ C * (D : ℝ) ^ e := by
      rw [DirichletLFunction.LogFreeDensity.familyNatZeros_eq]
      exact hcount D hde τ hτ.1 hτ.2
    _ ≤ _ := (mul_le_mul_of_nonneg_left hcap hC.le).trans_eq (by rw [mul_assoc])

/-- At a higher real threshold the common power budget buys a larger family rectangle. -/
noncomputable def familyBudgetPower (τ E : ℝ) : ℝ :=
  E / (DirichletLFunction.LogFreeDensity.familyDensityExponent * (1 - τ))

/-- Retain the current threshold and add higher real thresholds for family counts. -/
noncomputable def familyBudgetThreshold (σ : ℝ) (i : Fin 4) : ℝ :=
  ![σ, max σ (16 / 25), max σ (4 / 5), max σ (19 / 20)] i

/-- Each sampled threshold lies between the ledger threshold and one. -/
private theorem familyBudgetThreshold_mem {σ : ℝ} (hσ : σ ≤ 1) (i : Fin 4) :
    familyBudgetThreshold σ i ∈ Set.Icc σ 1 := by
  fin_cases i
  · exact ⟨le_rfl, hσ⟩
  · exact ⟨le_max_left _ _, max_le hσ (by norm_num only)⟩
  · exact ⟨le_max_left _ _, max_le hσ (by norm_num only)⟩
  · exact ⟨le_max_left _ _, max_le hσ (by norm_num only)⟩

/-- A family rectangle paid for by the current exponent budget at a real threshold. -/
noncomputable abbrev familyBudgetRectangle {q : ℕ} (J : ℕ) (τ E : ℝ)
    (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) : Prop :=
  let D := familyPowerCutoff (familyBudgetPower τ E) q J
  o.1.val + 1 ≤ D ∧
    |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ D ∧
    τ ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re

/-- The family rectangle at one fixed threshold of the mesh. -/
noncomputable abbrev familyBudgetCell {q : ℕ} (J : ℕ) (σ E : ℝ) (i : Fin 4) :=
  familyBudgetRectangle (q := q) J (familyBudgetThreshold σ i) E

/-- Below real part one, the family cell at the ledger threshold contains
the former fixed-power square whenever its exponent fits the target budget. -/
theorem familyBudgetCell_of_small {q J : ℕ} {σ a E : ℝ}
    {o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q} (hq : 0 < q) (hJ : 0 < J)
    (hσ : σ < 1) (hE : a * (1 - σ) ≤ E)
    (ho : o ∈ DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J)
    (hd : o.1.val + 1 ≤ densitySmallCutoff a q J)
    (ht : |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ densitySmallCutoff a q J) :
    familyBudgetCell J σ E 0 o := by
  obtain ⟨hA, _, _⟩ := DirichletLFunction.LogFreeDensity.familyDensity_at
  let A := DirichletLFunction.LogFreeDensity.familyDensityExponent
  have hδ : 0 < A * (1 - σ) := mul_pos hA (sub_pos.mpr hσ)
  have hpower : a / A ≤ familyBudgetPower σ E := by
    apply (le_div_iff₀ hδ).mpr
    calc
      _ = a * (1 - σ) := by field_simp [show A ≠ 0 from hA.ne']
      _ ≤ _ := hE
  have hX : 1 ≤ (q : ℝ) * J :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hq) (Nat.one_le_cast.mpr hJ)
  have hle : densitySmallCutoff a q J ≤ familyPowerCutoff (familyBudgetPower σ E) q J :=
    max_le_max_left _ (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX hpower))
  exact
    ⟨hd.trans hle, ht.trans (Nat.cast_le.mpr hle),
      DirichletLFunction.LogFreeDensity.occurrence_re_ge hσ.le ho⟩

/-- The four family cells together satisfy the same power bound with a uniform prefactor. -/
private theorem smooth_family_budget :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {q J : ℕ} {σ E : ℝ},
          0 < q →
            2 ≤ J →
            1 / 2 ≤ σ →
            σ ≤ 1 →
            0 ≤ E →
            (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                      (fun o ↦ o.1.val + 1 ∣ q)).filter
                  (fun o ↦ ∃ i, familyBudgetCell J σ E i o)).card ≤
              K * ((q : ℝ) * J) ^ E := by
  classical
  obtain ⟨K, hK, hcount⟩ := smooth_family_packet
  obtain ⟨hA, _, _⟩ := DirichletLFunction.LogFreeDensity.familyDensity_at
  refine ⟨∑ _ : Fin 4, K, Finset.sum_pos (fun _ _ ↦ hK) ⟨0, Finset.mem_univ _⟩, ?_⟩
  intro q J σ E hq hJ hlo hhi hE
  let S :=
    (DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter (fun o ↦ o.1.val + 1 ∣ q)
  let U := fun i ↦ S.filter (familyBudgetCell J σ E i)
  have hsub : S.filter (fun o ↦ ∃ i, familyBudgetCell J σ E i o) ⊆ Finset.univ.biUnion U := by
    intro o ho
    obtain ⟨hoS, i, hi⟩ := Finset.mem_filter.mp ho
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hoS, hi⟩⟩
  have hcard :
    ((S.filter (fun o ↦ ∃ i, familyBudgetCell J σ E i o)).card : ℝ) ≤
      ∑ i : Fin 4, ((U i).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [Finset.sum_mul]
  refine hcard.trans (Finset.sum_le_sum (fun i _ ↦ ?_))
  let τ := familyBudgetThreshold σ i
  have hτ := familyBudgetThreshold_mem hhi i
  have hd : 0 ≤ DirichletLFunction.LogFreeDensity.familyDensityExponent * (1 - τ) :=
    mul_nonneg hA.le (sub_nonneg.mpr hτ.2)
  apply hcount hq hJ ⟨hlo.trans hτ.1, hτ.2⟩ (div_nonneg hE hd)
  change
    E / (DirichletLFunction.LogFreeDensity.familyDensityExponent * (1 - τ)) *
        (DirichletLFunction.LogFreeDensity.familyDensityExponent * (1 - τ)) ≤
      E
  by_cases hz : DirichletLFunction.LogFreeDensity.familyDensityExponent * (1 - τ) = 0
  · rw [hz, mul_zero]
    exact hE
  · exact (div_mul_cancel₀ _ hz).le

/-- The divisor-supported ledger to which the family budget is applied. -/
noncomputable def familyBudgetLedger (q J : ℕ) (σ : ℝ) :
    Finset (DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) :=
  (DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter (fun o ↦ o.1.val + 1 ∣ q)

/-- Candidate measured thresholds lie in the supported strip and include the
ledger threshold even when the divisor-supported ledger is empty. -/
noncomputable def familyMeasuredThresholds (q J : ℕ) (σ : ℝ) : Finset ℝ := by
  classical
    exact
    insert σ
      (((familyBudgetLedger q J σ).image
            (fun o ↦ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re)).filter
        (fun τ ↦ σ ≤ τ ∧ τ ≤ 1))

/-- Count the occurrences admitted by one candidate rectangle. -/
noncomputable def familyBudgetRectangleCard (q J : ℕ) (σ E τ : ℝ) : ℕ := by
  classical exact ((familyBudgetLedger q J σ).filter (familyBudgetRectangle J τ E)).card

/-- Choose a measured threshold maximizing the number of occurrences in its
affordable rectangle. Only the selected rectangle is charged. -/
noncomputable def familyMeasuredThreshold (q J : ℕ) (σ E : ℝ) : ℝ := by
  classical
    exact
    (Finset.exists_max_image (familyMeasuredThresholds q J σ) (familyBudgetRectangleCard q J σ E)
        ⟨σ, Finset.mem_insert_self _ _⟩).choose

/-- The selected threshold belongs to the finite measured set and maximizes its count. -/
theorem familyMeasuredThreshold_spec (q J : ℕ) (σ E : ℝ) :
    familyMeasuredThreshold q J σ E ∈ familyMeasuredThresholds q J σ ∧
      ∀ τ ∈ familyMeasuredThresholds q J σ,
        familyBudgetRectangleCard q J σ E τ ≤
          familyBudgetRectangleCard q J σ E (familyMeasuredThreshold q J σ E) := by
  classical
    exact
    (Finset.exists_max_image (familyMeasuredThresholds q J σ) (familyBudgetRectangleCard q J σ E)
        ⟨σ, Finset.mem_insert_self _ _⟩).choose_spec

/-- The measured rectangle augments the fixed mesh without charging every
possible measured threshold. -/
noncomputable abbrev familyBudgetRegion {q : ℕ} (J : ℕ) (σ E : ℝ)
    (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) : Prop :=
  (∃ i, familyBudgetCell J σ E i o) ∨ familyBudgetRectangle J (familyMeasuredThreshold q J σ E) E o

/-- Uniform family-density bound for any budgeted threshold in the supported interval. -/
private theorem smooth_family_rectangle :
    ∃ C : ℝ,
      0 < C ∧
        ∀ {q J : ℕ} {σ τ E : ℝ},
          0 < q →
            2 ≤ J →
            1 / 2 ≤ τ →
            τ ≤ 1 → 0 ≤ E → (familyBudgetRectangleCard q J σ E τ : ℝ) ≤ C * ((q : ℝ) * J) ^ E := by
  classical
  obtain ⟨C, hC, hcount⟩ := smooth_family_packet
  obtain ⟨hA, _, _⟩ := DirichletLFunction.LogFreeDensity.familyDensity_at
  refine ⟨C, hC, ?_⟩
  intro q J σ τ E hq hJ hlo hhi hE
  let d := DirichletLFunction.LogFreeDensity.familyDensityExponent * (1 - τ)
  have hd : 0 ≤ d := mul_nonneg hA.le (sub_nonneg.mpr hhi)
  apply hcount hq hJ ⟨hlo, hhi⟩ (div_nonneg hE hd)
  change E / d * d ≤ E
  by_cases hz : d = 0
  · rw [hz, mul_zero]
    exact hE
  · exact (div_mul_cancel₀ _ hz).le

/-- The union of the fixed mesh and the selected measured rectangle has the
same target exponent as each individual rectangle. -/
private theorem smooth_family_budget_region :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {q J : ℕ} {σ E : ℝ},
          0 < q →
            2 ≤ J →
            1 / 2 ≤ σ →
            σ ≤ 1 →
            0 ≤ E →
            (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                      (fun o ↦ o.1.val + 1 ∣ q)).filter
                  (familyBudgetRegion J σ E)).card ≤
              K * ((q : ℝ) * J) ^ E := by
  classical
  obtain ⟨K, hK, hmesh⟩ := smooth_family_budget
  obtain ⟨C, hC, hcount⟩ := smooth_family_rectangle
  refine ⟨K + C, add_pos hK hC, ?_⟩
  intro q J σ E hq hJ hlo hhi hE
  let S := familyBudgetLedger q J σ
  let τ := familyMeasuredThreshold q J σ E
  have hτ : τ ∈ Set.Icc σ 1 := by
    rcases Finset.mem_insert.mp (familyMeasuredThreshold_spec q J σ E).1 with h | h
    · exact ⟨h.ge, h.trans_le hhi⟩
    · exact (Finset.mem_filter.mp h).2
  have hrect : ((S.filter (familyBudgetRectangle J τ E)).card : ℝ) ≤ C * ((q : ℝ) * J) ^ E :=
    hcount hq hJ (hlo.trans hτ.1) hτ.2 hE
  have heq :
    S.filter (familyBudgetRegion J σ E) =
      S.filter (fun o ↦ ∃ i, familyBudgetCell J σ E i o) ∪
        S.filter (familyBudgetRectangle J τ E) := by
    ext o
    simp only [familyBudgetRegion, Finset.mem_filter, Finset.mem_union, and_or_left, τ]
  change ((S.filter (familyBudgetRegion J σ E)).card : ℝ) ≤ _
  rw [heq, add_mul]
  exact
    (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans
      (by
        rw [Nat.cast_add]; exact add_le_add (hmesh hq hJ hlo hhi hE) hrect)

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
private noncomputable abbrev productHeightFactor (σ : ℝ) : ℝ :=
  DirichletLFunction.LogFreeDensity.jensenHeightFactor σ

/-- The Jensen coefficient lies between zero and the left-strip coefficient. -/
private theorem productHeightFactor_mem (τ : ℝ) : productHeightFactor τ ∈ Set.Icc (0 : ℝ) 5 :=
  DirichletLFunction.LogFreeDensity.jensenHeightFactor_mem τ

/-- The common linear-height bound with the coefficient appropriate to the real strip. -/
private theorem primitive_height_by_factor {q J : ℕ} (i : Fin q) {τ : ℝ} (hlo : 17 / 30 ≤ τ)
    (hhi : τ ≤ 1) (hJ : 0 < J) :
    let d := i.val + 1
    DirichletLFunction.LogFreeDensity.primitiveHeightZeros q i τ J ≤
      (DirichletLFunction.LogFreeDensity.primitiveHeightCharacterCount d : ℝ) *
        (productHeightFactor τ * (J : ℝ) *
          (Real.log (max 2 ((d : ℝ) * (4 * J + 15))) / Real.log (30 / 29))) :=
  DirichletLFunction.LogFreeDensity.primitive_height_by_strip i hlo hhi hJ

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
    have hsingle' := primitive_height_by_factor o.1 hlo hhi (zero_lt_one.trans_le ht)
    refine hsingle'.trans_eq ?_
    unfold w conductorProductCost
    dsimp only
    ring
  have hfactor : 0 ≤ productHeightFactor τ := by
    unfold productHeightFactor DirichletLFunction.LogFreeDensity.jensenHeightFactor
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
    unfold k productHeightFactor DirichletLFunction.LogFreeDensity.jensenHeightFactor
    split_ifs <;> norm_num only
  have hk₅ : k ≤ 5 := by
    unfold k productHeightFactor DirichletLFunction.LogFreeDensity.jensenHeightFactor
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
noncomputable def powerHeightBudget (q J : ℕ) (E : ℝ) : ℝ :=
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

/-- Rank represented conductors by increasing conductor, decreasing conductor,
or increasing rectangle cost. Equal costs enter the last prefix together. -/
noncomputable def heightCostRank (order : Fin 3) (q : ℕ) (A : Finset ℕ) (cost : ℕ → ℝ) (d : ℕ) :
    ℕ := by
  classical
    exact
    if order.val = 0 then d
    else if order.val = 1 then q + 1 - d else (A.filter (fun b ↦ cost b ≤ cost d)).card

/-- The three orders start at a positive rank on represented conductors. -/
private theorem heightCostRank_pos (order : Fin 3) {q d : ℕ} {A : Finset ℕ} {cost : ℕ → ℝ}
    (hdA : d ∈ A) (hd : 0 < d) (hq : d ≤ q) : 0 < heightCostRank order q A cost d := by
  classical
  unfold heightCostRank
  split
  · exact hd
  split
  · exact Nat.sub_pos_of_lt (Nat.lt_succ_of_le hq)
  · exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨hdA, le_rfl⟩⟩

/-- Every represented conductor belongs to the interval from one through q. -/
private theorem heightPacketConductors_bounds (q J : ℕ) (σ τ : ℝ) (height : ℕ → ℕ) :
    heightPacketConductors q J σ τ height ⊆ Finset.Icc 1 q := by
  classical
  intro d hd
  obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp hd
  exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, o.1.isLt⟩

/-- The cumulative power cost through D, over the conductors represented in a cell. -/
noncomputable def heightCostPrefix (A : Finset ℕ) (cost : ℕ → ℝ) (D : ℕ) (rank : ℕ → ℕ := id) : ℝ :=
  ∑ d ∈ A.filter (fun d ↦ rank d ≤ D), cost d

/-- Choose the largest conductor cutoff whose cumulative cost fits the available budget. -/
noncomputable def heightCostCutoff (q J : ℕ) (A : Finset ℕ) (cost : ℕ → ℝ) (E : ℝ)
    (rank : ℕ → ℕ := id) : ℕ := by
  classical
    exact Nat.findGreatest (fun D ↦ heightCostPrefix A cost D rank ≤ powerHeightBudget q J E) q

/-- The chosen cutoff fits the budget when every represented conductor is positive. -/
private theorem height_cost_cutoff_le (q J : ℕ) (A : Finset ℕ) (cost : ℕ → ℝ) (E : ℝ) (rank : ℕ → ℕ)
    (hA : ∀ d ∈ A, 0 < rank d) :
    heightCostPrefix A cost (heightCostCutoff q J A cost E rank) rank ≤
      powerHeightBudget q J E := by
  classical
  unfold heightCostCutoff
  apply
    Nat.findGreatest_spec (P := fun D ↦ heightCostPrefix A cost D rank ≤ powerHeightBudget q J E)
      (Nat.zero_le q)
  have hempty : A.filter (fun d ↦ rank d ≤ 0) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun d hd ↦
      (not_lt_of_ge (Finset.mem_filter.mp hd).2) (hA d (Finset.mem_filter.mp hd).1)
  rw [heightCostPrefix, hempty, Finset.sum_empty]
  exact (Real.rpow_nonneg (by positivity) E).trans (le_max_left _ _)

/-- The cost-order prefix at a represented conductor contains precisely the
represented conductors whose costs do not exceed its own. -/
theorem heightCostPrefix_eq_cheaper {q d : ℕ} {A : Finset ℕ} (cost : ℕ → ℝ) :
    heightCostPrefix A cost (heightCostRank 2 q A cost d) (heightCostRank 2 q A cost) =
      ∑ b ∈ A.filter (fun b ↦ cost b ≤ cost d), cost b := by
  classical
  unfold heightCostPrefix
  congr 1
  ext b
  simp only [Finset.mem_filter]
  refine and_congr_right fun hb ↦ ?_
  simp only [heightCostRank]
  constructor
  · intro h
    by_contra! hn
    have hsub : A.filter (fun x ↦ cost x ≤ cost d) ⊆ A.filter (fun x ↦ cost x ≤ cost b) :=
      fun x hx ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hn.le⟩
    have heq := Finset.eq_of_subset_of_card_le hsub h
    have hmem : b ∈ A.filter (fun x ↦ cost x ≤ cost d) :=
      heq.symm ▸ Finset.mem_filter.mpr ⟨hb, le_rfl⟩
    exact (not_le_of_gt hn) (Finset.mem_filter.mp hmem).2
  · intro h
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxA, hxb⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxA, hxb.trans h⟩

/-- A conductor is reached by the cost-ordered cutoff when the costs no greater
than its cost fit the budget. The conductor count bounds the rank searched by the cutoff. -/
theorem heightCostRank_le_cutoff {q J d : ℕ} {A : Finset ℕ} (cost : ℕ → ℝ) {E : ℝ} (hA : A.card ≤ q)
    (hfit : (∑ b ∈ A.filter (fun b ↦ cost b ≤ cost d), cost b) ≤ powerHeightBudget q J E) :
    heightCostRank 2 q A cost d ≤ heightCostCutoff q J A cost E (heightCostRank 2 q A cost) := by
  classical
  apply Nat.le_findGreatest
  · exact (Finset.card_filter_le _ _).trans hA
  · rw [heightCostPrefix_eq_cheaper]
    exact hfit

/-- Removing represented conductors and reducing the costs increases the affordable cutoff. -/
theorem height_cost_cutoff_mono {q J : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ} {E : ℝ} (hAB : A ⊆ B)
    (hfg : ∀ d ∈ A, f d ≤ g d) (hg : ∀ d, 0 ≤ g d) (hB : 0 ∉ B) :
    heightCostCutoff q J B g E ≤ heightCostCutoff q J A f E := by
  classical
  let D := heightCostCutoff q J B g E
  have hD : D ≤ q := Nat.findGreatest_le _
  have hsub : A.filter (· ≤ D) ⊆ B.filter (· ≤ D) := Finset.filter_subset_filter _ hAB
  have hcost : heightCostPrefix A f D ≤ heightCostPrefix B g D :=
    (Finset.sum_le_sum (fun d hd ↦ hfg d (Finset.mem_filter.mp hd).1)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ ↦ hg d))
  exact
    Nat.le_findGreatest (P := fun d ↦ heightCostPrefix A f d ≤ powerHeightBudget q J E) hD
      (hcost.trans
        (height_cost_cutoff_le q J B g E id (fun d hd ↦ Nat.pos_of_ne_zero (fun h ↦ hB (h ▸ hd)))))

/-- The largest cutoff whose fixed-power prefix fits the conductor budget. -/
noncomputable def powerHeightCutoff (q J : ℕ) (A : Finset ℕ) (a E : ℝ) : ℕ :=
  heightCostCutoff q J A (fun d ↦ (d : ℝ) ^ a) E

/-- Removing conductors from the charged set can only increase the power cutoff. -/
theorem power_height_cutoff_mono {q J : ℕ} {A B : Finset ℕ} {a E : ℝ} (hAB : A ⊆ B) (hB : 0 ∉ B) :
    powerHeightCutoff q J B a E ≤ powerHeightCutoff q J A a E :=
  height_cost_cutoff_mono hAB (fun _ _ ↦ le_rfl) (fun d ↦ Real.rpow_nonneg (Nat.cast_nonneg d) _) hB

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
noncomputable abbrev heightCostRegion {q : ℕ} (J : ℕ) (σ τ E : ℝ) (cost : ℕ → ℝ) (height : ℕ → ℕ)
    (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) (order : Fin 3 := 0) : Prop :=
  let d := o.1.val + 1
  |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ height d ∧
    heightCostRank order q (heightPacketConductors q J σ τ height) cost d ≤
      heightCostCutoff q J (heightPacketConductors q J σ τ height) cost E
        (heightCostRank order q (heightPacketConductors q J σ τ height) cost) ∧
    τ ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re

/-- In the cost order, a ledger rectangle admits an occurrence precisely when
the sum over represented conductors of no greater cost fits the budget. -/
theorem heightCostRegion_iff_budget {q J : ℕ} {σ τ E : ℝ} {cost : ℕ → ℝ} {height : ℕ → ℕ}
    {o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q} (hnonneg : ∀ d, 0 ≤ cost d) :
    let A := heightPacketConductors q J σ τ height
    heightCostRegion J σ τ E cost height o 2 ↔
      |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ height (o.1.val + 1) ∧
        (∑ d ∈ A.filter (fun d ↦ cost d ≤ cost (o.1.val + 1)), cost d) ≤ powerHeightBudget q J E ∧
        τ ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re := by
  classical
  intro A
  let rank := heightCostRank 2 q A cost
  have hA := heightPacketConductors_bounds q J σ τ height
  have hcard : A.card ≤ q := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hA
  have hpos (d : ℕ) (hd : d ∈ A) : 0 < rank d := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hA hd)
    exact heightCostRank_pos 2 hd hlo hhi
  constructor
  · intro ⟨ht, hc, hr⟩
    refine ⟨ht, ?_, hr⟩
    rw [← heightCostPrefix_eq_cheaper (q := q)]
    have hsub :
      A.filter (fun d ↦ rank d ≤ rank (o.1.val + 1)) ⊆
        A.filter (fun d ↦ rank d ≤ heightCostCutoff q J A cost E rank) := by
      intro d hd
      exact
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2.trans hc⟩
    exact
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ ↦ hnonneg d)).trans
        (height_cost_cutoff_le q J A cost E rank hpos)
  · rintro ⟨ht, hc, hr⟩
    exact ⟨ht, heightCostRank_le_cutoff cost hcard hc, hr⟩

/-- Use a fixed power of each represented conductor as the cost of its rectangle. -/
noncomputable abbrev heightPrefixRegion {q : ℕ} (J : ℕ) (σ τ a E : ℝ) (height : ℕ → ℕ) := fun o ↦
  heightCostRegion (q := q) J σ τ E (fun d ↦ (d : ℝ) ^ a) height o 0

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

/-- Charge the narrow rectangle at its integral height and real-part threshold. -/
noncomputable def narrowHeightCost (τ : ℝ) (height d : ℕ) : ℝ :=
  (max 1 ((height : ℝ) + 1 / 5)) ^ (1 / τ) * (d : ℝ) ^ (1 / 1000000 + (1 - 2 * (τ - 1 / 2) ^ 2))

/-- The uniform per-conductor allowance whose sum over divisors fits the budget. -/
noncomputable def narrowHeightAllowance (q J : ℕ) (E : ℝ) : ℝ :=
  ((q : ℝ) * J) ^ E / (q : ℝ) ^ (1 / 100000000 : ℝ)

/-- Use dyadic fractions of the power or ledger height, or select the largest
height affordable at the current threshold and conductor. -/
noncomputable def narrowCellHeight (J : ℕ) (δ : ℝ) (m : Fin 6) (B τ : ℝ) (d : ℕ) : ℕ := by
  classical
    exact
    if m.val < 3 then min J (narrowPowerHeight δ d / 2 ^ m.val)
    else
      if m.val < 5 then min (J / 2 ^ (m.val - 2)) (narrowPowerHeight δ d)
      else Nat.findGreatest (fun h ↦ narrowHeightCost τ h d ≤ B) (min J (narrowPowerHeight δ d))

/-- All six height choices fit in the original power rectangle. -/
private theorem narrowCellHeight_le (J : ℕ) (δ : ℝ) (m : Fin 6) (B τ : ℝ) (d : ℕ) :
    narrowCellHeight J δ m B τ d ≤ narrowPowerHeight δ d := by
  classical
  unfold narrowCellHeight
  split
  · exact (min_le_right _ _).trans (Nat.div_le_self _ _)
  split
  · exact min_le_right _ _
  · exact (Nat.findGreatest_le _).trans (min_le_right _ _)

/-- The budget-selected rectangle includes any affordable proposed integral height
that is within the ledger and power rectangle. -/
theorem le_narrow_budget_height {J d h : ℕ} {δ B τ : ℝ} (hJ : h ≤ J)
    (hd : h ≤ narrowPowerHeight δ d) (hB : narrowHeightCost τ h d ≤ B) :
    h ≤ narrowCellHeight J δ 5 B τ d := by
  simp only [narrowCellHeight]
  exact Nat.le_findGreatest (le_min hJ hd) hB

/-- The largest integral ceiling of an ordinate represented at conductor d.
The packet keeps ledger zeros reaching τ inside the proposed height. -/
noncomputable def representedHeight (q J : ℕ) (σ τ : ℝ) (height : ℕ → ℕ) (d : ℕ) : ℕ := by
  classical
    exact
    ((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
          (fun o ↦
            o.1.val + 1 = d ∧
              |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ height d ∧
              τ ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re)).sup
      (fun o ↦ ⌈|(DirichletLFunction.LogFreeDensity.occurrenceValue o).im|⌉₊)

/-- The represented height is bounded by the proposed integral rectangle height. -/
private theorem representedHeight_le (q J : ℕ) (σ τ : ℝ) (height : ℕ → ℕ) (d : ℕ) :
    representedHeight q J σ τ height d ≤ height d := by
  classical
  unfold representedHeight
  exact Finset.sup_le fun _ ho ↦ Nat.ceil_le.mpr (Finset.mem_filter.mp ho).2.2.1

/-- Every represented ordinate lies within the smaller rectangle. -/
theorem occurrence_le_representedHeight {q J : ℕ} {σ τ : ℝ} {height : ℕ → ℕ}
    {o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q}
    (ho : o ∈ DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J)
    (ht : |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ height (o.1.val + 1))
    (hτ : τ ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re) :
    |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤
      representedHeight q J σ τ height (o.1.val + 1) := by
  classical
  apply (Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)
  unfold representedHeight
  apply Finset.le_sup (f := fun x ↦ ⌈|(DirichletLFunction.LogFreeDensity.occurrenceValue x).im|⌉₊)
  exact Finset.mem_filter.mpr ⟨ho, rfl, ht, hτ⟩

/-- Real parts represented in the proposed rectangle at one conductor,
together with the upper threshold supported by the narrow density estimate. -/
private noncomputable def packetRealParts (q J : ℕ) (σ τ : ℝ) (height : ℕ → ℕ) (d : ℕ) :
    Finset ℝ := by
  classical
    exact
    insert (19 / 20)
      (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
            (fun o ↦
              o.1.val + 1 = d ∧
                |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ height d ∧
                τ ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re)).image
        (fun o ↦ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re))

/-- Optionally raise the charged threshold to the least real part actually
represented at the conductor, capped at the top of the supported strip. -/
noncomputable def narrowChargedThreshold (localReal : Bool) (q J : ℕ) (σ τ : ℝ) (height : ℕ → ℕ)
    (d : ℕ) : ℝ := by
  classical
    exact
    if localReal then (packetRealParts q J σ τ height d).min' ⟨19 / 20, Finset.mem_insert_self _ _⟩
    else τ

/-- Both charged thresholds stay within the range supported by the density estimate. -/
private theorem narrowChargedThreshold_mem (localReal : Bool) (q J : ℕ) (σ τ : ℝ) (height : ℕ → ℕ)
    (d : ℕ) (hτ : τ ∈ Set.Icc (17 / 30 : ℝ) (19 / 20)) :
    narrowChargedThreshold localReal q J σ τ height d ∈ Set.Icc (17 / 30 : ℝ) (19 / 20) := by
  classical
  cases localReal
  · exact hτ
  let F := packetRealParts q J σ τ height d
  have htop : (19 / 20 : ℝ) ∈ F := Finset.mem_insert_self _ _
  let hn : F.Nonempty := ⟨_, htop⟩
  change 17 / 30 ≤ F.min' hn ∧ F.min' hn ≤ 19 / 20
  refine ⟨Finset.le_min' F hn _ ?_, Finset.min'_le _ _ htop⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with h | h
  · exact h ▸ hτ.1.trans hτ.2
  obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp h
  exact hτ.1.trans (Finset.mem_filter.mp ho).2.2.2

/-- Raising the real threshold decreases the narrow density cost above one half. -/
private theorem narrowHeightCost_anti {τ ρ : ℝ} (hτ : 1 / 2 ≤ τ) (hτρ : τ ≤ ρ) (height : ℕ) {d : ℕ}
    (hd : 0 < d) : narrowHeightCost ρ height d ≤ narrowHeightCost τ height d := by
  have hτ₀ : 0 < τ := (by norm_num only : (0 : ℝ) < 1 / 2).trans_le hτ
  have hsq : (τ - 1 / 2) ^ 2 ≤ (ρ - 1 / 2) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hτ) (sub_le_sub_right hτρ _) _
  apply mul_le_mul
  · exact Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (one_div_le_one_div_of_le hτ₀ hτρ)
  · apply Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hd)
    linarith only [hsq]
  · exact Real.rpow_nonneg (Nat.cast_nonneg d) _
  · exact Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _

/-- The local threshold is at least the mesh threshold when the latter is in range. -/
private theorem narrowChargedThreshold_ge (q J : ℕ) (σ τ : ℝ) (height : ℕ → ℕ) (d : ℕ)
    (hτ : τ ≤ 19 / 20) : τ ≤ narrowChargedThreshold true q J σ τ height d := by
  classical
  let F := packetRealParts q J σ τ height d
  have htop : (19 / 20 : ℝ) ∈ F := Finset.mem_insert_self _ _
  let hn : F.Nonempty := ⟨_, htop⟩
  change τ ≤ F.min' hn
  apply Finset.le_min' F hn
  intro x hx
  rcases Finset.mem_insert.mp hx with h | h
  · exact h ▸ hτ
  obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp h
  exact (Finset.mem_filter.mp ho).2.2.2

/-- An occurrence in the proposed rectangle still lies right of the charged threshold. -/
private theorem narrowChargedThreshold_le (localReal : Bool) {q J : ℕ} {σ τ : ℝ} {height : ℕ → ℕ}
    {o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q}
    (ho : o ∈ DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J)
    (ht : |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ height (o.1.val + 1))
    (hr : τ ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re) :
    narrowChargedThreshold localReal q J σ τ height (o.1.val + 1) ≤
      (DirichletLFunction.LogFreeDensity.occurrenceValue o).re := by
  classical
  cases localReal
  · exact hr
  apply Finset.min'_le
  exact
    Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨o, Finset.mem_filter.mpr ⟨ho, rfl, ht, hr⟩, rfl⟩)

/-- The measured cost is nondecreasing in the proposed height. Enlarging
the rectangle can only lower the minimum represented real part and raise the height term. -/
theorem narrowMeasuredCost_mono {q J d h H : ℕ} {σ τ : ℝ} (hd : 0 < d)
    (hτ : τ ∈ Set.Icc (17 / 30 : ℝ) (19 / 20)) (hh : h ≤ H) :
    narrowHeightCost (narrowChargedThreshold true q J σ τ (fun _ ↦ h) d) h d ≤
      narrowHeightCost (narrowChargedThreshold true q J σ τ (fun _ ↦ H) d) H d := by
  classical
  let lo := narrowChargedThreshold true q J σ τ (fun _ ↦ H) d
  let hi := narrowChargedThreshold true q J σ τ (fun _ ↦ h) d
  have hlo := (narrowChargedThreshold_mem true q J σ τ (fun _ ↦ H) d hτ).1
  have hsub : packetRealParts q J σ τ (fun _ ↦ h) d ⊆ packetRealParts q J σ τ (fun _ ↦ H) d := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · exact Finset.mem_insert.mpr (Or.inl hx)
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hoL, hoD, hoH, hoR⟩ := Finset.mem_filter.mp ho
    exact
      Finset.mem_insert_of_mem
        (Finset.mem_image.mpr
          ⟨o, Finset.mem_filter.mpr ⟨hoL, hoD, hoH.trans (Nat.cast_le.mpr hh), hoR⟩, rfl⟩)
  have hle : lo ≤ hi := by
    let F := packetRealParts q J σ τ (fun _ ↦ h) d
    let hn : F.Nonempty := ⟨19 / 20, Finset.mem_insert_self _ _⟩
    change lo ≤ F.min' hn
    exact Finset.min'_le _ _ (hsub (Finset.min'_mem F hn))
  apply
    (narrowHeightCost_anti ((by norm_num only : (1 : ℝ) / 2 ≤ 17 / 30).trans hlo) hle h hd).trans
  change narrowHeightCost lo h d ≤ narrowHeightCost lo H d
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  apply
    Real.rpow_le_rpow (zero_le_one.trans (le_max_left _ _)) _
      (one_div_nonneg.mpr ((by norm_num only : (0 : ℝ) ≤ 17 / 30).trans hlo))
  exact max_le_max_left _ (add_le_add_left (Nat.cast_le.mpr hh) _)

/-- Use the six fixed or budgeted height choices, with a seventh that tests
affordability at the measured real threshold of each candidate rectangle. -/
noncomputable def narrowProposedHeight (q J : ℕ) (σ E δ τ : ℝ) (m : Fin 7) (d : ℕ) : ℕ := by
  classical
    exact
    if hm : m.val < 6 then narrowCellHeight J δ ⟨m.val, hm⟩ (narrowHeightAllowance q J E) τ d
    else
      Nat.findGreatest
        (fun h ↦
          narrowHeightCost (narrowChargedThreshold true q J σ τ (fun _ ↦ h) d) h d ≤
            narrowHeightAllowance q J E)
        (min J (narrowPowerHeight δ d))

/-- Height selection stays inside the narrow power rectangle in every mode. -/
private theorem narrowProposedHeight_le (q J : ℕ) (σ E δ τ : ℝ) (m : Fin 7) (d : ℕ) :
    narrowProposedHeight q J σ E δ τ m d ≤ narrowPowerHeight δ d := by
  classical
  unfold narrowProposedHeight
  split
  · exact narrowCellHeight_le J δ _ _ _ d
  · exact (Nat.findGreatest_le _).trans (min_le_right _ _)

/-- Shrink the proposed height at each conductor to the ordinates in the ledger. -/
noncomputable abbrev narrowRepresentedHeight (q J : ℕ) (σ E δ : ℝ) (m : Fin 7) (k : Fin 383) :=
  let τ := leftHeightThreshold σ k
  representedHeight q J σ τ (narrowProposedHeight q J σ E δ τ m)

/-- The cell at one mesh threshold, charged at its height capped by the ledger height. -/
noncomputable abbrev narrowHeightCell {q : ℕ} (J : ℕ) (σ E δ : ℝ) (m : Fin 7) (k : Fin 383)
    (order : Fin 3 := 0) (localReal : Bool := false) :=
  let τ := leftHeightThreshold σ k
  let proposed := narrowProposedHeight q J σ E δ τ m
  let height := representedHeight q J σ τ proposed
  fun o ↦
  heightCostRegion (q := q) J σ τ E
    (fun d ↦ narrowHeightCost (narrowChargedThreshold localReal q J σ τ proposed d) (height d) d)
    height o order

/-- On the ledger, the represented height preserves the original cell and can lower its cost. -/
theorem narrowCell_of_proposedHeight {q J : ℕ} {σ E δ : ℝ} (m : Fin 7) (k : Fin 383)
    (hτ : 0 < leftHeightThreshold σ k)
    {o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q}
    (ho : o ∈ DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J)
    (hcell :
      heightCostRegion J σ (leftHeightThreshold σ k) E
        (fun d ↦
          narrowHeightCost (leftHeightThreshold σ k)
            (narrowProposedHeight q J σ E δ (leftHeightThreshold σ k) m d) d)
        (narrowProposedHeight q J σ E δ (leftHeightThreshold σ k) m) o) :
    narrowHeightCell J σ E δ m k 0 false o := by
  classical
  let τ := leftHeightThreshold σ k
  let height := narrowProposedHeight q J σ E δ τ m
  let height' := representedHeight q J σ τ height
  let A := heightPacketConductors q J σ τ height'
  let B := heightPacketConductors q J σ τ height
  have hAB : A ⊆ B := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hxL, hxD, hxH, hxR⟩ := Finset.mem_filter.mp hx
    exact
      Finset.mem_image.mpr
        ⟨x,
          Finset.mem_filter.mpr
            ⟨hxL, hxD, hxH.trans (Nat.cast_le.mpr (representedHeight_le ..)), hxR⟩,
          rfl⟩
  have hB : 0 ∉ B := by
    intro hz
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hz
    exact Nat.succ_ne_zero x.1.val hx
  have hcost (d : ℕ) (_ : d ∈ A) :
    narrowHeightCost τ (height' d) d ≤ narrowHeightCost τ (height d) d := by
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    apply Real.rpow_le_rpow (zero_le_one.trans (le_max_left _ _)) _ (one_div_nonneg.mpr hτ.le)
    exact max_le_max_left _ (add_le_add_left (Nat.cast_le.mpr (representedHeight_le ..)) _)
  have hnonneg (d : ℕ) : 0 ≤ narrowHeightCost τ (height d) d :=
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
      (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  exact
    ⟨occurrence_le_representedHeight ho hcell.1 hcell.2.2,
      hcell.2.1.trans (height_cost_cutoff_mono hAB hcost hnonneg hB), hcell.2.2⟩

/-- The ascending-conductor cell with measured real thresholds covers every
occurrence admitted by the same cell using the original mesh threshold. -/
theorem narrowCell_local_of_base {q J : ℕ} {σ E δ : ℝ} (hσ : 17 / 30 ≤ σ) (m : Fin 7) (k : Fin 383)
    {o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q}
    (hcell : narrowHeightCell J σ E δ m k 0 false o) : narrowHeightCell J σ E δ m k 0 true o := by
  classical
  let τ := leftHeightThreshold σ k
  let proposed := narrowProposedHeight q J σ E δ τ m
  let height := representedHeight q J σ τ proposed
  let A := heightPacketConductors q J σ τ height
  have hτ := leftHeightThreshold_mem hσ k
  have hcost (d : ℕ) (hd : d ∈ A) :
    narrowHeightCost (narrowChargedThreshold true q J σ τ proposed d) (height d) d ≤
      narrowHeightCost τ (height d) d :=
    narrowHeightCost_anti ((by norm_num only : (1 : ℝ) / 2 ≤ 17 / 30).trans hτ.1)
      (narrowChargedThreshold_ge q J σ τ proposed d hτ.2) _
      (Finset.mem_Icc.mp (heightPacketConductors_bounds q J σ τ height hd)).1
  have hnonneg (d : ℕ) : 0 ≤ narrowHeightCost τ (height d) d :=
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
      (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  have hA : 0 ∉ A := fun h ↦
    Nat.not_succ_le_zero _ (Finset.mem_Icc.mp (heightPacketConductors_bounds q J σ τ height h)).1
  exact
    ⟨hcell.1, hcell.2.1.trans (height_cost_cutoff_mono (fun _ h ↦ h) hcost hnonneg hA), hcell.2.2⟩

/-- Sample conductor powers for the raw narrow-window estimate. Small powers
keep the conductor cost low, while larger powers admit ordinates up to the
conductor itself whenever the actual conductor prefix fits the budget. -/
noncomputable def narrowHeightPower (m : Fin 20) : ℝ :=
  ![1 / 1000, 2 / 1000, 3 / 1000, 4 / 1000, 5 / 1000, 6 / 1000, 7 / 1000, 8 / 1000, 1 / 10000,
      1 / 2000, 1 / 100, 1 / 50, 1 / 25, 2 / 25, 4 / 25, 1 / 4, 8 / 25, 1 / 2, 3 / 4, 1]
    m

/-- Every sampled power is positive and at most one, as required by the raw count. -/
private theorem narrowHeightPower_bounds (m : Fin 20) :
    narrowHeightPower m ∈ Set.Ioc (0 : ℝ) 1 := by
  fin_cases m <;>
    norm_num only [narrowHeightPower, Set.mem_Ioc, Matrix.cons_val_zero', Matrix.cons_val_succ',
      and_self]

/-- A zero qualifies when some real-part threshold, height power and dyadic scale places it within
that cell's conductor budget. -/
noncomputable abbrev powerHeightDensityRegion {q : ℕ} (J : ℕ) (σ E : ℝ)
    (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) : Prop :=
  ∃ i : Fin 20 × Fin 7 × Fin 383 × Fin 3 × Bool,
    narrowHeightCell J σ E (narrowHeightPower i.1) i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 o

/-- A residual occurrence that fits a proposed narrow rectangle must exceed
the budget of the cost-ordered prefix in that rectangle. This exposes the
quantitative obstruction for each mesh cell of the remaining density input. -/
theorem cost_budget_lt_of_not_powerHeight {q J : ℕ} {σ E : ℝ}
    {o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q}
    (ho : o ∈ DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J)
    (hres : ¬powerHeightDensityRegion J σ E o) (i : Fin 20) (m : Fin 7) (k : Fin 383)
    (localReal : Bool)
    (ht :
      |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤
        narrowProposedHeight q J σ E (narrowHeightPower i) (leftHeightThreshold σ k) m
          (o.1.val + 1))
    (hr : leftHeightThreshold σ k ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re) :
    let τ := leftHeightThreshold σ k
    let proposed := narrowProposedHeight q J σ E (narrowHeightPower i) τ m
    let height := representedHeight q J σ τ proposed
    let A := heightPacketConductors q J σ τ height
    let cost := fun d ↦
      narrowHeightCost (narrowChargedThreshold localReal q J σ τ proposed d) (height d) d
    powerHeightBudget q J E < ∑ d ∈ A.filter (fun d ↦ cost d ≤ cost (o.1.val + 1)), cost d := by
  classical
  intro τ proposed height A cost
  apply lt_of_not_ge
  intro hbudget
  apply hres
  have hnonneg (d : ℕ) : 0 ≤ cost d :=
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
      (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  exact
    ⟨(i, m, k, 2, localReal),
      (heightCostRegion_iff_budget hnonneg).mpr
        ⟨occurrence_le_representedHeight ho ht hr, hbudget, hr⟩⟩

/-- Any residual occurrence in a proposed rectangle has a per-conductor cost
above the old uniform allowance. Compare the cumulative cost to the divisor count. -/
theorem narrow_cost_floor_of_residual {q J : ℕ} {σ E : ℝ}
    {o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q} (hq : 0 < q)
    (ho : o ∈ DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J)
    (hres : ¬powerHeightDensityRegion J σ E o) (i : Fin 20) (m : Fin 7) (k : Fin 383)
    (localReal : Bool)
    (ht :
      |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤
        narrowProposedHeight q J σ E (narrowHeightPower i) (leftHeightThreshold σ k) m
          (o.1.val + 1))
    (hr : leftHeightThreshold σ k ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re) :
    let τ := leftHeightThreshold σ k
    let proposed := narrowProposedHeight q J σ E (narrowHeightPower i) τ m
    let height := representedHeight q J σ τ proposed
    ((q : ℝ) * J) ^ E / (q : ℝ) ^ (1 / 100000000 : ℝ) <
      narrowHeightCost (narrowChargedThreshold localReal q J σ τ proposed (o.1.val + 1))
        (height (o.1.val + 1)) (o.1.val + 1) := by
  classical
  intro τ proposed height
  let A := heightPacketConductors q J σ τ height
  let cost := fun d ↦
    narrowHeightCost (narrowChargedThreshold localReal q J σ τ proposed d) (height d) d
  let B := A.filter (fun d ↦ cost d ≤ cost (o.1.val + 1))
  let t := ((q : ℝ) * J) ^ E / (q : ℝ) ^ (1 / 100000000 : ℝ)
  have hA : A ⊆ q.divisors := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hx).2.1, hq.ne'⟩
  have ht₀ : 0 ≤ t :=
    div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (Nat.cast_nonneg q) _)
  apply lt_of_not_ge
  intro hle
  have hsum : (∑ d ∈ B, cost d) ≤ (q.divisors.card : ℝ) * t := by
    calc
      _ ≤ ∑ _d ∈ B, t := Finset.sum_le_sum fun d hd ↦ (Finset.mem_filter.mp hd).2.trans hle
      _ = (B.card : ℝ) * t := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_card ((Finset.filter_subset _ _).trans hA))) ht₀
  exact
    (not_lt_of_ge (hsum.trans (le_max_right _ _)))
      (cost_budget_lt_of_not_powerHeight ho hres i m k localReal ht hr)

/-- A zero in any affordable integral rectangle belongs to the proved region,
even when no fixed dyadic height affords its conductor. -/
theorem powerHeight_of_affordable {q J h : ℕ} {σ E : ℝ}
    {o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q} (hq : 0 < q) (hσ : 17 / 30 ≤ σ)
    (ho : o ∈ DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J) (i : Fin 20) (k : Fin 383)
    (ht : |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ h) (hJ : h ≤ J)
    (hd : h ≤ narrowPowerHeight (narrowHeightPower i) (o.1.val + 1))
    (hr : leftHeightThreshold σ k ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re)
    (hB :
      narrowHeightCost (leftHeightThreshold σ k) h (o.1.val + 1) ≤ narrowHeightAllowance q J E) :
    powerHeightDensityRegion J σ E o := by
  classical
  by_contra hres
  let τ := leftHeightThreshold σ k
  let d := o.1.val + 1
  let height := narrowProposedHeight q J σ E (narrowHeightPower i) τ 5
  have hτ : 0 < τ :=
    (by norm_num only : (0 : ℝ) < 17 / 30).trans_le (leftHeightThreshold_mem hσ k).1
  have hfit : narrowHeightCost τ (height d) d ≤ narrowHeightAllowance q J E := by
    change
      narrowHeightCost τ
          (narrowCellHeight J (narrowHeightPower i) 5 (narrowHeightAllowance q J E) τ d) d ≤
        _
    simp only [narrowCellHeight]
    exact
      Nat.findGreatest_spec (P := fun x ↦ narrowHeightCost τ x d ≤ narrowHeightAllowance q J E)
        (le_min hJ hd) hB
  have him := ht.trans (Nat.cast_le.mpr (le_narrow_budget_height hJ hd hB))
  have hfloor := narrow_cost_floor_of_residual hq ho hres i 5 k false him hr
  have hle :
    narrowHeightCost τ (representedHeight q J σ τ height d) d ≤
      narrowHeightCost τ (height d) d := by
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    apply Real.rpow_le_rpow (zero_le_one.trans (le_max_left _ _)) _ (one_div_nonneg.mpr hτ.le)
    exact max_le_max_left _ (add_le_add_left (Nat.cast_le.mpr (representedHeight_le ..)) _)
  exact (not_lt_of_ge (hle.trans hfit)) hfloor

/-- The measured-threshold height choice covers a zero whenever some proposed
integral rectangle contains the zero and is affordable at its measured threshold. -/
theorem powerHeight_of_local_affordable {q J h : ℕ} {σ E : ℝ}
    {o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q} (hq : 0 < q) (hσ : 17 / 30 ≤ σ)
    (ho : o ∈ DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J) (i : Fin 20) (k : Fin 383)
    (ht : |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ h) (hJ : h ≤ J)
    (hd : h ≤ narrowPowerHeight (narrowHeightPower i) (o.1.val + 1))
    (hr : leftHeightThreshold σ k ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re)
    (hB :
      narrowHeightCost
          (narrowChargedThreshold true q J σ (leftHeightThreshold σ k) (fun _ ↦ h) (o.1.val + 1)) h
          (o.1.val + 1) ≤
        narrowHeightAllowance q J E) :
    powerHeightDensityRegion J σ E o := by
  classical
  by_contra hres
  let τ := leftHeightThreshold σ k
  let d := o.1.val + 1
  let proposed := narrowProposedHeight q J σ E (narrowHeightPower i) τ 6
  let cost := fun h ↦ narrowHeightCost (narrowChargedThreshold true q J σ τ (fun _ ↦ h) d) h d
  have heq :
    proposed d =
      Nat.findGreatest (fun h ↦ cost h ≤ narrowHeightAllowance q J E)
        (min J (narrowPowerHeight (narrowHeightPower i) d)) := by
    change narrowProposedHeight q J σ E (narrowHeightPower i) τ 6 d = _
    rw [narrowProposedHeight, dite_eq_right (by decide : ¬(6 : Fin 7).val < 6)]
  have hle : h ≤ proposed d := heq ▸ Nat.le_findGreatest (le_min hJ hd) hB
  have hfit : cost (proposed d) ≤ narrowHeightAllowance q J E := by
    rw [heq]
    exact
      Nat.findGreatest_spec (P := fun x ↦ cost x ≤ narrowHeightAllowance q J E) (le_min hJ hd) hB
  have hthreshold :
    narrowChargedThreshold true q J σ τ proposed d =
      narrowChargedThreshold true q J σ τ (fun _ ↦ proposed d) d := by
    rfl
  have hmem := narrowChargedThreshold_mem true q J σ τ proposed d (leftHeightThreshold_mem hσ k)
  have hcost :
    narrowHeightCost (narrowChargedThreshold true q J σ τ proposed d)
        (representedHeight q J σ τ proposed d) d ≤
      cost (proposed d) := by
    rw [show
        cost (proposed d) =
          narrowHeightCost (narrowChargedThreshold true q J σ τ proposed d) (proposed d) d
        from congrArg (fun ρ ↦ narrowHeightCost ρ (proposed d) d) hthreshold.symm]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    apply
      Real.rpow_le_rpow (zero_le_one.trans (le_max_left _ _)) _
        (one_div_nonneg.mpr ((by norm_num only : (0 : ℝ) ≤ 17 / 30).trans hmem.1))
    exact max_le_max_left _ (add_le_add_left (Nat.cast_le.mpr (representedHeight_le ..)) _)
  exact
    (not_lt_of_ge (hcost.trans hfit))
      (narrow_cost_floor_of_residual hq ho hres i 6 k true (ht.trans (Nat.cast_le.mpr hle)) hr)

/-- The cost of the smallest integral-height rectangle containing an occurrence,
using the least real part represented at its conductor in that rectangle. -/
noncomputable def narrowCeilCost {q : ℕ} (J : ℕ) (σ τ : ℝ)
    (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) : ℝ :=
  let h := ⌈|(DirichletLFunction.LogFreeDensity.occurrenceValue o).im|⌉₊
  let d := o.1.val + 1
  narrowHeightCost (narrowChargedThreshold true q J σ τ (fun _ ↦ h) d) h d

/-- The measured ceiling cost is at most the cost of counting at the mesh threshold. -/
theorem narrowCeilCost_le_mesh {q J : ℕ} {σ τ : ℝ}
    {o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q} (hτ₀ : 1 / 2 ≤ τ)
    (hτ₁ : τ ≤ 19 / 20) :
    narrowCeilCost J σ τ o ≤
      narrowHeightCost τ ⌈|(DirichletLFunction.LogFreeDensity.occurrenceValue o).im|⌉₊
        (o.1.val + 1) :=
  narrowHeightCost_anti hτ₀ (narrowChargedThreshold_ge q J σ τ _ _ hτ₁) _ (Nat.succ_pos _)

/-- A zero at integral ceiling below its conductor is already covered whenever
that ceiling fits the per-conductor allowance at any eligible mesh threshold. -/
theorem powerHeight_of_ceil_cost {q J : ℕ} {σ E : ℝ}
    {o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q} (hq : 0 < q) (hσ : 17 / 30 ≤ σ)
    (ho : o ∈ DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J) (k : Fin 383)
    (hr : leftHeightThreshold σ k ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re)
    (hd : ⌈|(DirichletLFunction.LogFreeDensity.occurrenceValue o).im|⌉₊ ≤ o.1.val)
    (hcost : narrowCeilCost J σ (leftHeightThreshold σ k) o ≤ narrowHeightAllowance q J E) :
    powerHeightDensityRegion J σ E o := by
  classical
  have hpower : narrowHeightPower (19 : Fin 20) = 1 := by rfl
  have hbound : o.1.val ≤ narrowPowerHeight (narrowHeightPower (19 : Fin 20)) (o.1.val + 1) := by
    rw [narrowPowerHeight, hpower, Real.rpow_one, Nat.cast_add, Nat.cast_one]
    exact Nat.le_floor (by linarith only)
  exact
    powerHeight_of_local_affordable hq hσ ho 19 k (Nat.le_ceil _)
      (Nat.ceil_le.mpr (DirichletLFunction.LogFreeDensity.occurrence_height_le ho))
      (hd.trans hbound) hr hcost

/-- A residual occurrence must have its integral ceiling at least the conductor
or exceed the allowance at every mesh threshold below its real part. -/
abbrev NarrowResidualGeometry {q : ℕ} (J : ℕ) (σ E : ℝ)
    (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) : Prop :=
  let h := ⌈|(DirichletLFunction.LogFreeDensity.occurrenceValue o).im|⌉₊
  o.1.val < h ∨
    ∀ k : Fin 383,
      leftHeightThreshold σ k ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re →
        narrowHeightAllowance q J E < narrowCeilCost J σ (leftHeightThreshold σ k) o

/-- The complement of the power-height region satisfies the explicit residual geometry. -/
theorem narrowResidualGeometry_of_not_powerHeight {q J : ℕ} {σ E : ℝ}
    {o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q} (hq : 0 < q) (hσ : 17 / 30 ≤ σ)
    (ho : o ∈ DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J)
    (hres : ¬powerHeightDensityRegion J σ E o) : NarrowResidualGeometry J σ E o := by
  by_cases h : o.1.val < ⌈|(DirichletLFunction.LogFreeDensity.occurrenceValue o).im|⌉₊
  · exact Or.inl h
  exact
    Or.inr
      (fun k hr ↦
        lt_of_not_ge (fun hc ↦ hres (powerHeight_of_ceil_cost hq hσ ho k hr (le_of_not_gt h) hc)))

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

/-- Sum admissible height costs over divisors of q using a packet-level count. -/
private theorem smooth_height_prefix_of_count (height : ℕ → ℕ → ℝ → ℝ → ℕ → ℕ) (τ : ℝ → ℝ)
    (cost : ℕ → ℕ → ℝ → ℝ → ℕ → ℝ) (lo : ℝ) (order : Fin 3) {C : ℝ} (hC : 1 ≤ C)
    (hnonneg : ∀ q J σ E d, 0 ≤ cost q J σ E d)
    (hc :
      ∀ (q J : ℕ) (σ E : ℝ),
        lo ≤ σ →
          ∀ S : Finset (DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q),
            S ⊆ DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J →
              (∀ o ∈ S, τ σ ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re) →
              (∀ o ∈ S,
                |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤
                  height q J σ E (o.1.val + 1)) →
              (S.card : ℝ) ≤ ∑ i ∈ S.image Sigma.fst, C * cost q J σ E (i.val + 1)) :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {q J : ℕ} {σ E : ℝ},
          0 < q →
            2 ≤ J →
            lo ≤ σ →
            (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                      (fun o ↦ o.1.val + 1 ∣ q)).filter
                  (fun o ↦
                    heightCostRegion J σ (τ σ) E (cost q J σ E) (height q J σ E) o order)).card ≤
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
      (fun o ↦ heightCostRegion J σ (τ σ) E (cost q J σ E) (height q J σ E) o order)
  let I := S.image Sigma.fst
  have hS : S ⊆ DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hq₀ : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hX : 0 < X := mul_pos hq₀ (Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le hJ))
  let A := heightPacketConductors q J σ (τ σ) (height q J σ E)
  let rank := heightCostRank order q A (cost q J σ E)
  have hA (d : ℕ) (hd : d ∈ A) : 0 < rank d := by
    obtain ⟨o, _, he⟩ := Finset.mem_image.mp hd
    exact heightCostRank_pos order hd (he ▸ Nat.succ_pos _) (he ▸ o.1.isLt)
  have hI :
    (∑ i ∈ I, cost q J σ E (i.val + 1)) ≤
      heightCostPrefix A (cost q J σ E) (heightCostCutoff q J A (cost q J σ E) E rank) rank := by
    have hi : Set.InjOn (fun i : Fin q ↦ i.val + 1) I := fun _ _ _ _ h ↦
      Fin.ext (Nat.add_right_cancel h)
    have hs :
      I.image (fun i ↦ i.val + 1) ⊆
        A.filter (fun d ↦ rank d ≤ heightCostCutoff q J A (cost q J σ E) E rank) := by
      intro d hm
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨ho', him, hle, hre⟩ := Finset.mem_filter.mp ho
      obtain ⟨hoLedger, hdvd⟩ := Finset.mem_filter.mp ho'
      exact
        Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨o, Finset.mem_filter.mpr ⟨hoLedger, hdvd, him, hre⟩, rfl⟩, hle⟩
    rw [← Finset.sum_image hi (f := cost q J σ E)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun d _ _ ↦ hnonneg q J σ E d)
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
    hc q J σ E hσ S hS (fun _ ho ↦ (Finset.mem_filter.mp ho).2.2.2)
      (fun _ ho ↦ (Finset.mem_filter.mp ho).2.1)
  calc
    _ ≤ _ := hcount
    _ = C * (∑ i ∈ I, cost q J σ E (i.val + 1)) := by rw [Finset.mul_sum]
    _ ≤ C * powerHeightBudget q J E :=
      mul_le_mul_of_nonneg_left (hI.trans (height_cost_cutoff_le q J A (cost q J σ E) E rank hA))
        (zero_le_one.trans hC)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hbudget (zero_le_one.trans hC)).trans_eq (by rw [mul_assoc])

/-- Sum the individually admissible height packets over the divisors of q. -/
private theorem smooth_height_prefix (height : ℕ → ℕ → ℝ → ℝ → ℕ → ℕ) (τ : ℝ → ℝ)
    (threshold : ℕ → ℕ → ℝ → ℝ → ℕ → ℝ) (cost : ℕ → ℕ → ℝ → ℝ → ℕ → ℝ) (lo : ℝ) (order : Fin 3)
    {C : ℝ} (hC : 1 ≤ C) (hnonneg : ∀ q J σ E d, 0 ≤ cost q J σ E d)
    (hr :
      ∀ (q J : ℕ) (σ E : ℝ) (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q),
        o ∈ DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J →
          |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤
            height q J σ E (o.1.val + 1) →
          τ σ ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re →
          threshold q J σ E (o.1.val + 1) ≤
            (DirichletLFunction.LogFreeDensity.occurrenceValue o).re)
    (hc :
      ∀ (q J : ℕ) (i : Fin q) (σ E : ℝ),
        lo ≤ σ →
          DirichletLFunction.LogFreeDensity.primitiveHeightZeros q i (threshold q J σ E (i.val + 1))
              (height q J σ E (i.val + 1)) ≤
            C * cost q J σ E (i.val + 1)) :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {q J : ℕ} {σ E : ℝ},
          0 < q →
            2 ≤ J →
            lo ≤ σ →
            (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                      (fun o ↦ o.1.val + 1 ∣ q)).filter
                  (fun o ↦
                    heightCostRegion J σ (τ σ) E (cost q J σ E) (height q J σ E) o order)).card ≤
              K * ((q : ℝ) * J) ^ E := by
  classical
  apply smooth_height_prefix_of_count height τ cost lo order hC hnonneg
  intro q J σ E hσ S hS hreal him
  have hcount :=
    DirichletLFunction.LogFreeDensity.packet_card_le_local_rectangles
      (fun i ↦ threshold q J σ E (i.val + 1)) (fun i ↦ height q J σ E (i.val + 1)) S hS
      (fun o ho ↦ hr q J σ E o (hS ho) (him o ho) (hreal o ho)) him
  exact hcount.trans (Finset.sum_le_sum fun i _ ↦ hc q J i σ E hσ)

/-- Apply the left-strip estimate at one threshold of the mesh. -/
private theorem smooth_power_height_cell {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (m : Fin 7)
    (k : Fin 383) (order : Fin 3) (localReal : Bool) :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {q J : ℕ} {σ E : ℝ},
          0 < q →
            2 ≤ J →
            17 / 30 ≤ σ →
            (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                      (fun o ↦ o.1.val + 1 ∣ q)).filter
                  (narrowHeightCell J σ E δ m k order localReal)).card ≤
              K * ((q : ℝ) * J) ^ E := by
  obtain ⟨C, hC, hc⟩ := DirichletLFunction.LogFreeDensity.primitive_left_height_actual_bound
  let threshold := fun q J σ E d ↦
    narrowChargedThreshold localReal q J σ (leftHeightThreshold σ k)
      (narrowProposedHeight q J σ E δ (leftHeightThreshold σ k) m) d
  apply
    smooth_height_prefix (fun q J σ E ↦ narrowRepresentedHeight q J σ E δ m k)
      (fun σ ↦ leftHeightThreshold σ k) threshold
      (fun q J σ E d ↦
        narrowHeightCost (threshold q J σ E d) (narrowRepresentedHeight q J σ E δ m k d) d)
      (17 / 30) order hC
      (fun _ _ _ _ d ↦
        mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
          (Real.rpow_nonneg (Nat.cast_nonneg d) _))
  · intro q J σ E o ho ht hr
    exact
      narrowChargedThreshold_le localReal ho (ht.trans (Nat.cast_le.mpr (representedHeight_le ..)))
        hr
  intro q J i σ E hσ
  have hmem :=
    narrowChargedThreshold_mem localReal q J σ (leftHeightThreshold σ k)
      (narrowProposedHeight q J σ E δ (leftHeightThreshold σ k) m) (i.val + 1)
      (leftHeightThreshold_mem hσ k)
  have hpow := Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.succ_pos i.val)) hδ.le
  have ht : (narrowPowerHeight δ (i.val + 1) : ℝ) + 1 / 5 ≤ ((i.val + 1 : ℕ) : ℝ) ^ δ :=
    (le_sub_iff_add_le).mp (Nat.floor_le (by linarith only [hpow]))
  have hd := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.succ_pos i.val)) hδ₁
  rw [Real.rpow_one] at hd
  have hcap :
    (narrowRepresentedHeight q J σ E δ m k (i.val + 1) : ℝ) ≤
      (narrowPowerHeight δ (i.val + 1) : ℝ) :=
    Nat.cast_le.mpr ((representedHeight_le ..).trans (narrowProposedHeight_le q J σ E δ _ m _))
  exact hc q i _ _ hmem.1 hmem.2 (Nat.cast_nonneg _) ((add_le_add_left hcap _).trans (ht.trans hd))

/-- An element of any indexed cell belongs to the finite union. -/
private theorem mem_union_of_cell {ι α : Type*} [Fintype ι] [DecidableEq α] (U : ι → Finset α)
    {o : α} (h : ∃ k, o ∈ U k) : o ∈ Finset.univ.biUnion U := by
  obtain ⟨k, hk⟩ := h
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hk⟩

set_option maxRecDepth 4096 in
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
  have hc (i : Fin 20 × Fin 7 × Fin 383 × Fin 3 × Bool) :=
    smooth_power_height_cell (narrowHeightPower_bounds i.1).1 (narrowHeightPower_bounds i.1).2 i.2.1
      i.2.2.1 i.2.2.2.1 i.2.2.2.2
  choose K hK using hc
  refine
    ⟨∑ k, K k, Finset.sum_pos (fun k _ ↦ (hK k).1) ⟨(0, 0, 0, 0, false), Finset.mem_univ _⟩, ?_⟩
  intro q J σ E hq hJ hσ
  let S :=
    (DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter (fun o ↦ o.1.val + 1 ∣ q)
  let U (i : Fin 20 × Fin 7 × Fin 383 × Fin 3 × Bool) :=
    S.filter (narrowHeightCell J σ E (narrowHeightPower i.1) i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2)
  have hsub : S.filter (powerHeightDensityRegion J σ E) ⊆ Finset.univ.biUnion U := by
    intro o ho
    have hm := Finset.mem_filter.mp ho
    have hr : ∃ k, o ∈ U k := by
      have hregion := hm.2
      unfold powerHeightDensityRegion at hregion
      obtain ⟨k, hk⟩ := hregion
      exact ⟨k, Finset.mem_filter.mpr ⟨hm.1, hk⟩⟩
    exact mem_union_of_cell U hr
  have hcard :
    ((S.filter (powerHeightDensityRegion J σ E)).card : ℝ) ≤
      ∑ i : Fin 20 × Fin 7 × Fin 383 × Fin 3 × Bool, ((U i).card : ℝ) := by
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
    smooth_height_prefix (fun _ _ σ _ ↦ initialDivisorHeight σ) initialHeightThreshold
      (fun _ _ σ _ _ ↦ initialHeightThreshold σ) (fun _ _ σ _ d ↦ (d : ℝ) ^ initialHeightExponent σ)
      (17 / 30) 0 (hC.trans (le_max_left C A))
      (fun _ _ _ _ d ↦ Real.rpow_nonneg (Nat.cast_nonneg d) _) (fun _ _ _ _ _ _ _ hr ↦ hr)
  intro q _ i σ _ _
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

/-- The linear Jensen cost at a single conductor and positive integral height.
The primitive character count is retained in the cost. -/
noncomputable def linearHeightCost (d h : ℕ) : ℝ :=
  (DirichletLFunction.LogFreeDensity.primitiveHeightCharacterCount d : ℝ) * (h : ℝ) *
    Real.log (max 2 ((d : ℝ) * (4 * h + 15)))

/-- The least represented real part in the linear-height rectangle, clipped to
the strip where the sharp coefficient is available. -/
noncomputable abbrev linearChargedThreshold (q J : ℕ) (σ : ℝ) (d h : ℕ) : ℝ :=
  narrowChargedThreshold true q J σ (min σ (19 / 20)) (fun _ ↦ h) d

/-- Retain the real-strip Jensen coefficient, normalized to the left-strip
coefficient five so that the common budget and prefactor are unchanged. -/
noncomputable def linearChargedCost (q J : ℕ) (σ : ℝ) (d h : ℕ) : ℝ :=
  (productHeightFactor (linearChargedThreshold q J σ d h) / 5) * linearHeightCost d h

/-- The linear-height cost is nonnegative. -/
private theorem linearHeightCost_nonneg (d h : ℕ) : 0 ≤ linearHeightCost d h :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (product_log_nonneg _)

/-- The charged cost is nonnegative and never larger than the left-strip cost. -/
theorem linearChargedCost_bounds (q J : ℕ) (σ : ℝ) (d h : ℕ) :
    0 ≤ linearChargedCost q J σ d h ∧ linearChargedCost q J σ d h ≤ linearHeightCost d h := by
  have hf := productHeightFactor_mem (linearChargedThreshold q J σ d h)
  have hh := linearHeightCost_nonneg d h
  exact
    ⟨mul_nonneg (div_nonneg hf.1 (by norm_num only)) hh,
      mul_le_of_le_one_left hh ((div_le_one (by norm_num only)).mpr hf.2)⟩

/-- At heights below the conductor use the cheaper of the narrow-window
and linear Jensen costs. The linear estimate also admits all larger heights. -/
noncomputable def hybridHeightCost (q J : ℕ) (σ : ℝ) (d h : ℕ) : ℝ :=
  if h < d then
    min (linearChargedCost q J σ d h) (narrowHeightCost (linearChargedThreshold q J σ d h) h d)
  else linearChargedCost q J σ d h

/-- Combining the two estimates preserves nonnegativity and lowers the linear cost. -/
theorem hybridHeightCost_bounds (q J : ℕ) (σ : ℝ) (d h : ℕ) :
    0 ≤ hybridHeightCost q J σ d h ∧ hybridHeightCost q J σ d h ≤ linearChargedCost q J σ d h := by
  have hl := (linearChargedCost_bounds q J σ d h).1
  have hn : 0 ≤ narrowHeightCost (linearChargedThreshold q J σ d h) h d :=
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
      (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  unfold hybridHeightCost
  split
  · exact ⟨le_min hl hn, min_le_left _ _⟩
  · exact ⟨hl, le_rfl⟩

/-- Choose the largest integral height fitting the per-conductor allowance.
Use at least one for the linear-height Jensen bound. -/
noncomputable def hybridBudgetHeight (q J d : ℕ) (σ E : ℝ) : ℕ := by
  classical
    exact
    max 1 (Nat.findGreatest (fun h ↦ hybridHeightCost q J σ d h ≤ narrowHeightAllowance q J E) J)

/-- The hybrid cell applies even when the height exceeds its conductor. -/
noncomputable abbrev hybridHeightDensityRegion {q : ℕ} (J : ℕ) (σ E : ℝ)
    (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) : Prop :=
  heightCostRegion J σ (min σ (19 / 20)) E
    (fun d ↦ hybridHeightCost q J σ d (hybridBudgetHeight q J d σ E))
    (fun d ↦ hybridBudgetHeight q J d σ E) o 2

open Classical in
/-- An affordable positive height belongs to the cost prefix. Select the largest affordable
height and bound the cost of every preceding divisor by the same allowance. -/
private theorem heightCost_of_affordable {q J h : ℕ} {σ E : ℝ}
    {o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q} (charge : ℕ → ℕ → ℝ)
    (hnonneg : ∀ d h, 0 ≤ charge d h) (hq : 0 < q) (hh : 0 < h) (hJ : h ≤ J)
    (ht : |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ h)
    (hr : min σ (19 / 20) ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re)
    (hfit : charge (o.1.val + 1) h ≤ narrowHeightAllowance q J E) :
    let height d := max 1 (Nat.findGreatest (fun h ↦ charge d h ≤ narrowHeightAllowance q J E) J)
    heightCostRegion J σ (min σ (19 / 20)) E (fun d ↦ charge d (height d)) height o 2 := by
  classical
  let height d := max 1 (Nat.findGreatest (fun h ↦ charge d h ≤ narrowHeightAllowance q J E) J)
  let cost := fun d ↦ charge d (height d)
  let A := heightPacketConductors q J σ (min σ (19 / 20)) height
  let d := o.1.val + 1
  let B := A.filter (fun b ↦ cost b ≤ cost d)
  let t := narrowHeightAllowance q J E
  let H := Nat.findGreatest (fun j ↦ charge d j ≤ t) J
  have hle : h ≤ H := Nat.le_findGreatest hJ hfit
  have he : height d = H := max_eq_right (hh.trans_le hle)
  have hcost : cost d ≤ t := by
    change charge d (height d) ≤ t
    rw [he]
    exact Nat.findGreatest_spec (P := fun j ↦ charge d j ≤ t) hJ hfit
  have hA : A ⊆ q.divisors := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hx).2.1, hq.ne'⟩
  have ht₀ : 0 ≤ t :=
    div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (Nat.cast_nonneg q) _)
  have hsum : (∑ b ∈ B, cost b) ≤ (q.divisors.card : ℝ) * t := by
    calc
      _ ≤ ∑ _b ∈ B, t := Finset.sum_le_sum fun b hb ↦ (Finset.mem_filter.mp hb).2.trans hcost
      _ = (B.card : ℝ) * t := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_card ((Finset.filter_subset _ _).trans hA))) ht₀
  have hcost₀ (b : ℕ) : 0 ≤ cost b := hnonneg b (height b)
  have hheight : h ≤ height d := by
    rw [he]; exact hle
  exact
    (heightCostRegion_iff_budget hcost₀).mpr
      ⟨ht.trans (Nat.cast_le.mpr hheight), hsum.trans (le_max_right _ _), hr⟩

/-- Any positive integral height affordable under the combined cost certifies
admission to the hybrid height region, without a conductor-relative height limit. -/
theorem hybridHeight_of_affordable {q J h : ℕ} {σ E : ℝ}
    {o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q} (hq : 0 < q) (hh : 0 < h)
    (hJ : h ≤ J) (ht : |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ h)
    (hr : min σ (19 / 20) ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re)
    (hfit : hybridHeightCost q J σ (o.1.val + 1) h ≤ narrowHeightAllowance q J E) :
    hybridHeightDensityRegion J σ E o :=
  heightCost_of_affordable (hybridHeightCost q J σ)
    (fun d h ↦ (hybridHeightCost_bounds q J σ d h).1) hq hh hJ ht hr hfit

/-- The adaptive hybrid-height cell pays for its zero count at the common target power. -/
private theorem smooth_hybrid_height_region :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {q J : ℕ} {σ E : ℝ},
          0 < q →
            2 ≤ J →
            17 / 30 ≤ σ →
            (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                      (fun o ↦ o.1.val + 1 ∣ q)).filter
                  (hybridHeightDensityRegion J σ E)).card ≤
              K * ((q : ℝ) * J) ^ E := by
  obtain ⟨D, hD, hDcount⟩ := DirichletLFunction.LogFreeDensity.primitive_left_height_actual_bound
  let C : ℝ := max D (5 / Real.log (30 / 29))
  have hC : 1 ≤ C := hD.trans (le_max_left _ _)
  apply
    smooth_height_prefix (fun q J σ E d ↦ hybridBudgetHeight q J d σ E) (fun σ ↦ min σ (19 / 20))
      (fun q J σ E d ↦ linearChargedThreshold q J σ d (hybridBudgetHeight q J d σ E))
      (fun q J σ E d ↦ hybridHeightCost q J σ d (hybridBudgetHeight q J d σ E)) (17 / 30) 2 hC
  · exact fun q J σ E d ↦ (hybridHeightCost_bounds q J σ d (hybridBudgetHeight q J d σ E)).1
  · intro q J σ E o ho ht hr
    exact narrowChargedThreshold_le true ho ht hr
  intro q J i σ E hσ
  let d := i.val + 1
  let h := hybridBudgetHeight q J d σ E
  let τ := linearChargedThreshold q J σ d h
  have hpos : 0 < h := zero_lt_one.trans_le (le_max_left _ _)
  have hm : min σ (19 / 20) ∈ Set.Icc (17 / 30 : ℝ) (19 / 20) :=
    ⟨le_min hσ (by norm_num only), min_le_right _ _⟩
  have hτ := narrowChargedThreshold_mem true q J σ (min σ (19 / 20)) (fun _ ↦ h) d hm
  have hl := primitive_height_by_factor i (J := h) hτ.1 (hτ.2.trans (by norm_num only)) hpos
  have hlin :
    DirichletLFunction.LogFreeDensity.primitiveHeightZeros q i τ h ≤
      C * linearChargedCost q J σ d h := by
    refine hl.trans ?_
    change
      (DirichletLFunction.LogFreeDensity.primitiveHeightCharacterCount d : ℝ) *
          (productHeightFactor τ * (h : ℝ) *
            (Real.log (max 2 ((d : ℝ) * (4 * h + 15))) / Real.log (30 / 29))) ≤
        C * linearChargedCost q J σ d h
    calc
      _ = (5 / Real.log (30 / 29)) * linearChargedCost q J σ d h := by
        unfold linearChargedCost linearHeightCost
        change _ = (5 / Real.log (30 / 29)) * ((productHeightFactor τ / 5) * _)
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (linearChargedCost_bounds q J σ d h).1
  change
    DirichletLFunction.LogFreeDensity.primitiveHeightZeros q i τ h ≤ C * hybridHeightCost q J σ d h
  unfold hybridHeightCost
  split
  · rename_i hd
    rw [mul_min_of_nonneg _ _ (zero_le_one.trans hC)]
    refine le_min hlin ?_
    have hcast : (h : ℝ) + 1 ≤ d := by exact_mod_cast Nat.succ_le_of_lt hd
    have hn :
      DirichletLFunction.LogFreeDensity.primitiveHeightZeros q i τ h ≤ D * narrowHeightCost τ h d :=
      hDcount q i τ h hτ.1 hτ.2 (Nat.cast_nonneg _) (by linarith only [hcast])
    exact
      hn.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
            (Real.rpow_nonneg (Nat.cast_nonneg d) _)))
  · exact hlin

/-- The ambient ledger occurrences in the charged rectangle at a candidate height. -/
private noncomputable def labelHeightPacket (q J : ℕ) (σ : ℝ) (d h : ℕ) :
    Finset (DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) := by
  classical
    exact
    (DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
      (fun o ↦
        o.1.val + 1 = d ∧
          |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ h ∧
          linearChargedThreshold q J σ d h ≤
            (DirichletLFunction.LogFreeDensity.occurrenceValue o).re)

/-- Count the distinct primitive character labels represented in a candidate rectangle. -/
noncomputable def labelHeightCount (q J : ℕ) (σ : ℝ) (d h : ℕ) : ℕ :=
  (DirichletLFunction.LogFreeDensity.representedLabels (labelHeightPacket q J σ d h)).card

/-- The Jensen cost at a candidate height, normalized by the common factor
`5 / log (30 / 29)` and charged only to characters represented in the rectangle. -/
noncomputable def labelHeightCost (q J : ℕ) (σ : ℝ) (d h : ℕ) : ℝ :=
  (labelHeightCount q J σ d h : ℝ) *
    ((productHeightFactor (linearChargedThreshold q J σ d h) / 5) * (h : ℝ) *
      Real.log (max 2 ((d : ℝ) * (4 * h + 15))))

/-- The represented-character count and all factors of its cost are nonnegative. -/
private theorem labelHeightCost_nonneg (q J : ℕ) (σ : ℝ) (d h : ℕ) :
    0 ≤ labelHeightCost q J σ d h := by
  unfold labelHeightCost
  exact
    mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg
        (mul_nonneg (div_nonneg (productHeightFactor_mem _).1 (by norm_num only))
          (Nat.cast_nonneg _))
        (product_log_nonneg _))

/-- At the same conductor and height, the represented-character charge
is at most the charge for the full primitive nonprincipal family. -/
theorem labelHeightCost_le_linear {q : ℕ} (i : Fin q) (J : ℕ) (σ : ℝ) (h : ℕ) :
    labelHeightCost q J σ (i.val + 1) h ≤ linearChargedCost q J σ (i.val + 1) h := by
  classical
  let S := labelHeightPacket q J σ (i.val + 1) h
  have hS : S ⊆ DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J := Finset.filter_subset _ _
  have hi (o) (ho : o ∈ S) : o.1 = i := Fin.ext (Nat.add_right_cancel (Finset.mem_filter.mp ho).2.1)
  have hc := DirichletLFunction.LogFreeDensity.representedLabels_card_le_primitive i S hS hi
  let f := productHeightFactor (linearChargedThreshold q J σ (i.val + 1) h) / 5
  let b := Real.log (max 2 ((↑(i.val + 1) : ℝ) * (4 * h + 15)))
  have hfb : 0 ≤ f * (h : ℝ) * b :=
    mul_nonneg
      (mul_nonneg (div_nonneg (productHeightFactor_mem _).1 (by norm_num only)) (Nat.cast_nonneg _))
      (product_log_nonneg _)
  calc
    _ ≤
        (DirichletLFunction.LogFreeDensity.primitiveHeightCharacterCount (i.val + 1) : ℝ) *
          (f * (h : ℝ) * b) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hfb
    _ = _ := by
      unfold linearChargedCost linearHeightCost f b; ring

/-- Choose the largest height fitting the allowance charged to the represented labels.
Retain height one as the minimum required by the analytic count. -/
noncomputable def labelBudgetHeight (q J : ℕ) (σ E : ℝ) (d : ℕ) : ℕ := by
  classical
    exact
    max 1 (Nat.findGreatest (fun h ↦ labelHeightCost q J σ d h ≤ narrowHeightAllowance q J E) J)

/-- Any height affordable at the full linear Jensen cost also fits the
represented-label height search at the same allowance. -/
theorem le_labelBudgetHeight_of_linear {q J h : ℕ} (i : Fin q) {σ E : ℝ} (hJ : h ≤ J)
    (hfit : linearChargedCost q J σ (i.val + 1) h ≤ narrowHeightAllowance q J E) :
    h ≤ labelBudgetHeight q J σ E (i.val + 1) := by
  classical
    exact
    (Nat.le_findGreatest hJ ((labelHeightCost_le_linear i J σ h).trans hfit)).trans
      (le_max_right _ _)

/-- Select a prefix of the divisor rectangles priced by represented character counts. -/
noncomputable abbrev labelHeightRegion {q : ℕ} (J : ℕ) (σ E : ℝ)
    (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) : Prop :=
  heightCostRegion J σ (min σ (19 / 20)) E
    (fun d ↦ labelHeightCost q J σ d (labelBudgetHeight q J σ E d)) (labelBudgetHeight q J σ E) o 2

/-- An affordable height also qualifies when the cost counts only represented characters. -/
theorem labelHeight_of_affordable {q J h : ℕ} {σ E : ℝ}
    {o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q} (hq : 0 < q) (hh : 0 < h)
    (hJ : h ≤ J) (ht : |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im| ≤ h)
    (hr : min σ (19 / 20) ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re)
    (hfit : labelHeightCost q J σ (o.1.val + 1) h ≤ narrowHeightAllowance q J E) :
    labelHeightRegion J σ E o :=
  heightCost_of_affordable (labelHeightCost q J σ) (labelHeightCost_nonneg q J σ) hq hh hJ ht hr
    hfit

/-- Sum the label-priced rectangles in the selected prefix at the common target power.
The represented-label bound applies to the selected zero packet, while the
height and prefix use costs measured in the candidate rectangles. -/
theorem smooth_label_height_region :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {q J : ℕ} {σ E : ℝ},
          0 < q →
            2 ≤ J →
            17 / 30 ≤ σ →
            (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                      (fun o ↦ o.1.val + 1 ∣ q)).filter
                  (labelHeightRegion J σ E)).card ≤
              K * ((q : ℝ) * J) ^ E := by
  classical
  have hlog : 0 < Real.log (30 / 29 : ℝ) := Real.log_pos (by norm_num only)
  have hscale : (1 : ℝ) ≤ 5 / Real.log (30 / 29) := by
    apply (le_div_iff₀ hlog).mpr
    rw [one_mul]
    exact
      (Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 30 / 29)).trans (by norm_num only)
  apply
    smooth_height_prefix_of_count labelBudgetHeight (fun σ ↦ min σ (19 / 20))
      (fun q J σ E d ↦ labelHeightCost q J σ d (labelBudgetHeight q J σ E d)) (17 / 30) 2 hscale
  · exact fun q J σ E d ↦ labelHeightCost_nonneg q J σ d (labelBudgetHeight q J σ E d)
  intro q J σ E hσ S hS hreal him
  let T (i : Fin q) := labelBudgetHeight q J σ E (i.val + 1)
  let τ (i : Fin q) := linearChargedThreshold q J σ (i.val + 1) (T i)
  have hre (o) (ho : o ∈ S) : τ o.1 ≤ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re :=
    narrowChargedThreshold_le true (hS ho) (him o ho) (hreal o ho)
  refine
    DirichletLFunction.LogFreeDensity.packet_height_of_ambient_cost τ T S
      (fun i ↦ labelHeightPacket q J σ (i.val + 1) (T i)) ?_ hS hre him ?_ ?_ _ ?_
  · intro i _ o ho
    obtain ⟨hoS, he⟩ := Finset.mem_filter.mp ho
    exact
      Finset.mem_filter.mpr
        ⟨hS hoS, congrArg (fun j : Fin q ↦ j.val + 1) he, he ▸ him o hoS, he ▸ hre o hoS⟩
  · intro i _
    have hm : min σ (19 / 20) ∈ Set.Icc (17 / 30 : ℝ) (19 / 20) :=
      ⟨le_min hσ (by norm_num only), min_le_right _ _⟩
    have hτ := narrowChargedThreshold_mem true q J σ _ (fun _ ↦ T i) (i.val + 1) hm
    exact ⟨hτ.1, hτ.2.trans (by norm_num only)⟩
  · exact fun i _ ↦ zero_lt_one.trans_le (le_max_left _ _)
  · intro i _
    unfold labelHeightCost labelHeightCount
    apply le_of_eq
    change _ = (5 / Real.log (30 / 29)) * (_ * ((productHeightFactor (τ i) / 5) * (T i : ℝ) * _))
    ring

/-- Combine the family rectangle and the divisor-supported regions. -/
noncomputable abbrev smallDensityRegionCore {q : ℕ} (J : ℕ) (σ e E : ℝ)
    (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) : Prop :=
  familyBudgetRegion J σ E o ∨
    productDensityRegion J σ e E o ∨
    (powerHeightDensityRegion J σ E o ∨
      (initialHeightDensityRegion J σ E o ∨
        (hybridHeightDensityRegion J σ E o ∨ labelHeightRegion J σ E o)))

/-- Score a measured family rectangle by how many zeros it adds outside the core region. -/
noncomputable def familyMarginalCount (q J : ℕ) (σ e E τ : ℝ) : ℕ := by
  classical
    exact
    ((familyBudgetLedger q J σ).filter
        (fun o ↦ ¬smallDensityRegionCore J σ e E o ∧ familyBudgetRectangle J τ E o)).card

/-- Choose one extra rectangle maximizing the coverage of the remaining ledger. -/
noncomputable def familyMarginalThreshold (q J : ℕ) (σ e E : ℝ) : ℝ := by
  classical
    exact
    (Finset.exists_max_image (familyMeasuredThresholds q J σ) (familyMarginalCount q J σ e E)
        ⟨σ, Finset.mem_insert_self _ _⟩).choose

/-- The selected extra rectangle covers at least as many residual zeros as
any other candidate at the same budget. -/
theorem familyMarginalThreshold_spec (q J : ℕ) (σ e E : ℝ) :
    familyMarginalThreshold q J σ e E ∈ familyMeasuredThresholds q J σ ∧
      ∀ τ ∈ familyMeasuredThresholds q J σ,
        familyMarginalCount q J σ e E τ ≤
          familyMarginalCount q J σ e E (familyMarginalThreshold q J σ e E) := by
  classical
    exact
    (Finset.exists_max_image (familyMeasuredThresholds q J σ) (familyMarginalCount q J σ e E)
        ⟨σ, Finset.mem_insert_self _ _⟩).choose_spec

/-- The proved region is the union of the core and the maximum-marginal rectangle. -/
noncomputable abbrev smallDensityRegion {q : ℕ} (J : ℕ) (σ e E : ℝ)
    (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) : Prop :=
  smallDensityRegionCore J σ e E o ∨ familyBudgetRectangle J (familyMarginalThreshold q J σ e E) E o

/-- The optimal marginal count is exactly the number of ledger occurrences removed
from the core residual by the extra rectangle. -/
theorem familyMarginal_count_split (q J : ℕ) (σ e E : ℝ) :
    let S := familyBudgetLedger q J σ
    familyMarginalCount q J σ e E (familyMarginalThreshold q J σ e E) +
        (S.filter (fun o ↦ ¬smallDensityRegion J σ e E o)).card =
      (S.filter (fun o ↦ ¬smallDensityRegionCore J σ e E o)).card := by
  classical
  intro S
  let R := S.filter (fun o ↦ ¬smallDensityRegionCore J σ e E o)
  let P := familyBudgetRectangle (q := q) J (familyMarginalThreshold q J σ e E) E
  have h := Finset.card_filter_add_card_filter_not (s := R) P
  simpa only [R, P, Finset.filter_filter, smallDensityRegion, not_or, familyMarginalCount] using h

/-- Every ledger occurrence is a nonprincipal completed zero strictly left of one. -/
private theorem familyBudget_re_lt_one {q J : ℕ} {σ : ℝ}
    {o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q}
    (ho : o ∈ familyBudgetLedger q J σ) :
    (DirichletLFunction.LogFreeDensity.occurrenceValue o).re < 1 := by
  obtain ⟨d, χ, z, i, hχ, rfl, _, hz⟩ :=
    DirichletLFunction.LogFreeDensity.ledger_mem_extract (Finset.mem_filter.mp ho).1
  exact
    DirichletLFunction.completedLFunction_zero_re_lt_one hχ
      ((DirichletLFunction.mem_completedZerosInRectangle_iff (hχ := hχ)).mp hz).2

/-- Raising a threshold below one permits a larger cutoff at the same nonnegative budget. -/
private theorem familyBudgetCutoff_mono {q J : ℕ} {E τ ρ : ℝ} (hX : 1 ≤ (q : ℝ) * J) (hE : 0 ≤ E)
    (hτρ : τ ≤ ρ) (hρ : ρ < 1) :
    familyPowerCutoff (familyBudgetPower τ E) q J ≤
      familyPowerCutoff (familyBudgetPower ρ E) q J := by
  obtain ⟨hA, _, _⟩ := DirichletLFunction.LogFreeDensity.familyDensity_at
  apply max_le_max_left
  apply Nat.floor_mono
  apply Real.rpow_le_rpow_of_exponent_le hX
  exact
    div_le_div_of_nonneg_left hE (mul_pos hA (sub_pos.mpr hρ))
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hτρ 1) hA.le)

/-- A nonempty subset qualifying at a real threshold fits a rectangle at some
measured threshold. Move the threshold to the least real part in the subset,
which can only enlarge the cutoff. -/
private theorem familyRectangle_subset_measured {q J : ℕ} {σ E τ : ℝ} (hq : 0 < q) (hJ : 0 < J)
    (hE : 0 ≤ E) (hστ : σ ≤ τ)
    (U : Finset (DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q)) (hU : U.Nonempty)
    (hS : U ⊆ familyBudgetLedger q J σ) (hfit : ∀ x ∈ U, familyBudgetRectangle J τ E x) :
    ∃ ρ ∈ familyMeasuredThresholds q J σ, ∀ x ∈ U, familyBudgetRectangle J ρ E x := by
  classical
  let R := U.image (fun o ↦ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re)
  have hR : R.Nonempty := hU.image _
  let ρ := R.min' hR
  obtain ⟨x, hx, hxρ⟩ := Finset.mem_image.mp (Finset.min'_mem R hR)
  change (DirichletLFunction.LogFreeDensity.occurrenceValue x).re = ρ at hxρ
  have hτρ : τ ≤ ρ := (hfit x hx).2.2.trans_eq hxρ
  have hρ : ρ < 1 := hxρ.symm.trans_lt (familyBudget_re_lt_one (hS hx))
  have hρmem : ρ ∈ familyMeasuredThresholds q J σ :=
    Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hS hx, hxρ⟩, hστ.trans hτρ, hρ.le⟩)
  have hX : 1 ≤ (q : ℝ) * J :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hq) (Nat.one_le_cast.mpr hJ)
  have hcut := familyBudgetCutoff_mono (q := q) (J := J) hX hE hτρ hρ
  refine ⟨ρ, hρmem, fun y hy ↦ ?_⟩
  exact
    ⟨(hfit y hy).1.trans hcut, (hfit y hy).2.1.trans (Nat.cast_le.mpr hcut),
      Finset.min'_le R _ (Finset.mem_image_of_mem _ hy)⟩

/-- The finite measured candidates attain the optimal marginal count even
among all real thresholds at or to the right of the ledger threshold. -/
theorem familyMarginalThreshold_optimal {q J : ℕ} {σ e E τ : ℝ} (hq : 0 < q) (hJ : 0 < J)
    (hE : 0 ≤ E) (hστ : σ ≤ τ) :
    familyMarginalCount q J σ e E τ ≤
      familyMarginalCount q J σ e E (familyMarginalThreshold q J σ e E) := by
  classical
  let S := familyBudgetLedger q J σ
  let U := S.filter (fun o ↦ ¬smallDensityRegionCore J σ e E o ∧ familyBudgetRectangle J τ E o)
  change U.card ≤ _
  by_cases hU : U.Nonempty
  · obtain ⟨ρ, hρ, hfit⟩ :=
      familyRectangle_subset_measured hq hJ hE hστ U hU (Finset.filter_subset _ _)
        (fun _ hx ↦ (Finset.mem_filter.mp hx).2.2)
    have hcount : U.card ≤ familyMarginalCount q J σ e E ρ := by
      apply Finset.card_le_card
      intro y hy
      exact
        Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.1, hfit y hy⟩
    exact hcount.trans ((familyMarginalThreshold_spec q J σ e E).2 ρ hρ)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hU, Finset.card_empty]
    exact Nat.zero_le _

/-- The amount of a residual weight captured by a budgeted family rectangle. -/
noncomputable def familyRectangleMass {q : ℕ} (J : ℕ) (E τ : ℝ)
    (S : Finset (DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q))
    (w : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q → ℝ) : ℝ := by
  classical exact ∑ o ∈ S.filter (familyBudgetRectangle J τ E), w o

/-- Choose the measured threshold with greatest captured mass on the input packet. -/
noncomputable def familyMassThreshold {q : ℕ} (J : ℕ) (σ E : ℝ)
    (S : Finset (DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q))
    (w : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q → ℝ) : ℝ := by
  classical
    exact
    (Finset.exists_max_image (familyMeasuredThresholds q J σ)
        (fun τ ↦ familyRectangleMass J E τ S w) ⟨σ, Finset.mem_insert_self _ _⟩).choose

/-- The measured threshold maximizes the captured mass even among real thresholds
not appearing in the ledger, for every nonnegative weight on the input packet. -/
theorem familyMassThreshold_optimal {q J : ℕ} {σ E τ : ℝ} (hq : 0 < q) (hJ : 0 < J) (hE : 0 ≤ E)
    (hστ : σ ≤ τ) (S : Finset (DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q))
    (hS : S ⊆ familyBudgetLedger q J σ)
    (w : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q → ℝ) (hw : ∀ o ∈ S, 0 ≤ w o) :
    familyRectangleMass J E τ S w ≤
      familyRectangleMass J E (familyMassThreshold J σ E S w) S w := by
  classical
  let U := S.filter (familyBudgetRectangle J τ E)
  change (∑ o ∈ U, w o) ≤ _
  by_cases hU : U.Nonempty
  · obtain ⟨ρ, hρ, hfit⟩ :=
      familyRectangle_subset_measured hq hJ hE hστ U hU ((Finset.filter_subset _ _).trans hS)
        (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
    have hmass : (∑ o ∈ U, w o) ≤ familyRectangleMass J E ρ S w := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun o ho ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ho).1, hfit o ho⟩
      · exact fun o ho _ ↦ hw o (Finset.mem_filter.mp ho).1
    exact
      hmass.trans
        ((Finset.exists_max_image (familyMeasuredThresholds q J σ)
              (fun τ ↦ familyRectangleMass J E τ S w) ⟨σ, Finset.mem_insert_self _ _⟩).choose_spec.2
          ρ hρ)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hU, Finset.sum_empty]
    exact Finset.sum_nonneg (fun o ho ↦ hw o (Finset.mem_filter.mp ho).1)

/-- The weighted selection needs no extra density assumption: the number of
zeros in the chosen rectangle still satisfies the original family budget. -/
theorem smooth_family_mass_rectangle :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {q J : ℕ} {σ E : ℝ},
          0 < q →
            2 ≤ J →
            1 / 2 ≤ σ →
            σ ≤ 1 →
            0 ≤ E →
            ∀ (S : Finset (DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q)),
              S ⊆ familyBudgetLedger q J σ →
                ∀ w : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q → ℝ,
                  ((S.filter (familyBudgetRectangle J (familyMassThreshold J σ E S w) E)).card :
                      ℝ) ≤
                    K * ((q : ℝ) * J) ^ E := by
  classical
  obtain ⟨K, hK, hcount⟩ := smooth_family_rectangle
  refine ⟨K, hK, ?_⟩
  intro q J σ E hq hJ hlo hhi hE S hS w
  let τ := familyMassThreshold J σ E S w
  have hm : τ ∈ familyMeasuredThresholds q J σ :=
    (Finset.exists_max_image (familyMeasuredThresholds q J σ)
        (fun τ ↦ familyRectangleMass J E τ S w) ⟨σ, Finset.mem_insert_self _ _⟩).choose_spec.1
  have hτ : τ ∈ Set.Icc σ 1 := by
    rcases Finset.mem_insert.mp hm with h | h
    · exact ⟨h.ge, h.trans_le hhi⟩
    · exact (Finset.mem_filter.mp h).2
  have hcard :
    ((S.filter (familyBudgetRectangle J τ E)).card : ℝ) ≤ familyBudgetRectangleCard q J σ E τ :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hS))
  exact hcard.trans (hcount hq hJ (hlo.trans hτ.1) hτ.2 hE)

/-- The first-stage explicit-formula weight with an ordinate denominator. -/
noncomputable def smoothOrdinateWeight {q : ℕ} (y : ℝ)
    (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) : ℝ :=
  y ^ (DirichletLFunction.LogFreeDensity.occurrenceValue o).re /
    (1 + |(DirichletLFunction.LogFreeDensity.occurrenceValue o).im|)

/-- With the first-stage weight, the maximizing rectangle minimizes the
remaining weighted sum among all single affordable family rectangles. -/
theorem familyOrdinateResidual_le {q J : ℕ} {σ E τ y : ℝ} (hq : 0 < q) (hJ : 0 < J) (hE : 0 ≤ E)
    (hστ : σ ≤ τ) (hy : 0 ≤ y)
    (S : Finset (DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q))
    (hS : S ⊆ familyBudgetLedger q J σ) :
    let w := smoothOrdinateWeight y
    let ρ := familyMassThreshold J σ E S w
    (∑ o ∈ S.filter (fun o ↦ ¬familyBudgetRectangle J ρ E o), w o) ≤
      ∑ o ∈ S.filter (fun o ↦ ¬familyBudgetRectangle J τ E o), w o := by
  classical
  intro w ρ
  have hw (o) (_ : o ∈ S) : 0 ≤ w o :=
    div_nonneg (Real.rpow_nonneg hy _) (add_nonneg zero_le_one (abs_nonneg _))
  have hopt := familyMassThreshold_optimal hq hJ hE hστ S hS w hw
  have hρ :=
    Finset.sum_filter_add_sum_filter_not (s := S) (p := familyBudgetRectangle J ρ E) (f := w)
  have hτ :=
    Finset.sum_filter_add_sum_filter_not (s := S) (p := familyBudgetRectangle J τ E) (f := w)
  change familyRectangleMass J E ρ S w + _ = _ at hρ
  change familyRectangleMass J E τ S w + _ = _ at hτ
  linarith only [hρ, hτ, hopt]

/-- The remaining ledger is no larger than after adding any other single
budgeted family rectangle with real threshold at least the ledger threshold. -/
theorem smallResidual_card_le_threshold {q J : ℕ} {σ e E τ : ℝ} (hq : 0 < q) (hJ : 0 < J)
    (hE : 0 ≤ E) (hστ : σ ≤ τ) :
    let S := familyBudgetLedger q J σ
    (S.filter (fun o ↦ ¬smallDensityRegion J σ e E o)).card ≤
      (S.filter
          (fun o ↦ ¬smallDensityRegionCore J σ e E o ∧ ¬familyBudgetRectangle J τ E o)).card := by
  classical
  intro S
  let R := S.filter (fun o ↦ ¬smallDensityRegionCore J σ e E o)
  have hsplit :=
    Finset.card_filter_add_card_filter_not (s := R) (familyBudgetRectangle (q := q) J τ E)
  have hopt := familyMarginalThreshold_optimal (e := e) hq hJ hE hστ
  have hone :
    familyMarginalCount q J σ e E τ +
        (S.filter
            (fun o ↦ ¬smallDensityRegionCore J σ e E o ∧ ¬familyBudgetRectangle J τ E o)).card =
      R.card := by
    simpa only [R, Finset.filter_filter, familyMarginalCount] using hsplit
  apply
    Nat.le_of_add_le_add_left (a :=
      familyMarginalCount q J σ e E (familyMarginalThreshold q J σ e E))
  rw [familyMarginal_count_split]
  exact hone.ge.trans (Nat.add_le_add_right hopt _)

/-- Outside the proved height regions, the smallest positive integer height
containing a zero is unaffordable at both the hybrid and represented-label costs. -/
abbrev HeightResidualGeometry {q : ℕ} (J : ℕ) (σ E : ℝ)
    (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) : Prop :=
  NarrowResidualGeometry J σ E o ∧
    narrowHeightAllowance q J E <
      hybridHeightCost q J σ (o.1.val + 1)
        (max 1 ⌈|(DirichletLFunction.LogFreeDensity.occurrenceValue o).im|⌉₊) ∧
    narrowHeightAllowance q J E <
      labelHeightCost q J σ (o.1.val + 1)
        (max 1 ⌈|(DirichletLFunction.LogFreeDensity.occurrenceValue o).im|⌉₊)

/-- A residual zero forces a lower bound on the number of distinct
characters represented in its smallest integral-height rectangle.
Use the residual cost inequality and the universal strip coefficient bound. -/
theorem residual_label_count_lower {q J : ℕ} {σ E : ℝ}
    {o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q}
    (hres : HeightResidualGeometry J σ E o) :
    let d := o.1.val + 1
    let h := max 1 ⌈|(DirichletLFunction.LogFreeDensity.occurrenceValue o).im|⌉₊
    narrowHeightAllowance q J E / ((h : ℝ) * Real.log (max 2 ((d : ℝ) * (4 * h + 15)))) <
      (labelHeightCount q J σ d h : ℝ) := by
  intro d h
  let b := Real.log (max 2 ((d : ℝ) * (4 * h + 15)))
  have hb : 0 < b := Real.log_pos ((by norm_num only : (1 : ℝ) < 2).trans_le (le_max_left _ _))
  have hh : 0 < (h : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))
  have hf : productHeightFactor (linearChargedThreshold q J σ d h) / 5 ≤ 1 :=
    (div_le_one (by norm_num only)).mpr (productHeightFactor_mem _).2
  apply (div_lt_iff₀ (mul_pos hh hb)).mpr
  refine hres.2.2.trans_le ?_
  unfold labelHeightCost
  exact
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hh.le hf) hb.le)
      (Nat.cast_nonneg _)

/-- Ledger zeros left after the proved regions satisfy the two cost restrictions. -/
theorem heightResidualGeometry_of_not_small {q J : ℕ} {σ e E : ℝ}
    {o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q} (hq : 0 < q) (hJ : 1 ≤ J)
    (hσ : 17 / 30 ≤ σ) (hσ₁ : σ ≤ 1)
    (ho : o ∈ DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J)
    (hres : ¬smallDensityRegion J σ e E o) : HeightResidualGeometry J σ E o := by
  refine
    ⟨narrowResidualGeometry_of_not_powerHeight hq hσ ho
        (fun hpow ↦ hres (Or.inl (Or.inr (Or.inr (Or.inl hpow))))),
      lt_of_not_ge ?_, lt_of_not_ge ?_⟩
  all_goals
    intro hcost
    have hheight := DirichletLFunction.LogFreeDensity.occurrence_height_le ho
    have hreal := DirichletLFunction.LogFreeDensity.occurrence_re_ge hσ₁ ho
  · exact
      hres
        (Or.inl
          (Or.inr
            (Or.inr
              (Or.inr
                (Or.inr
                  (Or.inl
                    (hybridHeight_of_affordable hq (zero_lt_one.trans_le (le_max_left _ _))
                      (max_le hJ (Nat.ceil_le.mpr hheight))
                      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
                      ((min_le_left _ _).trans hreal) hcost)))))))
  · exact
      hres
        (Or.inl
          (Or.inr
            (Or.inr
              (Or.inr
                (Or.inr
                  (Or.inr
                    (labelHeight_of_affordable hq (zero_lt_one.trans_le (le_max_left _ _))
                      (max_le hJ (Nat.ceil_le.mpr hheight))
                      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
                      ((min_le_left _ _).trans hreal) hcost)))))))

/-- The residual count is unchanged by imposing the explicit cost restriction
on the heights of ledger zeros outside the already proved region. -/
private theorem filter_smallResidual_geometry {q J : ℕ} {σ e E : ℝ}
    (S : Finset (DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q)) (hq : 0 < q)
    (hJ : 1 ≤ J) (hσ : 17 / 30 ≤ σ) (hσ₁ : σ ≤ 1)
    (hS : S ⊆ DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J) :
    S.filter (fun o ↦ ¬smallDensityRegion J σ e E o) =
      S.filter (fun o ↦ ¬smallDensityRegion J σ e E o ∧ HeightResidualGeometry J σ E o) := by
  classical
  ext o
  simp only [Finset.mem_filter]
  refine and_congr_right fun ho ↦ ⟨fun h ↦ ?_, And.left⟩
  exact ⟨h, heightResidualGeometry_of_not_small hq hJ hσ hσ₁ (hS ho) h⟩

/-- Bound the union of the family rectangle, product region and both low-height
regions at an exponent that pays for their counts. -/
private theorem smooth_small_region_core :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {q J : ℕ} {σ e E : ℝ},
          0 < q →
            2 ≤ J →
            17 / 30 ≤ σ →
            σ ≤ 1 →
            e ≤ 1 →
            0 ≤ E →
            e + 1 / 100000000 ≤ E →
            (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                      (fun o ↦ o.1.val + 1 ∣ q)).filter
                  (smallDensityRegionCore J σ e E)).card ≤
              K * ((q : ℝ) * J) ^ E := by
  classical
  obtain ⟨K, hK, hs⟩ := smooth_family_budget_region
  obtain ⟨L, hL, hl⟩ := smooth_linear_product
  obtain ⟨M, hM, hm⟩ := smooth_power_height_region
  obtain ⟨N, hN, hn⟩ := smooth_initial_height_region
  obtain ⟨B, hB, hb⟩ := smooth_hybrid_height_region
  obtain ⟨A, hA, ha⟩ := smooth_label_height_region
  refine
    ⟨K + (L + L + L + L) + (M + (N + (B + A))),
      add_pos (add_pos hK (add_pos (add_pos (add_pos hL hL) hL) hL))
        (add_pos hM (add_pos hN (add_pos hB hA))),
      ?_⟩
  intro q J σ e E hq hJ hlo hhi he hE hE₂
  let S :=
    (DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter (fun o ↦ o.1.val + 1 ∣ q)
  let P := familyBudgetRegion (q := q) J σ E
  let Q := productDensityRegion (q := q) J σ e E
  have hx : 1 ≤ (q : ℝ) * J :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hq)
      (Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans hJ))
  let R (o : DirichletLFunction.LogFreeDensity.FamilyZeroOccurrence q) :=
    powerHeightDensityRegion J σ E o ∨
      (initialHeightDensityRegion J σ E o ∨
        (hybridHeightDensityRegion J σ E o ∨ labelHeightRegion J σ E o))
  have hsub :
    S.filter (smallDensityRegionCore J σ e E) ⊆ (S.filter P ∪ S.filter Q) ∪ S.filter R := by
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
    hs hq hJ (by linarith only [hlo]) hhi hE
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
  have hR : ((S.filter R).card : ℝ) ≤ (M + (N + (B + A))) * ((q : ℝ) * J) ^ E := by
    have hM' : ((S.filter (powerHeightDensityRegion J σ E)).card : ℝ) ≤ M * ((q : ℝ) * J) ^ E :=
      hm hq hJ hlo
    have hN' := hn (E := E) hq hJ hlo
    have hB' := hb (E := E) hq hJ hlo
    have hA' := ha (E := E) hq hJ hlo
    let V := S.filter (hybridHeightDensityRegion J σ E) ∪ S.filter (labelHeightRegion J σ E)
    have hV : (V.card : ℝ) ≤ (B + A) * ((q : ℝ) * J) ^ E := by
      rw [add_mul]
      exact
        (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans
          (by
            rw [Nat.cast_add]; exact add_le_add hB' hA')
    let U := S.filter (initialHeightDensityRegion J σ E) ∪ V
    have hU : (U.card : ℝ) ≤ (N + (B + A)) * ((q : ℝ) * J) ^ E := by
      rw [add_mul]
      exact
        (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans
          (by
            rw [Nat.cast_add]; exact add_le_add hN' hV)
    have heq : S.filter R = S.filter (powerHeightDensityRegion J σ E) ∪ U := by
      ext o
      simp only [R, U, V, Finset.mem_filter, Finset.mem_union, and_or_left]
    rw [heq, add_mul]
    exact
      (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans
        (by
          rw [Nat.cast_add]; exact add_le_add hM' hU)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hpair := Finset.card_union_le (S.filter P) (S.filter Q)
  have htotal := hcard.trans (Nat.add_le_add_right hpair _)
  rw [add_mul, add_mul (a := K)]
  apply (Nat.cast_le.mpr htotal).trans
  rw [Nat.cast_add, Nat.cast_add]
  exact add_le_add (add_le_add hP hQ) hR

/-- Add the maximally useful measured rectangle to the core count. -/
private theorem smooth_small_region :
    ∃ K : ℝ,
      0 < K ∧
        ∀ {q J : ℕ} {σ e E : ℝ},
          0 < q →
            2 ≤ J →
            17 / 30 ≤ σ →
            σ ≤ 1 →
            e ≤ 1 →
            0 ≤ E →
            e + 1 / 100000000 ≤ E →
            (((DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter
                      (fun o ↦ o.1.val + 1 ∣ q)).filter
                  (smallDensityRegion J σ e E)).card ≤
              K * ((q : ℝ) * J) ^ E := by
  classical
  obtain ⟨K, hK, hcore⟩ := smooth_small_region_core
  obtain ⟨C, hC, hcount⟩ := smooth_family_rectangle
  refine ⟨K + C, add_pos hK hC, ?_⟩
  intro q J σ e E hq hJ hlo hhi he hE hgap
  let S := familyBudgetLedger q J σ
  let τ := familyMarginalThreshold q J σ e E
  have hτ : τ ∈ Set.Icc σ 1 := by
    rcases Finset.mem_insert.mp (familyMarginalThreshold_spec q J σ e E).1 with h | h
    · exact ⟨h.ge, h.trans_le hhi⟩
    · exact (Finset.mem_filter.mp h).2
  have hrect : ((S.filter (familyBudgetRectangle J τ E)).card : ℝ) ≤ C * ((q : ℝ) * J) ^ E :=
    hcount hq hJ ((by linarith only [hlo] : (1 : ℝ) / 2 ≤ σ).trans hτ.1) hτ.2 hE
  have heq :
    S.filter (smallDensityRegion J σ e E) =
      S.filter (smallDensityRegionCore J σ e E) ∪ S.filter (familyBudgetRectangle J τ E) := by
    ext o
    simp only [smallDensityRegion, Finset.mem_filter, Finset.mem_union, and_or_left, τ]
  change ((S.filter (smallDensityRegion J σ e E)).card : ℝ) ≤ _
  rw [heq, add_mul]
  exact
    (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans
      (by
        rw [Nat.cast_add]; exact add_le_add (hcore hq hJ hlo hhi he hE hgap) hrect)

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
                    ¬smallDensityRegion J σ ((21 / 10) * (1 - σ) - 1 / 100000000)
                          ((21 / 10) * (1 - σ)) o ∧
                      HeightResidualGeometry J σ ((21 / 10) * (1 - σ)) o)).card :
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
  obtain ⟨L, hL, hsmall⟩ := smooth_small_region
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
    let P := smallDensityRegion (q := q) J σ (e - 1 / 100000000) e
    have hp₀ : 0 ≤ Q ^ e := Real.rpow_nonneg (zero_le_one.trans hQ) e
    have hgood : ((S.filter P).card : ℝ) ≤ L * Q ^ e :=
      hsmall (σ := σ) (e := e - 1 / 100000000) (E := e) hq hJ (by linarith only [hσ₀]) hσ₁.le
        (by
          dsimp only [e]; linarith only [hσ₀])
        he (by linarith only)
    have hbad : ((S.filter (fun o ↦ ¬P o)).card : ℝ) ≤ C * Q ^ e := by
      rw [filter_smallResidual_geometry S hq ((by decide : 1 ≤ 2).trans hJ) (by linarith only [hσ₀])
          hσ₁.le (Finset.filter_subset _ _)]
      exact hrem J hJ hH σ hσ₀ hσ₁ (lt_of_not_ge hband)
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
                    ¬smallDensityRegion J σ (30 / 13 * (1 - σ)) (30 / 13 * (1 - σ) + 1 / 100000000)
                          o ∧
                      HeightResidualGeometry J σ (30 / 13 * (1 - σ) + 1 / 100000000) o)).card :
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
  obtain ⟨K, hK, hsmall⟩ := smooth_small_region
  refine ⟨K, hK, ?_⟩
  intro C H q hq hrem J hJ hH hprime σ hlo hhi hregion
  let X := (q : ℝ) * J
  let e := 30 / 13 * (1 - σ)
  let U :=
    (DirichletLFunction.LogFreeDensity.occurrenceLedger q σ J).filter (fun o ↦ o.1.val + 1 ∣ q)
  let S := U.filter (fun o ↦ ¬leftPacketRegion σ o)
  let P := smallDensityRegion (q := q) J σ e (e + 1 / 100000000)
  have hsmall' : ((U.filter P).card : ℝ) ≤ K * X ^ (e + 1 / 100000000) :=
    hsmall (σ := σ) (e := e) (E := e + 1 / 100000000) hq hJ (by linarith only [hlo])
      (by linarith only [hhi])
      (by
        dsimp only [e]; linarith only [hlo])
      (by
        dsimp only [e]; linarith only [hhi])
      le_rfl
  have hsub : S.filter P ⊆ U.filter P := Finset.filter_subset_filter P (Finset.filter_subset _ _)
  have hgood := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hsmall'
  have hbad : ((S.filter (fun o ↦ ¬P o)).card : ℝ) ≤ C * X ^ (e + 1 / 100000000) := by
    rw [filter_smallResidual_geometry S hq ((by decide : 1 ≤ 2).trans hJ) (by linarith only [hlo])
        (by linarith only [hhi]) ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))]
    exact hrem J hJ hH hprime σ hlo hhi hregion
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
