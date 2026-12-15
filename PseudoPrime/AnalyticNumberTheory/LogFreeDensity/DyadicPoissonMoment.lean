/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.DyadicWindows
import all PseudoPrime.AnalyticNumberTheory.LogFreeDensity.DyadicWindows
import all PseudoPrime.AnalyticNumberTheory.LogFreeDensity.SmoothModulusSubdivision
import PseudoPrime.Analysis.MidpointQuadrature
import PseudoPrime.AnalyticNumberTheory.Arithmetic.PrimitiveCharacterLabels
import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.DivisorConductorDensity

/-! # Poisson bound for the affine moment on dyadic windows -/

public section

namespace PseudoPrime.AnalyticNumberTheory.LogFreeDensity

/-- Sum a nonnegative weight against reciprocal slopes by counting both windows.
The factor of eight covers both signs of the numerator. -/
private theorem poisson_inv_sum_le (V : Finset ℤ) {U D : Finset ℤ} {a₀ b₀ C : ℝ} (ha₀ : 0 < a₀)
    (hb₀ : 0 < b₀) (hC : 0 ≤ C) (hUwin : U ⊆ signedSlopeWindow a₀)
    (hDwin : D ⊆ positiveSlopeWindow b₀)
    (hInvSlope : ∀ j ∈ U, ∀ d ∈ D, |(j : ℝ) / (d : ℝ)|⁻¹ ≤ C / a₀) (e : ℤ → ℝ) (he : ∀ b, 0 ≤ e b) :
    (∑ j ∈ U, ∑ b ∈ V ×ˢ D, |(j : ℝ) / (b.2 : ℝ)|⁻¹ * e b.1) ≤ 8 * b₀ * C * ∑ b ∈ V, e b := by
  let P := V ×ˢ D
  calc
    _ ≤ ∑ _ ∈ U, ∑ b ∈ P, (C / a₀) * e b.1 := by
      refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun b hb ↦ ?_
      exact mul_le_mul_of_nonneg_right (hInvSlope j hj b.2 (Finset.mem_product.mp hb).2) (he _)
    _ = ((U.card : ℝ) * (D.card : ℝ) * (C / a₀)) * ∑ b ∈ V, e b := by
      dsimp only [P]
      simp only [Finset.sum_product, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun b _ ↦ he b)
      have hUc :=
        (Nat.cast_le.mpr (Finset.card_le_card hUwin)).trans (signedSlopeWindow_card_le ha₀)
      have hDc :=
        (Nat.cast_le.mpr (Finset.card_le_card hDwin)).trans (positiveSlopeWindow_card_le hb₀)
      refine
        (mul_le_mul_of_nonneg_right
              (mul_le_mul hUc hDc (Nat.cast_nonneg _) (mul_nonneg zero_le_four ha₀.le))
              (div_nonneg hC ha₀.le)).trans_eq
          ?_
      calc
        _ = (8 * b₀ * C) * a₀ / a₀ := by ring
        _ = _ := mul_div_cancel_right₀ _ ha₀.ne'

/-- For any Schwartz cutoff and derivative order, the normalized derivative
integral times the lattice sum is nonnegative. The zero lattice term is one
and all other terms are twice reciprocal squares in both Poisson estimates. -/
private theorem poisson_deriv_lattice_nonneg (χ : SchwartzMap ℝ ℂ) (m : ℕ) :
    0 ≤
      (((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ y : ℝ, ‖iteratedDeriv (m + 2) χ y‖) *
        ∑' n : ℤ, if n = 0 then (1 : ℝ) else 2 * (|(n : ℝ)| ^ 2)⁻¹ := by
  refine
    mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _))
        (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _))
      (tsum_nonneg fun n ↦ ?_)
  split
  · exact zero_le_one
  · exact mul_nonneg zero_le_two (inv_nonneg.mpr (sq_nonneg _))

/-- Control the second remainder by the retained multiplicity and the cutoff norm.
When the denominator window is empty no lower bound on its width is needed. -/
private theorem poisson_second_coeff_le {q k m : ℕ} [NeZero q] {U D : Finset ℤ}
    {T a₀ b₀ c₀ C M₀ P₀ Mcap ε : ℝ} (hk : 0 < k) (hε : 0 < ε) (hT₁ : 1 ≤ T) (ha₀ : 0 < a₀)
    (hb₀ : 0 < b₀) (hc₀ : 0 < c₀) (hbc : b₀ ≤ c₀) (hDwin : D ⊆ positiveSlopeWindow b₀)
    (hM₀cap : M₀ ≤ 2 * a₀) (hC : 0 ≤ C) (hCcap : C ≤ 2 * b₀) (haCap : a₀ ≤ Mcap) (hbCap : b₀ ≤ Mcap)
    (hcCap : c₀ ≤ Mcap) (hCapBase : Mcap ≤ (q : ℝ) * T) (hPdef : P₀ = 2 * ((q : ℝ) * T) ^ ε)
    (hXbase : 1 ≤ (q : ℝ) * T) (hqX : (q : ℝ) ≤ (q : ℝ) * T)
    (hτX : (q.divisors.card : ℝ) ≤ (q : ℝ) * T)
    (hIsub : (∑ j ∈ U, |(j : ℝ)|⁻¹) ≤ ∑ j ∈ signedSlopeWindow a₀, |(j : ℝ)|⁻¹)
    (hmOrder :
      m = Classical.choose (exists_poisson_second_moment (δ := 1 + ε + (2 + ε) / (k : ℝ)) hε)) :
    let Krep := 20 * (14 * (NumberTheory.Heilbronn.divisorPowerBoundConstant k : ℝ)) ^ (1 / (k : ℝ))
    let χ := poissonUnitCutoff
    let X₀ := P₀ * T * a₀ / b₀
    let R₀ := P₀ * (q : ℝ) / c₀
    let Bτ :=
      ((NumberTheory.Heilbronn.divisorPowerBoundConstant k : ℝ) *
          ((q : ℝ) * X₀ + max 0 M₀ * R₀ + 1)) ^
        (1 / (k : ℝ))
    let Nτ := ⌊Bτ⌋₊
    let Q := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ y : ℝ, ‖iteratedDeriv (m + 2) χ y‖
    let lattice := ∑' n : ℤ, if n = 0 then 1 else 2 * (|(n : ℝ)| ^ 2)⁻¹
    let secondBound := 589824 * Krep * (Q * lattice)
    let L := 4 * P₀ * (q : ℝ) * T / b₀
    let R := b₀ * (2 * T)⁻¹ / (q : ℝ)
    let ψ₁ := scaledSchwartzCutoff poissonUnitCutoff (mul_pos zero_lt_two hc₀).ne'
    let E :=
      Q * L * (1 + R ^ 2) * ((2 * P₀) ^ (m + 2))⁻¹ *
        ∑' n : ℤ, if n = 0 then 1 else 2 * (|(n : ℝ)| ^ 2)⁻¹
    let N₀ := (⌊2 * ((M₀ * R₀) / (q : ℝ)) + 1⌋₊ * (2 * Nτ) : ℕ)
    let weight :=
      3 * (N₀ : ℝ) * ((q.divisors.card : ℝ) * ‖ψ₁.toLp 1‖) ^ 2 * (∑ j ∈ U, |(j : ℝ)|⁻¹) *
        (2 * (R₀ / (q : ℝ))) *
        C ^ 2
    let secondCoeff := weight * (D.card : ℝ) ^ 2 * (q : ℝ) * E
    secondCoeff ≤ secondBound := by
  intro Krep χ X₀ R₀ Bτ Nτ Q lattice secondBound L R ψ₁ E N₀ weight secondCoeff
  let δ := 1 + ε + (2 + ε) / (k : ℝ)
  let Xbase := (q : ℝ) * T
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hHalf' (hn : (D.card : ℝ) ≠ 0) : 1 ≤ 2 * b₀ := by
    have hne : D ≠ ∅ := fun he ↦ hn (by rw [he, Finset.card_empty, Nat.cast_zero])
    obtain ⟨d, hd⟩ := Finset.ne_empty_iff_nonempty.mp hne
    exact positive_window_one_le hb₀ (hDwin hd)
  have hNr (hn : (D.card : ℝ) ≠ 0) : (N₀ : ℝ) * c₀ ≤ Krep * Xbase ^ δ := by
    simpa only [N₀, Nτ, Bτ, X₀, R₀, hPdef, Krep, Xbase, δ] using
      dyadic_retained_multiplicity_le (q := q) hk ha₀ (hHalf' hn) hbc hT₁ hε.le hM₀cap
        (haCap.trans hCapBase) (hcCap.trans hCapBase)
  have hcut : ‖ψ₁.toLp 1‖ ≤ 4 * c₀ := by
    rw [norm_scaled_cutoff_toLp_one _ (mul_pos zero_lt_two hc₀)]
    exact
      (mul_le_mul_of_nonneg_left poissonUnitCutoff_norm_toLp_le
            (mul_nonneg zero_le_two hc₀.le)).trans_eq
        (by ring)
  have hG : 0 ≤ Q * lattice := by exact poisson_deriv_lattice_nonneg χ m
  have hCard :=
    (Nat.cast_le.mpr (Finset.card_le_card hDwin)).trans
      ((positiveSlopeWindow_card_le hb₀).trans
        (mul_le_mul_of_nonneg_left (hbCap.trans hCapBase) zero_le_two))
  have hInv : 0 ≤ ∑ j ∈ U, |(j : ℝ)|⁻¹ := Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (abs_nonneg _)
  have hBudget :=
    second_window_coeff_le hε hXbase hb₀ (hbCap.trans hCapBase) hc₀ hq.le hqX
      (Nat.cast_nonneg q.divisors.card) hτX hInv (hIsub.trans (signedSlopeWindow_inv_sum_le ha₀)) hC
      (hCcap.trans (mul_le_mul_of_nonneg_left (hbCap.trans hCapBase) zero_le_two))
      (Nat.cast_nonneg D.card) hCard (Nat.cast_nonneg N₀)
      (show 0 ≤ Krep by
        exact
          mul_nonneg (by norm_num only)
            (Real.rpow_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _)) _))
      hG (norm_nonneg _) hcut hHalf' hNr
  have hm' : Classical.choose (exists_poisson_second_moment (δ := δ) hε) = m := hmOrder.symm
  have hRscale : R₀ / (q : ℝ) = P₀ / c₀ := by
    dsimp only [R₀]
    rw [div_right_comm, mul_div_cancel_right₀ _ hq.ne']
  have hRform : R = b₀ / (2 * Xbase) := by
    dsimp only [R, Xbase]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hLform : L = 4 * (2 * Xbase ^ ε) * Xbase / b₀ := by
    dsimp only [L, Xbase]
    rw [hPdef]
    ring
  have hEform :
    E =
      (Q * lattice) *
        ((4 * (2 * Xbase ^ ε) * Xbase / b₀) * (1 + (b₀ / (2 * Xbase)) ^ 2) *
          ((2 * (2 * Xbase ^ ε)) ^ (m + 2))⁻¹) := by
    change Q * L * (1 + R ^ 2) * ((2 * P₀) ^ (m + 2))⁻¹ * lattice = _
    rw [hRform, hLform, hPdef]
    ring
  dsimp only [secondCoeff, weight, secondBound]
  rw [hRscale, hEform, hPdef]
  dsimp only at hBudget
  rw [hm'] at hBudget
  exact hBudget

/-- A nonnegative derivative bound gives a nonnegative mass multiplier.
Use the sign of pi in both the first and high frequency estimates. -/
private theorem poisson_mass_factor_nonneg {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ 2 * (Real.pi * (1 + 2 * Real.pi * D)) := by
  exact
    mul_nonneg zero_le_two
      (mul_nonneg Real.pi_pos.le
        (add_nonneg zero_le_one (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hD)))

/-- Bound the first remainder by the squared mass. The product window contributes
at most eight times the cube of the scale, including the empty window case. -/
private theorem poisson_first_mass_le {q m₀ : ℕ} {U V D : Finset ℤ}
    {a₀ b₀ c₀ C P₀ D₂ T Mcap mass ε : ℝ} (hε : 0 < ε) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hbc : b₀ ≤ c₀)
    (hUwin : U ⊆ signedSlopeWindow a₀) (hDwin : D ⊆ positiveSlopeWindow b₀) (hC : 0 ≤ C)
    (hCcap : C ≤ 2 * b₀) (haCap : a₀ ≤ Mcap) (hbCap : b₀ ≤ Mcap) (hcCap : c₀ ≤ Mcap) (hD₂ : 0 ≤ D₂)
    (hMassNN : 0 ≤ mass) (hVcap : (V.card : ℝ) ≤ (q : ℝ) * T) (hCapBase : Mcap ≤ (q : ℝ) * T)
    {δmass KcapMass : ℝ} (hKcapMass : 0 ≤ KcapMass)
    (hMassPoly : 2 * (Real.pi * (1 + 2 * Real.pi * D₂)) ≤ KcapMass * ((q : ℝ) * T) ^ δmass)
    (hmFirstOrder : m₀ = Classical.choose (exists_poisson_first_budget (δ := δmass) hε))
    (hPdef : P₀ = 2 * ((q : ℝ) * T) ^ ε) (hXbase : 1 ≤ (q : ℝ) * T) (hqX : (q : ℝ) ≤ (q : ℝ) * T)
    (hτX : (q.divisors.card : ℝ) ≤ (q : ℝ) * T) :
    let D₁ := ((2 * Real.pi) ^ (m₀ + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m₀ + 2) poissonUnitCutoff x‖
    let lattice := ∑' n : ℤ, if n = 0 then 1 else 2 * (|(n : ℝ)| ^ 2)⁻¹
    let firstDeriv := D₁ * lattice
    let firstBound := 1152 * firstDeriv ^ 2 * KcapMass
    let W₀ := 8 * b₀ * C
    let P := V ×ˢ D
    let E₁ :=
      (((q : ℝ) ^ 2 / c₀ + c₀ / (2 * P₀ ^ 2)) * (q.divisors.card : ℝ) * D₁ * ((2 * P₀)⁻¹) ^ m₀) *
        ∑' n : ℤ, if n = 0 then 1 else 2 * (|(n : ℝ)| ^ 2)⁻¹
    let B₁ :=
      E₁ ^ 2 * ((U.card : ℝ) * (P.card : ℝ)) *
        (W₀ * ((2 * (Real.pi * (1 + 2 * Real.pi * D₂))) * mass ^ 2))
    B₁ ≤ firstBound * mass ^ 2 := by
  intro D₁ lattice firstDeriv firstBound W₀ P E₁ B₁
  let Xbase := (q : ℝ) * T
  have hcHalf (hn : (U.card : ℝ) * (P.card : ℝ) ≠ 0) : 1 ≤ 2 * c₀ := by
    have hne : D ≠ ∅ := by
      intro he
      apply hn
      simp only [P, he, Finset.product_empty, Finset.card_empty, Nat.cast_zero, mul_zero]
    obtain ⟨d, hd⟩ := Finset.ne_empty_iff_nonempty.mp hne
    exact (positive_window_one_le hb₀ (hDwin hd)).trans (mul_le_mul_of_nonneg_left hbc zero_le_two)
  have haX := haCap.trans hCapBase
  have hbX := hbCap.trans hCapBase
  have hUc :=
    (Nat.cast_le.mpr (Finset.card_le_card hUwin)).trans
      ((signedSlopeWindow_card_le ha₀).trans (mul_le_mul_of_nonneg_left haX zero_le_four))
  have hDc :=
    (Nat.cast_le.mpr (Finset.card_le_card hDwin)).trans
      ((positiveSlopeWindow_card_le hb₀).trans (mul_le_mul_of_nonneg_left hbX zero_le_two))
  have hCard : (U.card : ℝ) * (P.card : ℝ) ≤ 8 * Xbase ^ 3 := by
    dsimp only [P]
    rw [Finset.card_product, Nat.cast_mul]
    calc
      _ ≤ (4 * Xbase) * (Xbase * (2 * Xbase)) :=
        mul_le_mul hUc
          (mul_le_mul hVcap hDc (Nat.cast_nonneg D.card) (zero_lt_one.trans_le hXbase).le)
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (mul_nonneg zero_le_four (zero_le_one.trans hXbase))
      _ = _ := by ring
  have hWcap : W₀ ≤ 16 * Xbase ^ 2 := by
    dsimp only [W₀]
    calc
      _ ≤ 8 * Xbase * (2 * Xbase) := by
        have hCX := hCcap.trans (mul_le_mul_of_nonneg_left hbX zero_le_two)
        exact
          mul_le_mul (mul_le_mul_of_nonneg_left hbX (by norm_num only)) hCX hC
            (mul_nonneg (by norm_num only) (zero_le_one.trans hXbase))
      _ = _ := by ring
  have hDlat : 0 ≤ firstDeriv := by exact poisson_deriv_lattice_nonneg poissonUnitCutoff m₀
  exact
    first_window_mass_le hε hXbase (hcCap.trans hCapBase) (Nat.cast_nonneg q) hqX
      (Nat.cast_nonneg q.divisors.card) hτX
      (mul_nonneg (Nat.cast_nonneg U.card) (Nat.cast_nonneg P.card)) hCard
      (by exact mul_nonneg (mul_nonneg (by norm_num only) hb₀.le) hC) hWcap hDlat
      (poisson_mass_factor_nonneg hD₂) hKcapMass hMassPoly hMassNN hcHalf hPdef hmFirstOrder

/-- Apply the high frequency budget to the product of the amplitude and mass bounds.
Only this contribution carries the factor counting the selected residue classes. -/
private theorem poisson_high_mass_le {q : ℕ} (A : Finset (ZMod q)) {V : Finset ℤ}
    {T a₀ b₀ c₀ M₀ C Mcap K D₂ mass ε P₀ : ℝ} {r : ℕ} (hε : 0 < ε) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (hc₀ : 0 < c₀) (hM₀nn : 0 ≤ M₀) (hM₀cap : M₀ ≤ 2 * a₀) (hC : 0 ≤ C) (hCcap : C ≤ 2 * b₀)
    (haCap : a₀ ≤ Mcap) (hbCap : b₀ ≤ Mcap) (hcCap : c₀ ≤ Mcap) (hD₂ : 0 ≤ D₂) (hKamp : 0 ≤ K)
    (hMassNN : 0 ≤ mass) (hCapBase : Mcap ≤ (q : ℝ) * T) {δmass KcapMass : ℝ}
    (hKcapMass : 0 ≤ KcapMass)
    (hMassPoly : 2 * (Real.pi * (1 + 2 * Real.pi * D₂)) ≤ KcapMass * ((q : ℝ) * T) ^ δmass)
    (hVcap : (V.card : ℝ) ≤ (q : ℝ) * T) {δamp KcapAmp : ℝ} (hKcapAmp : 0 ≤ KcapAmp)
    (hAmpPoly : K ≤ KcapAmp * ((q : ℝ) * T) ^ δamp)
    (hrOrder : r = Classical.choose (exists_poisson_high_budget (δ := δamp + δmass) hε))
    (hPdef : P₀ = 2 * ((q : ℝ) * T) ^ ε) (hXbase : 1 ≤ (q : ℝ) * T) (hqX : (q : ℝ) ≤ (q : ℝ) * T)
    (hT₀ : 0 ≤ T) (hq₁ : 1 ≤ (q : ℝ)) :
    let Kmass := K * (2 * (Real.pi * (1 + 2 * Real.pi * D₂))) * mass
    let B₂ :=
      (A.card : ℝ) * ((V.card : ℝ) * (48 * a₀ * b₀ * c₀)) ^ 2 * (q : ℝ) ^ 2 *
        (M₀ / (P₀ * a₀)) ^ (2 * r) *
        (C / a₀) *
        (Kmass ^ 2 * (Real.pi * T))
    B₂ ≤ (A.card : ℝ) * (4608 * Real.pi * (KcapAmp * KcapMass) ^ 2 * mass ^ 2) := by
  intro Kmass B₂
  let Xbase := (q : ℝ) * T
  have hq := zero_lt_one.trans_le hq₁
  have hfactor := poisson_mass_factor_nonneg hD₂
  have hka := mul_nonneg hKamp hfactor
  have hKX :
    K * (2 * (Real.pi * (1 + 2 * Real.pi * D₂))) ≤
      (KcapAmp * KcapMass) * Xbase ^ (δamp + δmass) := by
    rw [Real.rpow_add (zero_lt_one.trans_le hXbase)]
    exact (mul_le_mul hAmpPoly hMassPoly hfactor (hKamp.trans hAmpPoly)).trans_eq (by ring)
  have hBudget :=
    @Classical.choose_spec ℕ _ (exists_poisson_high_budget (δ := δamp + δmass) hε) Xbase a₀ b₀ c₀
      (V.card : ℝ) (q : ℝ) T M₀ C (K * (2 * (Real.pi * (1 + 2 * Real.pi * D₂))))
      (KcapAmp * KcapMass) mass hXbase ha₀ hb₀.le hc₀.le (Nat.cast_nonneg V.card) hq.le hT₀ hM₀nn hC
      hka (mul_nonneg hKcapAmp hKcapMass) hMassNN (haCap.trans hCapBase) (hbCap.trans hCapBase)
      (hcCap.trans hCapBase) hVcap hqX
      (by
        dsimp only [Xbase]; nlinarith only [mul_le_mul_of_nonneg_right hq₁ hT₀])
      hM₀cap (hCcap.trans (mul_le_mul_of_nonneg_left (hbCap.trans hCapBase) zero_le_two)) hKX
  rw [← hrOrder] at hBudget
  dsimp only [B₂, Kmass]
  rw [hPdef]
  have hAc : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hBudget hAc

/-- Bound the zero frequency by the squared mass using the common window cap
and the unit cutoff norm. No count of residue classes enters this estimate. -/
private theorem poisson_zero_mass_le (q : ℕ) {a₀ b₀ c₀ P₀ C M₀ Mcap mass : ℝ} (ha₀ : 0 < a₀)
    (hb₀ : 0 < b₀) (hc₀ : 0 < c₀) (hP₀ : 0 < P₀) (haCap : a₀ ≤ Mcap) (hbCap : b₀ ≤ Mcap)
    (hcCap : c₀ ≤ Mcap) (hM₀cap : M₀ ≤ 2 * a₀) (hC : 0 ≤ C) (hCcap : C ≤ 2 * b₀)
    (hMassNN : 0 ≤ mass) :
    8 * M₀ * P₀ * c₀ *
        ((q.divisors.card : ℝ) * ‖poissonUnitCutoff.toLp 1‖ * (8 * b₀ * C) * mass) ^ 2 ≤
      16384 * P₀ * (q.divisors.card : ℝ) ^ 2 * Mcap ^ 6 * mass ^ 2 := by
  exact
    dyadic_zero_mass_coeff_le (ha₀.le.trans haCap) hb₀.le hc₀.le hP₀.le hC
      (Nat.cast_nonneg q.divisors.card) hMassNN (norm_nonneg _)
      (hM₀cap.trans (mul_le_mul_of_nonneg_left haCap zero_le_two)) hbCap hcCap
      (hCcap.trans (mul_le_mul_of_nonneg_left hbCap zero_le_two)) poissonUnitCutoff_norm_toLp_le

/-- Combine the four remainder bounds at a common mass. Only the high-frequency
bound already includes the size of the residue set. Its upper bound replaces
the actual size after collecting the nonnegative coefficients. -/
private theorem poisson_remainders_le {A Φ m e z f g E Z F G : ℝ} (hA : 0 ≤ A) (hcap : A ≤ Φ)
    (hZ : 0 ≤ Z) (hF : 0 ≤ F) (hG : 0 ≤ G) (he : e ≤ E) (hz : z ≤ Z * m ^ 2) (hf : f ≤ F * m ^ 2)
    (hg : g ≤ A * (G * m ^ 2)) :
    e * m ^ 2 + 3 * A * (z + f) + g ≤ (E + Φ * (3 * (Z + F) + G)) * m ^ 2 := by
  have h₃ : (0 : ℝ) ≤ 3 := by norm_num only
  refine le_trans ?_ (mass_coeff_mono hcap (add_nonneg (mul_nonneg h₃ (add_nonneg hZ hF)) hG))
  exact
    add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right he (sq_nonneg m))
        (mul_le_mul_of_nonneg_left (add_le_add hz hf) (mul_nonneg h₃ hA)))
      hg

/-- Enlarge the slope set and the retained count to the full signed window.
The common cap bounds all three scales. The coefficient estimate with
width parameter 4P gives the factor 184320 in the main term. -/
private theorem poisson_main_coeff_le {q : ℕ} [NeZero q] (Nτ : ℕ) {U : Finset ℤ}
    {a₀ b₀ c₀ Mcap M₀ C P₀ T : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hc₀ : 0 < c₀) (haCap : a₀ ≤ Mcap)
    (hbCap : b₀ ≤ Mcap) (hcCap : c₀ ≤ Mcap) (hM₀cap : M₀ ≤ 2 * a₀) (hC : 0 ≤ C) (hCcap : C ≤ 2 * b₀)
    (hP : 1 ≤ P₀) (hTpos : 0 < T)
    (hIsub : (∑ j ∈ U, |(j : ℝ)|⁻¹) ≤ ∑ j ∈ signedSlopeWindow a₀, |(j : ℝ)|⁻¹) :
    let R₀ := P₀ * (q : ℝ) / c₀
    let L := 4 * P₀ * (q : ℝ) * T / b₀
    let ψ₁ := scaledSchwartzCutoff poissonUnitCutoff (mul_pos zero_lt_two hc₀).ne'
    let N₀ := (⌊2 * ((M₀ * R₀) / (q : ℝ)) + 1⌋₊ * (2 * Nτ) : ℕ)
    let weight :=
      3 * (N₀ : ℝ) * ((q.divisors.card : ℝ) * ‖ψ₁.toLp 1‖) ^ 2 * (∑ j ∈ U, |(j : ℝ)|⁻¹) *
        (2 * (R₀ / (q : ℝ))) *
        C ^ 2
    weight * (L * ‖poissonUnitCutoff.toLp 1‖ / T) ≤
      184320 * (Nτ : ℝ) * (q.divisors.card : ℝ) ^ 3 * P₀ ^ 3 * (q.totient : ℝ) * Mcap ^ 2 := by
  intro R₀ L ψ₁ N₀ weight
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hP₀ := zero_lt_one.trans_le hP
  have hR₀ : 0 < R₀ := div_pos (mul_pos hP₀ hq) hc₀
  have hL : 0 < L := div_pos (mul_pos (mul_pos (mul_pos zero_lt_four hP₀) hq) hTpos) hb₀
  have hM₀R : M₀ * R₀ / (q : ℝ) ≤ 2 * a₀ * R₀ / (q : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM₀cap hR₀.le) hq.le
  let Nmax : ℕ := ⌊2 * (2 * a₀ * R₀ / (q : ℝ)) + 1⌋₊ * (2 * Nτ)
  have hNmax : N₀ ≤ Nmax :=
    Nat.mul_le_mul_right _
      (Nat.floor_mono (add_le_add_left (mul_le_mul_of_nonneg_left hM₀R zero_le_two) 1))
  have hMainExact :=
    dyadic_nonzero_coefficient_le (q := q) Nτ ha₀ hb₀ hc₀ haCap hbCap hcCap hR₀.le hL.le hTpos hP
      (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 4) hP₀.le) (show R₀ ≤ P₀ * (q : ℝ) / c₀ from le_rfl)
      (show L ≤ (4 * P₀) * (q : ℝ) * T / b₀ from le_rfl)
  refine le_trans ?_ (hMainExact.trans_eq (by ring))
  exact
    main_window_coeff_mono hq hTpos (Nat.cast_le.mpr hNmax) (Nat.cast_nonneg Nmax) (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (abs_nonneg _)) hIsub
      (mul_nonneg zero_le_two (div_nonneg hR₀.le hq.le)) hC hCcap (mul_nonneg hL.le (norm_nonneg _))

/-- Bound the zero-frequency square by the input mass squared. Apply the
reciprocal-slope estimate to the L1 norms before cancelling the modulus
in the radius and scaling the cutoff norm. -/
private theorem poisson_zero_window_le {q : ℕ} {V U D : Finset ℤ} (F : ℤ → SchwartzMap ℝ ℂ)
    {M₀ P₀ c₀ W₀ : ℝ} (hq : (0 : ℝ) < q) (hM₀nn : 0 ≤ M₀) (hP₀ : 0 < P₀) (hc₀ : 0 < c₀)
    (hSum :
      ∀ e : ℤ → ℝ,
        (∀ b, 0 ≤ e b) →
          (∑ j ∈ U, ∑ b ∈ V ×ˢ D, |(j : ℝ) / (b.2 : ℝ)|⁻¹ * e b.1) ≤ W₀ * ∑ b ∈ V, e b) :
    let R₀ := P₀ * (q : ℝ) / c₀
    let ψ₁ := scaledSchwartzCutoff poissonUnitCutoff (mul_pos zero_lt_two hc₀).ne'
    let τ : ℝ := q.divisors.card
    let mass := ∑ b ∈ V, ‖(F b).toLp 1‖
    let Z := ∑ j ∈ U, τ * ‖ψ₁.toLp 1‖ * ∑ b ∈ V ×ˢ D, |(j : ℝ) / (b.2 : ℝ)|⁻¹ * ‖(F b.1).toLp 1‖
    2 * (M₀ * R₀ / (q : ℝ)) * Z ^ 2 ≤
      8 * M₀ * P₀ * c₀ * (τ * ‖poissonUnitCutoff.toLp 1‖ * W₀ * mass) ^ 2 := by
  intro R₀ ψ₁ τ mass Z
  have hR₀ : 0 < R₀ := div_pos (mul_pos hP₀ hq) hc₀
  have hτnorm : 0 ≤ τ * ‖ψ₁.toLp 1‖ := mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have hZ : Z ≤ τ * ‖ψ₁.toLp 1‖ * (W₀ * mass) := by
    dsimp only [Z]
    rw [← Finset.mul_sum]
    exact
      mul_le_mul_of_nonneg_left
        (hSum (fun b ↦ ‖(F b).toLp 1 MeasureTheory.volume‖)
          (fun b ↦ norm_nonneg ((F b).toLp 1 MeasureTheory.volume)))
        hτnorm
  have hZnn : 0 ≤ Z :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg hτnorm
        (Finset.sum_nonneg fun b _ ↦ mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (norm_nonneg _))
  have hscale : 0 ≤ 2 * (M₀ * R₀ / (q : ℝ)) :=
    mul_nonneg zero_le_two (div_nonneg (mul_nonneg hM₀nn hR₀.le) hq.le)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hZnn hZ 2) hscale).trans_eq ?_
  have hRscale : R₀ / (q : ℝ) = P₀ / c₀ := by
    dsimp only [R₀]
    rw [div_right_comm, mul_div_cancel_right₀ _ hq.ne']
  have hcut : ‖ψ₁.toLp 1‖ = (2 * c₀) * ‖poissonUnitCutoff.toLp 1‖ :=
    norm_scaled_cutoff_toLp_one _ (mul_pos zero_lt_two hc₀)
  rw [mul_div_assoc, hRscale, hcut]
  change 2 * (M₀ * (P₀ / c₀)) * (τ * (2 * c₀ * _) * (W₀ * mass)) ^ 2 = _
  exact zero_window_scale M₀ P₀ c₀ τ W₀ _ mass hc₀.ne'

/-- Control the first remainder using the derivative norm of the unit cutoff.
Apply the reciprocal-slope estimate to the nonnegative input energies,
then use their sum bound. The count multiplies the weighted energy once. -/
private theorem poisson_first_window_le {q : ℕ} {V U D : Finset ℤ} (F : ℤ → SchwartzMap ℝ ℂ)
    (m₀ : ℕ) {P₀ c₀ W₀ B : ℝ} (hq : (0 : ℝ) < q) (hc₀ : 0 < c₀) (hP₀ : 0 < P₀) (hWeight : 0 ≤ W₀)
    (hInput : (∑ b ∈ V, ∫ x : ℝ, ‖F b x‖ ^ 2) ≤ B)
    (hSum :
      ∀ e : ℤ → ℝ,
        (∀ b, 0 ≤ e b) →
          (∑ j ∈ U, ∑ b ∈ V ×ˢ D, |(j : ℝ) / (b.2 : ℝ)|⁻¹ * e b.1) ≤ W₀ * ∑ b ∈ V, e b) :
    let R₀ := P₀ * (q : ℝ) / c₀
    let ψ₁ := scaledSchwartzCutoff poissonUnitCutoff (mul_pos zero_lt_two hc₀).ne'
    let lattice := ∑' n : ℤ, if n = 0 then 1 else 2 * (|(n : ℝ)| ^ 2)⁻¹
    let P := V ×ˢ D
    let s (j : ℤ) (b : ℤ × ℤ) := (j : ℝ) / (b.2 : ℝ)
    let D₁ := ((2 * Real.pi) ^ (m₀ + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m₀ + 2) poissonUnitCutoff x‖
    let E₁ :=
      (((q : ℝ) ^ 2 / c₀ + c₀ / (2 * P₀ ^ 2)) * (q.divisors.card : ℝ) * D₁ * ((2 * P₀)⁻¹) ^ m₀) *
        lattice
    let count := (U.card : ℝ) * (P.card : ℝ)
    let energy := ∑ j ∈ U, ∑ b ∈ P, |s j b|⁻¹ * ∫ x : ℝ, ‖F b.1 x‖ ^ 2
    let deriv := ((2 * Real.pi) ^ (m₀ + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m₀ + 2) ψ₁ x‖
    let raw :=
      poissonFirstRadiusFactor R₀ * ((q.divisors.card : ℝ) * deriv * (((q : ℝ)⁻¹) ^ (m₀ + 2))⁻¹) *
        (R₀ ^ m₀)⁻¹ *
        lattice
    raw ^ 2 * count * energy ≤ E₁ ^ 2 * count * (W₀ * B) := by
  intro R₀ ψ₁ lattice P s D₁ E₁ count energy deriv raw
  have hInputNN (b : ℤ) : 0 ≤ ∫ x : ℝ, ‖F b x‖ ^ 2 :=
    MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hCount : 0 ≤ count := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hEnergy : 0 ≤ energy :=
    Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (hInputNN _)
  have hFirst : raw ^ 2 * (count * energy) ≤ E₁ ^ 2 * (count * energy) :=
    first_poisson_dyadic_moment_le poissonUnitCutoff m₀ hq hc₀ hP₀ (Nat.cast_nonneg q.divisors.card)
      (mul_nonneg hCount hEnergy)
  have he := hSum (fun b ↦ ∫ x : ℝ, ‖F b x‖ ^ 2) hInputNN
  rw [mul_assoc (raw ^ 2) count, mul_assoc (E₁ ^ 2) count]
  exact
    hFirst.trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hInput hWeight)) hCount)
        (sq_nonneg _))

/-- Specialize both Poisson cutoffs in the spatial moment to dyadic windows.
The first remainder is bounded using the unit cutoff derivative norm, and the
second uses the identity that its width times its radius is twice the enlargement. -/
theorem affine_moment_le_dyadic_poisson {q k : ℕ} [NeZero q] (V D U : Finset ℤ)
    (A : Finset (ZMod q)) (hAcap : A.card ≤ q.totient) (F : ℤ → SchwartzMap ℝ ℂ)
    (hU : ∀ j ∈ U, j ≠ 0) {b₀ c₀ P₀ : ℝ} (hb₀ : 0 < b₀) (hc₀ : 0 < c₀) (hbc : b₀ ≤ c₀) (hP : 1 ≤ P₀)
    (hDmin : ∀ d ∈ D, b₀ ≤ (d : ℝ)) (m₀ r : ℕ) (hk : 0 < k) {M₀ a₀ : ℝ} (ha₀ : 0 < a₀)
    (hmin₀ : ∀ j ∈ U, a₀ ≤ |(j : ℝ)|) (hUwin : U ⊆ signedSlopeWindow a₀)
    (hDwin : D ⊆ positiveSlopeWindow b₀) (hM₀nn : 0 ≤ M₀) (hM₀ : ∀ j ∈ U, |(j : ℝ)| ≤ M₀)
    (hM₀cap : M₀ ≤ 2 * a₀) (ψ : ℝ → ℝ) (f : ℤ → ℝ → ℝ)
    (hF : ∀ b, (F b : ℝ → ℂ) = fun x ↦ (f b x : ℂ)) (X Y : ℤ → ℝ) {T B H M C : ℝ} (hC : 0 ≤ C)
    (hD₀ : ∀ d ∈ D, 0 ≤ (d : ℝ) ∧ (d : ℝ) ≤ C) (hCcap : C ≤ 2 * b₀) {Mcap : ℝ} (haCap : a₀ ≤ Mcap)
    (hbCap : b₀ ≤ Mcap) (hcCap : c₀ ≤ Mcap) (hf : ∀ j ∈ V, MeasureTheory.Integrable (f j))
    (hf₀ : ∀ j x, 0 ≤ f j x) (hf₂ : ∀ j ∈ V, MeasureTheory.MemLp (f j) 2 MeasureTheory.volume)
    (hX : ∀ b ∈ V, ∀ a ∈ D, ∀ x, f b x ≠ 0 → |(a : ℝ) * x| ≤ X a)
    (hY : ∀ j ∈ V, ∀ d ∈ D, ∀ x, f j x ≠ 0 → |x| ≤ Y d)
    (hN : ∀ a ∈ D, ∀ d ∈ D, X a + |(d : ℝ)| * (H + Y d) ≤ M) (K₀ K₁ : ℝ)
    (hFourier₀ :
      ∀ ξ : ℝ, (2 * Real.pi * |ξ|) ^ r * (∑ b ∈ V, ‖FourierTransform.fourier (F b : ℝ → ℂ) ξ‖) ≤ K₀)
    (hFourier₁ :
      ∀ ξ : ℝ,
        |T⁻¹ * ξ| *
            ((2 * Real.pi * |ξ|) ^ r * (∑ b ∈ V, ‖FourierTransform.fourier (F b : ℝ → ℂ) ξ‖)) ≤
          K₁)
    {Smax D₂ K : ℝ} (hSmax : 0 ≤ Smax) (hD₂ : 0 ≤ D₂) (hKamp : 0 ≤ K)
    (hSbound : ∀ b ∈ V, ∀ x, ‖F b x‖ ≤ Smax)
    (hSup : ∀ B : ℝ, (∀ b ∈ V, ∀ x, ‖F b x‖ ≤ B) → Smax ≤ B)
    (hDecay₂ : ∀ ξ : ℝ, ξ ^ 2 * (∑ b ∈ V, ‖FourierTransform.fourier (F b : ℝ → ℂ) ξ‖) ≤ D₂ * Smax)
    (hAmp : K₀ + K₁ ≤ (2 * Real.pi * T) ^ r * K * Smax) {ε : ℝ} (hε : 0 < ε)
    (hCapBase : Mcap ≤ (q : ℝ) * T) {δmass KcapMass : ℝ} (hKcapMass : 0 ≤ KcapMass)
    (hMassPoly : 2 * (Real.pi * (1 + 2 * Real.pi * D₂)) ≤ KcapMass * ((q : ℝ) * T) ^ δmass)
    (hVcap : (V.card : ℝ) ≤ (q : ℝ) * T) {δamp KcapAmp : ℝ} (hKcapAmp : 0 ≤ KcapAmp)
    (hAmpPoly : K ≤ KcapAmp * ((q : ℝ) * T) ^ δamp)
    (hrOrder : r = Classical.choose (exists_poisson_high_budget (δ := δamp + δmass) hε))
    (hmFirstOrder : m₀ = Classical.choose (exists_poisson_first_budget (δ := δmass) hε)) (m : ℕ)
    (hmOrder :
      m = Classical.choose (exists_poisson_second_moment (δ := 1 + ε + (2 + ε) / (k : ℝ)) hε))
    (hPdef : P₀ = 2 * ((q : ℝ) * T) ^ ε) (hT₁ : 1 ≤ T) (hψI : MeasureTheory.Integrable ψ)
    (hψ : ∀ x, 0 ≤ ψ x) (hm : Measurable ψ) (hB : ∀ x, ψ x ≤ B) (hψs : ∀ x, ψ x ≠ 0 → |x| < H)
    (hT : ∀ d ∈ D, ∀ x, |x| < b₀ * (2 * T)⁻¹ / |(d : ℝ)| → T ≤ ψ x) :
    let Krep := 20 * (14 * (NumberTheory.Heilbronn.divisorPowerBoundConstant k : ℝ)) ^ (1 / (k : ℝ))
    let χ := poissonUnitCutoff
    let X₀ := P₀ * T * a₀ / b₀
    let R₀ := P₀ * (q : ℝ) / c₀
    let S₀ := Finset.Icc ⌈-c₀⌉ ⌊c₀⌋
    let Bτ :=
      ((NumberTheory.Heilbronn.divisorPowerBoundConstant k : ℝ) *
          ((q : ℝ) * X₀ + max 0 M₀ * R₀ + 1)) ^
        (1 / (k : ℝ))
    let Nτ := ⌊Bτ⌋₊
    let D₁ := ((2 * Real.pi) ^ (m₀ + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m₀ + 2) poissonUnitCutoff x‖
    let mass := ∑ b ∈ V, ∫ x : ℝ, f b x
    let Q := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ y : ℝ, ‖iteratedDeriv (m + 2) χ y‖
    let W := Finset.Icc ⌈-M⌉ ⌊M⌋
    let J :=
      affineGcdMoment q (affineSlopeBlock V D D (fun _ _ ↦ W)) (fun i ↦ i.1) (fun i ↦ i.2.1)
        (fun i ↦ i.2.2.1) (fun i ↦ i.2.2.2) (V.image Neg.neg) (fun j ↦ affineSmooth ψ (f j))
    let mainBound :=
      184320 * (Nτ : ℝ) * (q.divisors.card : ℝ) ^ 3 * P₀ ^ 3 * (q.totient : ℝ) * Mcap ^ 2
    let lattice := ∑' n : ℤ, if n = 0 then 1 else 2 * (|(n : ℝ)| ^ 2)⁻¹
    let secondBound := 589824 * Krep * (Q * lattice)
    let firstDeriv := D₁ * lattice
    let firstBound := 1152 * firstDeriv ^ 2 * KcapMass
    let highBound := 4608 * Real.pi * (KcapAmp * KcapMass) ^ 2
    let zeroBound := 16384 * P₀ * (q.divisors.card : ℝ) ^ 2 * Mcap ^ 6
    let massBound := secondBound + (q.totient : ℝ) * (3 * (zeroBound + firstBound) + highBound)
    affineGcdMoment q (affineSlopeBlock V U D (fun _ _ ↦ S₀)) (fun i ↦ i.1) (fun i ↦ i.2.1)
        (fun i ↦ i.2.2.1) (fun i ↦ i.2.2.2) (A.image (fun a ↦ (a.val : ℤ))) f ≤
      mainBound * (Real.sqrt (∑ b ∈ V, ∫ x : ℝ, f b x ^ 2) * Real.sqrt J) +
        massBound * mass ^ 2 := by
  intro Krep χ X₀ R₀ S₀ Bτ Nτ D₁ mass Q W J mainBound lattice secondBound firstDeriv firstBound
    highBound zeroBound massBound
  let W₀ := 8 * b₀ * C
  let P := V ×ˢ D
  let E₁ :=
    (((q : ℝ) ^ 2 / c₀ + c₀ / (2 * P₀ ^ 2)) * (q.divisors.card : ℝ) * D₁ * ((2 * P₀)⁻¹) ^ m₀) *
      ∑' n : ℤ, if n = 0 then 1 else 2 * (|(n : ℝ)| ^ 2)⁻¹
  let Kmass := K * (2 * (Real.pi * (1 + 2 * Real.pi * D₂))) * mass
  let B₂ :=
    (A.card : ℝ) * ((V.card : ℝ) * (48 * a₀ * b₀ * c₀)) ^ 2 * (q : ℝ) ^ 2 *
      (M₀ / (P₀ * a₀)) ^ (2 * r) *
      (C / a₀) *
      (Kmass ^ 2 * (Real.pi * T))
  let Bz :=
    8 * M₀ * P₀ * c₀ *
      ((q.divisors.card : ℝ) * ‖poissonUnitCutoff.toLp 1‖ * W₀ * ∑ b ∈ V, ∫ x : ℝ, f b x) ^ 2
  let B₁ :=
    E₁ ^ 2 * ((U.card : ℝ) * (P.card : ℝ)) *
      (W₀ * ((2 * (Real.pi * (1 + 2 * Real.pi * D₂))) * mass ^ 2))
  let L := 4 * P₀ * (q : ℝ) * T / b₀
  let R := b₀ * (2 * T)⁻¹ / (q : ℝ)
  let ψ₁ := scaledSchwartzCutoff poissonUnitCutoff (mul_pos zero_lt_two hc₀).ne'
  let E :=
    Q * L * (1 + R ^ 2) * ((2 * P₀) ^ (m + 2))⁻¹ *
      ∑' n : ℤ, if n = 0 then 1 else 2 * (|(n : ℝ)| ^ 2)⁻¹
  let N₀ := (⌊2 * ((M₀ * R₀) / (q : ℝ)) + 1⌋₊ * (2 * Nτ) : ℕ)
  let weight :=
    3 * (N₀ : ℝ) * ((q.divisors.card : ℝ) * ‖ψ₁.toLp 1‖) ^ 2 * (∑ j ∈ U, |(j : ℝ)|⁻¹) *
      (2 * (R₀ / (q : ℝ))) *
      C ^ 2
  let S := Finset.Icc ⌈-(2 * c₀)⌉ ⌊2 * c₀⌋
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hP₀ := zero_lt_one.trans_le hP
  have hT₀ := zero_le_one.trans hT₁
  obtain ⟨hX₀, hR₀, hL, hR, hLR, _, hplateau⟩ :=
    poisson_dyadic_window_choices hq ha₀ hb₀ hc₀ hbc hT₁ hP
  have hK := poisson_cutoff_covers_block hL hplateau
  have hInvSlope := poisson_inv_slope_le ha₀ hC hmin₀ hD₀
  have hSum := poisson_inv_sum_le V ha₀ hb₀ hC hUwin hDwin hInvSlope
  have hMassNN : 0 ≤ mass := Finset.sum_nonneg fun b _ ↦ MeasureTheory.integral_nonneg (hf₀ b)
  have hnorm (b : ℤ) : ‖(F b).toLp 1‖ = ∫ x : ℝ, f b x :=
    poisson_input_norm_eq_mass _ _ (hF b) (hf₀ b)
  have hMass : Smax ≤ 2 * (Real.pi * (1 + 2 * Real.pi * D₂)) * mass := by
    simpa only [hnorm, mass] using schwartz_family_sup_le_mass V F hSmax hD₂ hSup hDecay₂
  let main := Real.sqrt (∑ b ∈ V, ∫ x : ℝ, f b x ^ 2) * Real.sqrt J
  let mainCoeff := weight * (L * ‖χ.toLp 1‖ / T)
  have hTpos := zero_lt_one.trans_le hT₁
  have hIsub : (∑ j ∈ U, |(j : ℝ)|⁻¹) ≤ ∑ j ∈ signedSlopeWindow a₀, |(j : ℝ)|⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hUwin (fun j _ _ ↦ inv_nonneg.mpr (abs_nonneg _))
  have hMain : mainCoeff ≤ mainBound :=
    poisson_main_coeff_le (q := q) Nτ ha₀ hb₀ hc₀ haCap hbCap hcCap hM₀cap hC hCcap hP hTpos hIsub
  let secondCoeff := weight * (D.card : ℝ) ^ 2 * (q : ℝ) * E
  let Xbase := (q : ℝ) * T
  have hq₁ : 1 ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hXbase : 1 ≤ Xbase := one_le_mul_of_one_le_of_one_le hq₁ hT₁
  have hqX : (q : ℝ) ≤ Xbase := le_mul_of_one_le_right hq.le hT₁
  have hτX : (q.divisors.card : ℝ) ≤ Xbase :=
    ((Nat.cast_le (α := ℝ)).mpr (Nat.card_divisors_le_self q)).trans hqX
  have hSecondBound : secondCoeff ≤ secondBound :=
    poisson_second_coeff_le hk hε hT₁ ha₀ hb₀ hc₀ hbc hDwin hM₀cap hC hCcap haCap hbCap hcCap
      hCapBase hPdef hXbase hqX hτX hIsub hmOrder
  have hFirstNN : 0 ≤ firstBound :=
    mul_nonneg (mul_nonneg (by norm_num only) (sq_nonneg firstDeriv)) hKcapMass
  have hHighNN : 0 ≤ highBound :=
    mul_nonneg (mul_nonneg (by norm_num only) Real.pi_pos.le) (sq_nonneg _)
  have hZeroNN : 0 ≤ zeroBound :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num only) hP₀.le) (sq_nonneg _))
      (pow_nonneg (ha₀.le.trans haCap) 6)
  have hFirstBound : B₁ ≤ firstBound * mass ^ 2 :=
    poisson_first_mass_le hε ha₀ hb₀ hbc hUwin hDwin hC hCcap haCap hbCap hcCap hD₂ hMassNN hVcap
      hCapBase hKcapMass hMassPoly hmFirstOrder hPdef hXbase hqX hτX
  have hHighBound : B₂ ≤ (A.card : ℝ) * (highBound * mass ^ 2) :=
    poisson_high_mass_le A hε ha₀ hb₀ hc₀ hM₀nn hM₀cap hC hCcap haCap hbCap hcCap hD₂ hKamp hMassNN
      hCapBase hKcapMass hMassPoly hVcap hKcapAmp hAmpPoly hrOrder hPdef hXbase hqX hT₀ hq₁
  have hZeroBound : Bz ≤ zeroBound * mass ^ 2 :=
    poisson_zero_mass_le q ha₀ hb₀ hc₀ hP₀ haCap hbCap hcCap hM₀cap hC hCcap hMassNN
  have hMassCoeff :=
    poisson_remainders_le (Nat.cast_nonneg _) (Nat.cast_le.mpr hAcap) hZeroNN hFirstNN hHighNN
      hSecondBound hZeroBound hFirstBound hHighBound
  refine
    le_trans (b := mainCoeff * main + secondCoeff * mass ^ 2 + 3 * (A.card : ℝ) * (Bz + B₁) + B₂) ?_
      ?_
  swap
  · have hhmain :=
      mul_le_mul_of_nonneg_right hMain
        (show 0 ≤ main from mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    simpa only [add_assoc] using add_le_add hhmain hMassCoeff
  refine le_of_mul_le_mul_left (a := (q : ℝ) * T) ?_ (mul_pos hq hTpos)
  have hnormalize :=
    normalize_window_moment (q : ℝ) T (N₀ : ℝ) (A.card : ℝ) (L * ‖χ.toLp 1‖) main E
      ((D.card : ℝ) ^ 2) Bz B₁ B₂ (((q.divisors.card : ℝ) * ‖ψ₁.toLp 1‖) ^ 2) (∑ j ∈ U, |(j : ℝ)|⁻¹)
      (2 * (R₀ / (q : ℝ))) (C ^ 2) mass hTpos.ne'
  refine le_trans ?_ hnormalize.le
  · have hχ (x : ℝ) (hx : 1 < |x|) : χ x = 0 := (poissonUnitCutoff_spec x).2.2.2.2 hx.le
    have hχ₀ (x : ℝ) : 0 ≤ (χ x).re := (poissonUnitCutoff_spec x).2.1
    have hχreal (x : ℝ) : ((χ x).re : ℂ) = χ x := (poissonUnitCutoff_spec x).1
    have hs := poisson_scaled_cutoff_integer_spec (mul_pos zero_lt_two hc₀)
    rw [show (2 * c₀) / 2 = c₀ by ring] at hs
    have hqR : (q : ℝ) * R = b₀ * (2 * T)⁻¹ := mul_div_cancel₀ _ hq.ne'
    have hT' (d : ℤ) (hd : d ∈ D) (x : ℝ) (hx : |x| < (q : ℝ) * R / |(d : ℝ)|) : T ≤ ψ x :=
      hT d hd x (hqR ▸ hx)
    have hD (d : ℤ) (hd : d ∈ D) : d ≠ 0 := by exact_mod_cast (hb₀.trans_le (hDmin d hd)).ne'
    have h :=
      affine_moment_le_smoothed_poisson V D U S₀ S A F hU ψ₁ hD χ hL hR hR₀ m₀ r hk hX₀ ha₀ hmin₀
        hM₀nn hM₀ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 hχ hχ₀ hχreal m ψ f hF X Y hC hD₀ hf hf₀ hf₂ hX hY
        hN hT₀ hψI hψ hm hB hψs hT' hK
    have hE := congrArg (fun x : ℝ ↦ x * lattice) (second_poisson_remainder_scale (D := Q) m hL hR)
    rw [show L * R = 2 * P₀ from hLR, mul_assoc L] at hE
    refine h.trans ?_
    dsimp only
    rw [hE, poisson_tail_scale P₀ T a₀ b₀ _ r, poisson_second_mass_eq V D (fun j ↦ ∫ x : ℝ, f j x)]
    dsimp only [main]
    refine moment_residuals_mono (Nat.cast_nonneg A.card) (mul_nonneg hq.le hT₀) ?_ ?_ ?_
    · have hz := poisson_zero_window_le F hq hM₀nn hP₀ hc₀ hSum
      simpa only [hnorm] using hz
    · exact
        poisson_first_window_le F m₀ hq hc₀ hP₀
          (mul_nonneg (mul_nonneg (by norm_num only) hb₀.le) hC)
          (poisson_energy_le_mass_sq V F f hF hf₀ hSbound hMassNN hMass) hSum
    · have hAng : 0 ≤ (2 * Real.pi * T) ^ r :=
        pow_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hT₀) r
      have hKmass : K₀ + K₁ ≤ (2 * Real.pi * T) ^ r * Kmass := by
        simpa only [Kmass, mul_assoc] using
          hAmp.trans (mul_le_mul_of_nonneg_left hMass (mul_nonneg hAng hKamp))
      exact
        dyadic_affine_tail_le V D U S A F r ha₀ hb₀ hc₀ hbc hP₀ hT₁ hM₀nn hC hM₀ hDmin hInvSlope
          hUwin hDwin rfl hFourier₀ hFourier₁ hKmass

end PseudoPrime.AnalyticNumberTheory.LogFreeDensity
