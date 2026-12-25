/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPhaseDrift
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPackedBand

/-! # Selected conjugate pairs in the histogram average -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The critical-line point for a real ordinate. This parametrizes
the positive representatives of the selected conjugate pairs. -/
private noncomputable def bandZero (y : ℝ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I

/-- Taking the imaginary part recovers the ordinate used by the grid. -/
private theorem band_zero_im (y : ℝ) : (bandZero y).im = y := by
  simp only [bandZero, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
    Complex.I_re, Complex.ofReal_re, zero_add, mul_one, mul_zero, add_zero]

/-- A certified ordinate lies in the positive ledger once the cutoff
exceeds the sum of the selected positive heights. -/
private theorem band_zero_mem {n : ℕ} {g : Fin n → ℝ} {A B M P D R : ℝ} (hg : BandData g A B M P D)
    (hr : 0 ≤ R) (hR : ∑ i, g i ≤ R) (i : Fin n) :
    bandZero (g i) ∈ (zerosUpTo R).filter (fun ρ ↦ 0 < ρ.im) := by
  have hp := hg.2.1
  rw [Finset.mem_filter, mem_zerosUpTo hr, band_zero_im, abs_of_pos (hp i)]
  refine
    ⟨⟨hg.2.2.1 i, ?_, (Finset.single_le_sum (fun j _ ↦ (hp j).le) (Finset.mem_univ i)).trans hR⟩,
      hp i⟩
  simp only [bandZero, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  norm_num only

/-- Select each positive ordinate once and use conjugation for its
partner. Extra multiplicities remain in the nonnegative savings. -/
private theorem selected_le_total (hRH : RiemannHypothesis) {n : ℕ} {g : Fin n → ℝ}
    {A B M P D R H σ : ℝ} (hg : BandData g A B M P D) (hr : 0 ≤ R) (hR : ∑ i, g i ≤ R) (hh : 0 < H)
    (hs : σ = 1 ∨ σ = -1) (L : ℝ) :
    2 * ∑ i, windowSaving L H σ (bandZero (g i)) ≤ ∑ ρ ∈ zerosUpTo R, windowSaving L H σ ρ := by
  classical
  have hc (ρ : ℂ) (hρ : ρ ∈ zerosUpTo R) :
    windowSaving L H σ ((starRingEnd ℂ) ρ) = windowSaving L H σ ρ := by
    obtain ⟨hz, hn, _⟩ := (mem_zerosUpTo hr).mp hρ
    have hp := (mul_pos two_pos Real.pi_pos).trans (zero_height_gt_two_pi hRH hz hn)
    apply window_saving_conj
    intro he
    rw [he, Complex.one_im, abs_zero] at hp
    exact (lt_irrefl _ hp)
  have hi : Function.Injective (fun i ↦ bandZero (g i)) := by
    intro i j h
    exact
      hg.1.injective ((band_zero_im _).symm.trans ((congrArg Complex.im h).trans (band_zero_im _)))
  have hu :
    Finset.univ.image (fun i ↦ bandZero (g i)) ⊆ (zerosUpTo R).filter (fun ρ ↦ 0 < ρ.im) := by
    intro ρ hρ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hρ
    exact band_zero_mem hg hr hR i
  rw [zero_sum_eq_two_positive hRH hr _ hc, ← Finset.sum_image hi.injOn]
  exact
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hu
        (fun _ hρ _ ↦ window_saving_nonneg hRH hh hs hr L (Finset.mem_filter.mp hρ).1))
      two_pos.le

/-- Add the one-copy estimates and use the exact center phase.
Only the number of selected pairs enters the drift error. -/
theorem band_saving_le_total (hRH : RiemannHypothesis) {n : ℕ} {g : Fin n → ℝ}
    {A B M P D R H σ L : ℝ} (hg : BandData g A B M P D) (hr : 0 ≤ R) (hR : ∑ i, g i ≤ R)
    (hh : 0 < H) (hs : σ = 1 ∨ σ = -1) (ha : A ≤ L) (hb : L ≤ B) :
    M - P - 6 * n * H ≤ ∑ ρ ∈ zerosUpTo R, windowSaving L H σ ρ := by
  have h (i : Fin n) :=
    window_saving_lower hRH hh hs hr L (Finset.mem_filter.mp (band_zero_mem hg hr hR i)).1
      (Finset.mem_filter.mp (band_zero_mem hg hr hR i)).2
  have hu :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)) two_pos.le
  simp only [band_zero_im, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hu
  have hp := abs_le.mp (hg.2.2.2.2.2 L ha hb)
  rw [zeroHeadPhase, Complex.re_sum] at hp
  have hm := hg.2.2.2.1
  simp only [div_eq_mul_inv, ← Finset.mul_sum] at hm
  unfold bandZero at hu
  simp only [div_eq_mul_inv, one_mul] at hu hp
  refine le_trans ?_ (selected_le_total hRH hg hr hR hh hs L)
  unfold bandZero
  rcases hs with rfl | rfl
  · linarith only [hm, hp.1, hu]
  · linarith only [hm, hp.2, hu]

/-- The drift of at most 5500 selected pairs is below one thousandth
at all heights in either averaging regime. -/
theorem band_drift_budget {n : ℕ} (hn : n ≤ 5500) {x K : ℝ} (hx : 0 < x) (hl : 43 ≤ Real.log x)
    (hk : K ∈ Set.Icc (0.38 : ℝ) 0.4) :
    6 * (n : ℝ) * (Real.log x / (2 * Real.pi * K) / Real.sqrt x) ≤ 0.001 := by
  obtain ⟨hh, hm, _⟩ := kernel_scale_range hx hl hk
  have he := (Nat.cast_le (α := ℝ)).mpr hn
  rw [Nat.cast_ofNat] at he
  linarith only [hm, mul_le_mul_of_nonneg_left hl hh.1.le, mul_le_mul_of_nonneg_left he hh.1.le]

/-- A grid bound on a single band yields the required saving at
every sufficiently large cutoff, without a simplicity assumption. -/
theorem band_saving_eventually (hRH : RiemannHypothesis) {n : ℕ} {g : Fin n → ℝ}
    {A B M P D x K σ : ℝ} (hg : BandData g A B M P D) (hn : n ≤ 5500) (hx : 0 < x)
    (hl : 43 ≤ Real.log x) (hk : K ∈ Set.Icc (0.38 : ℝ) 0.4) (hs : σ = 1 ∨ σ = -1)
    (ha : A ≤ Real.log x) (hb : Real.log x ≤ B) :
    let H := Real.log x / (2 * Real.pi * K) / Real.sqrt x
    ∀ᶠ R in Filter.atTop, M - P - 0.001 ≤ ∑ ρ ∈ zerosUpTo R, windowSaving (Real.log x) H σ ρ := by
  intro H
  refine (Filter.eventually_ge_atTop (max 0 (∑ i, g i))).mono fun R hR ↦ ?_
  obtain ⟨hr, hu⟩ := max_le_iff.mp hR
  exact
    (sub_le_sub_left (band_drift_budget hn hx hl hk) _).trans
      (band_saving_le_total hRH hg hr hu (kernel_scale_range hx hl hk).1.1 hs ha hb)

/-- Above log height 2120 only the nonnegativity of each saving is
needed. No ordinates or phase grid appear in this estimate. -/
theorem high_saving_eventually (hRH : RiemannHypothesis) {H L σ : ℝ} (hh : 0 < H)
    (hs : σ = 1 ∨ σ = -1) (hl : 2120 ≤ L) :
    ∀ᶠ R in Filter.atTop, gridSaving L ≤ ∑ ρ ∈ zerosUpTo R, windowSaving L H σ ρ := by
  have hg : gridSaving L = 0 := by
    rw [gridSaving, ite_eq_right (by linarith only [hl] : ¬L ≤ 200),
      ite_eq_right (by linarith only [hl] : ¬L < 700),
      ite_eq_right (by linarith only [hl] : ¬L < 1200),
      ite_eq_right (by linarith only [hl] : ¬L < 1600), ite_eq_right (not_lt.mpr hl)]
  rw [hg]
  exact
    (Filter.eventually_ge_atTop (0 : ℝ)).mono fun R hr ↦
      Finset.sum_nonneg fun _ hρ ↦ window_saving_nonneg hRH hh hs hr L hρ

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
