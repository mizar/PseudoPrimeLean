/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TruncatedSelbergLogSq
import PseudoPrime.AnalyticNumberTheory.AGP.CoarseProgressionSieve
import PseudoPrime.AnalyticNumberTheory.AGP.SelbergCutoffAbsorption

/-! # A coefficient-nine Selberg estimate at large progression scales -/

public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- At log scale at least 24, bound the squared sieve error using the
quarter-exponential cutoff and a totient ratio at most three. -/
private theorem nine_error {L r : ℝ} (hL : 24 ≤ L) (hr : 0 ≤ r) (hr₃ : r ≤ 3) :
    (8 * r * Real.exp (L / 4) * (1 + 3 * L / 8) ^ 2 / L) ^ 2 ≤ (r * Real.exp L / L) / 2 := by
  have hpos : (0 : ℝ) < L := (by norm_num only : (0 : ℝ) < 24).trans_le hL
  have hbound :=
    mul_le_mul_of_nonneg_left (selberg_error_absorb hL)
      (div_nonneg (mul_nonneg hr (Real.exp_nonneg L)) (sq_nonneg L))
  have hsq := mul_le_mul_of_nonneg_right hr₃ hr
  have hex : Real.exp L * Real.exp (-L / 2) = Real.exp (L / 4) ^ 2 := by
    rw [← Real.exp_add, ← Real.exp_natCast_mul]
    congr 1
    norm_num only [Nat.cast_ofNat]
    ring
  have h1 :
    (8 * r * Real.exp (L / 4) * (1 + 3 * L / 8) ^ 2 / L) ^ 2 ≤
      (r * Real.exp L / L ^ 2) * (192 * Real.exp (-L / 2) * (1 + 3 * L / 8) ^ 4) := by
    have h :=
      mul_le_mul_of_nonneg_right hsq
        (mul_nonneg (sq_nonneg (Real.exp (L / 4))) (pow_nonneg (sq_nonneg (1 + 3 * L / 8)) 2))
    calc
      _ = (64 * (r * r) * Real.exp (L / 4) ^ 2 * (1 + 3 * L / 8) ^ 4) / L ^ 2 := by ring
      _ ≤ (64 * (3 * r) * Real.exp (L / 4) ^ 2 * (1 + 3 * L / 8) ^ 4) / L ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg L)
        linarith only [h]
      _ = _ := by
        rw [← hex]; ring
  refine h1.trans (hbound.trans_eq ?_)
  rw [sq, ← div_div, ← mul_div_assoc, div_mul_cancel₀ _ hpos.ne']

/-- Above scale `exp 24`, progressions with totient ratio at most three
satisfy the coefficient-nine prime count bound. Use the logarithmic-square
Selberg mass at the floor of the fourth root. -/
theorem primeCountInProgression_le_nine {Y Q a : ℕ} (hQ : 0 < Q)
    (hscale : 24 ≤ Real.log ((Y : ℝ) / Q)) (hratio : (Q : ℝ) / Nat.totient Q ≤ 3) :
    (primeCountInProgression Y Q a : ℝ) ≤
      9 * Y / ((Nat.totient Q : ℝ) * Real.log ((Y : ℝ) / Q)) := by
  let M : ℝ := (Y : ℝ) / Q
  let L := Real.log M
  let r : ℝ := (Q : ℝ) / Nat.totient Q
  have hLp : 0 < L := (by norm_num only : (0 : ℝ) < 24).trans_le hscale
  have hQp : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hφp : (0 : ℝ) < Nat.totient Q := Nat.cast_pos.mpr (Nat.totient_pos.mpr hQ)
  have hMp : 0 < M := by
    rcases eq_or_lt_of_le (div_nonneg (Nat.cast_nonneg Y) hQp.le) with h | h
    · exact
        False.elim
          (hLp.ne'
            (by
              change Real.log M = 0
              rw [show M = 0 from h.symm, Real.log_zero]))
    · exact h
  have hM : Real.exp L = M := Real.exp_log hMp
  have hr : 1 ≤ r :=
    (le_div_iff₀ hφp).2
      (by
        rw [one_mul]
        exact Nat.cast_le.mpr (Nat.totient_le Q))
  let z := ⌊Real.exp (L / 4)⌋₊
  have hz₁ : 1 ≤ z :=
    (Nat.le_floor_iff (Real.exp_nonneg _)).2
      (by
        rw [Nat.cast_one]
        exact Real.one_le_exp (div_nonneg hLp.le (by norm_num only)))
  have hz : (z : ℝ) ≤ Real.exp (L / 4) := Nat.floor_le (Real.exp_nonneg _)
  have hlog : L / 4 ≤ Real.log ((z + 1 : ℕ) : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos (L / 4)) (Nat.lt_floor_add_one (Real.exp (L / 4))).le
    rwa [Real.log_exp, ← Nat.cast_succ] at h
  have hlogp : 0 < Real.log ((z + 1 : ℕ) : ℝ) := (div_pos hLp (by norm_num only)).trans_le hlog
  have hzpos : (0 : ℝ) < z := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hz₁)
  have hlogz := Real.log_le_log hzpos hz
  rw [Real.log_exp] at hlogz
  have hc : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have h₂ : 0 < Real.log 2 := (by norm_num only : (0 : ℝ) < 2 / 3).trans_le hc
  have hlogzr : Real.log z / Real.log 2 ≤ 3 * L / 8 := by
    apply (div_le_iff₀ h₂).2
    have h := mul_le_mul_of_nonneg_left hc (by linarith only [hLp] : 0 ≤ 3 * L / 8)
    nlinarith only [h, hlogz]
  let T := r * M / L
  have hT : 0 ≤ T := div_nonneg (mul_nonneg (zero_le_one.trans hr) hMp.le) hLp.le
  have hscaleEq : 9 * (Y : ℝ) / ((Nat.totient Q : ℝ) * L) = 9 * T := by
    dsimp only [T, r, M]
    rw [div_mul_div_comm, mul_comm (Q : ℝ), mul_div_mul_right _ _ hQp.ne', div_div, mul_div_assoc]
  change _ ≤ 9 * (Y : ℝ) / ((Nat.totient Q : ℝ) * L)
  rw [hscaleEq]
  have hbase := progressionPrimes_le_totient_log_sq (Y := Y) (a := a) hQ hz₁
  let P := (NumberTheory.PrimeProducts.primeSetLECoprime z Q).prod id
  have hP := (NumberTheory.PrimeProducts.primeProductLECoprime_data z Q).1
  have hmass := coarseProgressionSieveMassBound (Y := Y) (a := a) hP hQ
  let s := Real.log ((z + 1 : ℕ) : ℝ)
  have hinv : 2 * r / s ≤ 8 * r / L := by
    apply (div_le_div_iff₀ hlogp hLp).2
    have h := mul_le_mul_of_nonneg_left hlog (by linarith only [hr] : 0 ≤ 8 * r)
    nlinarith only [h]
  have hr₀ := zero_le_one.trans hr
  have hmain :
    (progressionBoundingSieve Y Q a P hP).totalMass * (2 * (Q : ℝ) / ((Nat.totient Q : ℝ) * s)) ≤
      8 * T + T / 4 := by
    have hm :=
      mul_le_mul hmass hinv (div_nonneg (by linarith only [hr]) hlogp.le)
        (by linarith only [hMp] : 0 ≤ M + 2)
    have hsmall := selberg_exp_neg_le (by linarith only [hscale] : (12 : ℝ) ≤ L)
    have he : Real.exp (-L) * M = 1 := by rw [← hM, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hmul := mul_le_mul_of_nonneg_right hsmall hMp.le
    have hMlarge : 64 ≤ M := by nlinarith only [hmul, he]
    have hrM := mul_le_mul_of_nonneg_left hMlarge (zero_le_one.trans hr)
    calc
      _ = (progressionBoundingSieve Y Q a P hP).totalMass * (2 * r / s) := by
        dsimp only [r]; ring
      _ ≤ (M + 2) * (8 * r / L) := hm
      _ ≤ 8 * T + T / 4 := by
        calc
          _ = ((M + 2) * (8 * r)) / L := by ring
          _ ≤ (8 * (r * M) + r * M / 4) / L :=
            div_le_div_of_nonneg_right (by nlinarith only [hrM]) hLp.le
          _ = _ := by
            dsimp only [T]; ring
  have hsmall : (((Finset.range (z + 1)).filter Nat.Prime).card : ℝ) ≤ T / 4 := by
    have hcard : (((Finset.range (z + 1)).filter Nat.Prime).card : ℝ) ≤ z + 1 := by
      exact_mod_cast
        (Finset.card_filter_le (s := Finset.range (z + 1)) (p := Nat.Prime)).trans_eq
          (Finset.card_range _)
    have hzR : (1 : ℝ) ≤ z := by
      simpa only [Nat.cast_one] using (Nat.cast_le.mpr hz₁ : ((1 : ℕ) : ℝ) ≤ z)
    have h := mul_le_mul_of_nonneg_right (selberg_small_absorb hscale) hMp.le
    have he : Real.exp (-(3 * L / 4)) * M = Real.exp (L / 4) := by
      rw [← hM, ← Real.exp_add]
      congr 1
      ring
    have hA : 2 * Real.exp (L / 4) * L ≤ M / 4 := by
      calc
        _ = (2 * L * Real.exp (-(3 * L / 4))) * M := by
          rw [← he]; ring
        _ ≤ (1 / 4 : ℝ) * M := h
        _ = _ := by ring
    have hB := mul_le_mul_of_nonneg_right hr (div_nonneg hMp.le (by norm_num only : (0 : ℝ) ≤ 4))
    calc
      _ ≤ (z : ℝ) + 1 := hcard
      _ ≤ 2 * Real.exp (L / 4) := by linarith only [hz, hzR]
      _ ≤ (M / 4) / L := (le_div_iff₀ hLp).2 hA
      _ ≤ (r * (M / 4)) / L := div_le_div_of_nonneg_right (by simpa only [one_mul] using hB) hLp.le
      _ = T / 4 := by
        dsimp only [T]; ring
  let E := 2 * (Q : ℝ) * z * (1 + Real.log z / Real.log 2) ^ 2 / ((Nat.totient Q : ℝ) * s)
  have hE : E ^ 2 ≤ T / 2 := by
    have hlogz₀ : 0 ≤ Real.log z :=
      Real.log_nonneg (by simpa only [Nat.cast_one] using (Nat.cast_le.mpr hz₁ : ((1 : ℕ) : ℝ) ≤ z))
    have hA₀ := add_nonneg zero_le_one (div_nonneg hlogz₀ h₂.le)
    have hsq := pow_le_pow_left₀ hA₀ (add_le_add le_rfl hlogzr) 2
    have hscale₀ : 0 ≤ 2 * r / s := div_nonneg (mul_nonneg (by norm_num only) hr₀) hlogp.le
    have hscale₁ : 0 ≤ 8 * r / L := hscale₀.trans hinv
    have hE₀ : 0 ≤ E :=
      div_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num only) hQp.le) hzpos.le) (sq_nonneg _))
        (mul_nonneg hφp.le hlogp.le)
    have hE' : E ≤ 8 * r * Real.exp (L / 4) * (1 + 3 * L / 8) ^ 2 / L := by
      calc
        _ = (2 * r / s) * z * (1 + Real.log z / Real.log 2) ^ 2 := by
          dsimp only [E, r]; ring
        _ ≤ (8 * r / L) * Real.exp (L / 4) * (1 + 3 * L / 8) ^ 2 :=
          mul_le_mul (mul_le_mul hinv hz hzpos.le hscale₁) hsq (sq_nonneg _)
            (mul_nonneg hscale₁ (Real.exp_nonneg _))
        _ = _ := by ring
    exact
      (pow_le_pow_left₀ hE₀ hE' 2).trans
        (by simpa only [T, hM] using nine_error (L := L) hscale hr₀ hratio)
  change
    _ ≤
      _ +
        ((progressionBoundingSieve Y Q a P hP).totalMass *
            (2 * (Q : ℝ) / ((Nat.totient Q : ℝ) * s)) +
          E ^ 2) at hbase
  linarith only [hbase, hmain, hsmall, hE]

end PseudoPrime.AnalyticNumberTheory.AGP
