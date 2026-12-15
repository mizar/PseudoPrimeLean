/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TruncatedSelbergLogSq
import PseudoPrime.AnalyticNumberTheory.AGP.SelbergCutoffAbsorption

/-! # A Selberg progression bound with coefficient eleven fourths -/

public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- At log scale at least `220/3`, bound the squared sieve error using the
three-eighths exponential cutoff and a totient ratio at most three. -/
private theorem three_eighths_error {L r : ℝ} (hL : 220 / 3 ≤ L) (hr : 0 ≤ r) (hr₃ : r ≤ 3) :
    ((8 / 3) * r * Real.exp (3 * L / 8) * (1 + 9 * L / 16) ^ 2 / L) ^ 2 ≤
      (r * Real.exp L / L) / 64 := by
  have hpos : (0 : ℝ) < L := (by norm_num only : (0 : ℝ) < 220 / 3).trans_le hL
  have hbound :=
    mul_le_mul_of_nonneg_left (selberg_three_eighths_error hL)
      (div_nonneg (mul_nonneg hr (Real.exp_nonneg L)) (sq_nonneg L))
  have hsq := mul_le_mul_of_nonneg_right hr₃ hr
  have hex : Real.exp L * Real.exp (-L / 4) = Real.exp (3 * L / 8) ^ 2 := by
    rw [← Real.exp_add, ← Real.exp_natCast_mul]
    congr 1
    norm_num only [Nat.cast_ofNat]
    ring
  have h1 :
    ((8 / 3) * r * Real.exp (3 * L / 8) * (1 + 9 * L / 16) ^ 2 / L) ^ 2 ≤
      (r * Real.exp L / L ^ 2) * ((64 / 3) * Real.exp (-L / 4) * (1 + 9 * L / 16) ^ 4) := by
    have h :=
      mul_le_mul_of_nonneg_right hsq
        (mul_nonneg (sq_nonneg (Real.exp (3 * L / 8))) (pow_nonneg (sq_nonneg (1 + 9 * L / 16)) 2))
    calc
      _ = ((64 / 9) * (r * r) * Real.exp (3 * L / 8) ^ 2 * (1 + 9 * L / 16) ^ 4) / L ^ 2 := by ring
      _ ≤ ((64 / 9) * (3 * r) * Real.exp (3 * L / 8) ^ 2 * (1 + 9 * L / 16) ^ 4) / L ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg L)
        linarith only [h]
      _ = _ := by
        rw [← hex]; ring
  refine h1.trans (hbound.trans_eq ?_)
  rw [sq, ← div_div, ← mul_div_assoc, div_mul_cancel₀ _ hpos.ne']

/-- The three-eighths Selberg cutoff gives coefficient `11/4` once the
logarithmic scale is at least `220/3` and the totient ratio is at most three. -/
theorem primeCountInProgression_le_eleven_four_log {Y Q a : ℕ} (hQ : 0 < Q)
    (hscale : 220 / 3 ≤ Real.log ((Y : ℝ) / Q)) (hratio : (Q : ℝ) / Nat.totient Q ≤ 3) :
    (primeCountInProgression Y Q a : ℝ) ≤
      (11 / 4) * Y / ((Nat.totient Q : ℝ) * Real.log ((Y : ℝ) / Q)) := by
  let M : ℝ := (Y : ℝ) / Q
  let L := Real.log M
  let r : ℝ := (Q : ℝ) / Nat.totient Q
  have hLp : 0 < L := (by norm_num only : (0 : ℝ) < 220 / 3).trans_le hscale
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
  let z := ⌊Real.exp (3 * L / 8)⌋₊
  have hz₁ : 1 ≤ z :=
    (Nat.le_floor_iff (Real.exp_nonneg _)).2
      (by
        rw [Nat.cast_one]
        exact Real.one_le_exp (by linarith only [hLp]))
  have hz : (z : ℝ) ≤ Real.exp (3 * L / 8) := Nat.floor_le (Real.exp_nonneg _)
  have hlog : 3 * L / 8 ≤ Real.log ((z + 1 : ℕ) : ℝ) := by
    have h :=
      Real.log_le_log (Real.exp_pos (3 * L / 8)) (Nat.lt_floor_add_one (Real.exp (3 * L / 8))).le
    rwa [Real.log_exp, ← Nat.cast_succ] at h
  have hlogp : 0 < Real.log ((z + 1 : ℕ) : ℝ) :=
    (by linarith only [hLp] : 0 < 3 * L / 8).trans_le hlog
  have hzpos : (0 : ℝ) < z := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hz₁)
  have hlogz := Real.log_le_log hzpos hz
  rw [Real.log_exp] at hlogz
  have hc : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have h₂ : 0 < Real.log 2 := (by norm_num only : (0 : ℝ) < 2 / 3).trans_le hc
  have hlogzr : Real.log z / Real.log 2 ≤ 9 * L / 16 := by
    apply (div_le_iff₀ h₂).2
    have h := mul_le_mul_of_nonneg_left hc (by linarith only [hLp] : 0 ≤ 9 * L / 16)
    nlinarith only [h, hlogz]
  let T := r * M / L
  have hT : 0 ≤ T := div_nonneg (mul_nonneg (zero_le_one.trans hr) hMp.le) hLp.le
  have hscaleEq : (11 / 4) * (Y : ℝ) / ((Nat.totient Q : ℝ) * L) = (11 / 4) * T := by
    dsimp only [T, r, M]
    rw [div_mul_div_comm (Q : ℝ), mul_comm (Q : ℝ), mul_div_mul_right _ _ hQp.ne', div_div,
      mul_div_assoc]
  change _ ≤ (11 / 4) * (Y : ℝ) / ((Nat.totient Q : ℝ) * L)
  rw [hscaleEq]
  have hbase := progressionPrimes_le_full_selberg (Y := Y) (a := a) hQ hz₁
  dsimp only at hbase
  let s := Real.log ((z + 1 : ℕ) : ℝ)
  have hinv : r / s ≤ (8 / 3) * r / L := by
    apply (div_le_div_iff₀ hlogp hLp).2
    have h := mul_le_mul_of_nonneg_left hlog (by linarith only [hr] : 0 ≤ (8 / 3) * r)
    nlinarith only [h]
  have hr₀ := zero_le_one.trans hr
  have hmain : r * (M + 2) / s ≤ (8 / 3) * T + T / 48 := by
    have hsmall := selberg_exp_neg_le (by linarith only [hscale] : (12 : ℝ) ≤ L)
    have he : Real.exp (-L) * M = 1 := by rw [← hM, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hmul := mul_le_mul_of_nonneg_right hsmall hMp.le
    have hMlarge : 256 ≤ M := by nlinarith only [hmul, he]
    have hrM := mul_le_mul_of_nonneg_left hMlarge hr₀
    calc
      _ = (M + 2) * (r / s) := by ring
      _ ≤ (M + 2) * ((8 / 3) * r / L) := mul_le_mul_of_nonneg_left hinv (by linarith only [hMp])
      _ = ((M + 2) * ((8 / 3) * r)) / L := by ring
      _ ≤ ((8 / 3) * (r * M) + r * M / 48) / L :=
        div_le_div_of_nonneg_right (by nlinarith only [hrM]) hLp.le
      _ = _ := by
        dsimp only [T]; ring
  have hsmall : (Nat.primeCounting z : ℝ) ≤ T / 24 := by
    have hcard : (Nat.primeCounting z : ℝ) ≤ z + 1 := by
      rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]
      exact_mod_cast
        (Finset.card_filter_le (s := Finset.range (z + 1)) (p := Nat.Prime)).trans_eq
          (Finset.card_range _)
    have hzR : (1 : ℝ) ≤ z := by
      simpa only [Nat.cast_one] using (Nat.cast_le.mpr hz₁ : ((1 : ℕ) : ℝ) ≤ z)
    have h := mul_le_mul_of_nonneg_right (selberg_three_eighths_small hscale) hMp.le
    have he : Real.exp (-(5 * L / 8)) * M = Real.exp (3 * L / 8) := by
      rw [← hM, ← Real.exp_add]
      congr 1
      ring
    have hA : 2 * Real.exp (3 * L / 8) * L ≤ M / 24 := by
      calc
        _ = (2 * L * Real.exp (-(5 * L / 8))) * M := by
          rw [← he]; ring
        _ ≤ (1 / 24 : ℝ) * M := h
        _ = _ := by ring
    have hB := mul_le_mul_of_nonneg_right hr (div_nonneg hMp.le (by norm_num only : (0 : ℝ) ≤ 24))
    calc
      _ ≤ (z : ℝ) + 1 := hcard
      _ ≤ 2 * Real.exp (3 * L / 8) := by linarith only [hz, hzR]
      _ ≤ (M / 24) / L := (le_div_iff₀ hLp).2 hA
      _ ≤ (r * (M / 24)) / L := div_le_div_of_nonneg_right (by simpa only [one_mul] using hB) hLp.le
      _ = T / 24 := by
        dsimp only [T]; ring
  let E := r * z * (1 + Real.log z / Real.log 2) ^ 2 / s
  have hE : E ^ 2 ≤ T / 64 := by
    have hlogz₀ : 0 ≤ Real.log z :=
      Real.log_nonneg (by simpa only [Nat.cast_one] using (Nat.cast_le.mpr hz₁ : ((1 : ℕ) : ℝ) ≤ z))
    have hA₀ := add_nonneg zero_le_one (div_nonneg hlogz₀ h₂.le)
    have hsq := pow_le_pow_left₀ hA₀ (add_le_add le_rfl hlogzr) 2
    have hscale₀ : 0 ≤ r / s := div_nonneg hr₀ hlogp.le
    have hscale₁ : 0 ≤ (8 / 3) * r / L := hscale₀.trans hinv
    have hE₀ : 0 ≤ E := div_nonneg (mul_nonneg (mul_nonneg hr₀ hzpos.le) (sq_nonneg _)) hlogp.le
    have hE' : E ≤ (8 / 3) * r * Real.exp (3 * L / 8) * (1 + 9 * L / 16) ^ 2 / L := by
      calc
        _ = (r / s) * z * (1 + Real.log z / Real.log 2) ^ 2 := by
          dsimp only [E, r]; ring
        _ ≤ ((8 / 3) * r / L) * Real.exp (3 * L / 8) * (1 + 9 * L / 16) ^ 2 :=
          mul_le_mul (mul_le_mul hinv hz hzpos.le hscale₁) hsq (sq_nonneg _)
            (mul_nonneg hscale₁ (Real.exp_nonneg _))
        _ = _ := by ring
    exact
      (pow_le_pow_left₀ hE₀ hE' 2).trans
        (by simpa only [T, hM] using three_eighths_error (L := L) hscale hr₀ hratio)
  change _ ≤ (Nat.primeCounting z : ℝ) + (r * (M + 2) / s + E ^ 2) at hbase
  linarith only [hbase, hmain, hsmall, hE, hT]

/-- For `Y/Q ≥ 2^110` and `Q/φ(Q) ≤ 3`, the finite Selberg sieve gives the
coefficient `11/4` in the progression prime-count upper bound. -/
theorem primeCountInProgression_le_eleven_four {Y Q a : ℕ} (hQ : 0 < Q)
    (hscale : (2 : ℝ) ^ 110 ≤ (Y : ℝ) / Q) (hratio : (Q : ℝ) / Q.totient ≤ 3) :
    (primeCountInProgression Y Q a : ℝ) ≤
      (11 / 4) * Y / ((Q.totient : ℝ) * Real.log ((Y : ℝ) / Q)) := by
  have hlog := Real.log_le_log (pow_pos (by norm_num only : (0 : ℝ) < 2) 110) hscale
  rw [Real.log_pow] at hlog
  have h₂ : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  exact primeCountInProgression_le_eleven_four_log hQ (by linarith only [h₂, hlog]) hratio

end PseudoPrime.AnalyticNumberTheory.AGP
