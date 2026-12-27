/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevPsiLeeNosal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PseudoPrime.Compat.Exponential

/-! # Chebyshev boundary errors for the middle Gaussian range -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The principal cutoff term and the compensation variation fit the common
quadratic budget. The nonnegative centering constant can be dropped in a lower bound. -/
private theorem middle_signed_boundary_of_profile (hRH : RiemannHypothesis) {s W w κ v c β : ℝ}
    (hs : 20 ≤ s) (hw0 : 0 ≤ w) (hκ0 : 0 ≤ κ) (hv0 : 0 ≤ v)
    (hρc : s * (s - Real.log s) / (8 * Real.pi) ≤ c * s ^ 2)
    (hβ : 16 * w * c + κ * v * (2 + (7 / 2) / 10) ^ 2 / 6 ≤ β)
    (hW : W = w / Real.sqrt (Real.exp s)) :
    -β * (s / 2) ^ 2 ≤
      4 * (W * (Chebyshev.psi (Real.exp s) - Real.exp s + Real.log (2 * Real.pi))) -
        4 * κ * ((s + 7 / 2) ^ 2 / 24 * v) := by
  have hr : 0 < Real.sqrt (Real.exp s) := Real.sqrt_pos_of_pos (Real.exp_pos _)
  have hlog : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith only [Real.pi_gt_three])
  have hsign :=
    mul_le_mul_of_nonneg_left
      ((neg_abs_le (Chebyshev.psi (Real.exp s) - Real.exp s)).trans (le_add_of_nonneg_right hlog))
      (div_nonneg hw0 hr.le)
  have h101 : (101 : ℝ) ≤ Real.exp s := by
    have h20 := Real.quadratic_le_exp_of_nonneg (by norm_num only : (0 : ℝ) ≤ 20)
    exact
      ((by norm_num only : (101 : ℝ) ≤ 1 + 20 + 20 ^ 2 / 2).trans h20).trans
        (Real.exp_le_exp.mpr hs)
  have hρ := AnalyticNumberTheory.Arithmetic.psi_lee_nosal_of_RH hRH h101
  rw [Real.log_exp] at hρ
  have hψ :=
    mul_le_mul_of_nonneg_left (hρ.trans hρc) (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 4) hw0)
  have hshift : s + 7 / 2 ≤ (2 + (7 / 2) / 10) * (s / 2) := by linarith only [hs]
  have hsz : 0 ≤ s + 7 / 2 := by linarith only [hs]
  have hsq := (sq_le_sq₀ hsz (hsz.trans hshift)).mpr hshift
  have hV :=
    mul_le_mul_of_nonneg_left hsq
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 4) hκ0) hv0)
        (by norm_num only : (0 : ℝ) ≤ 24))
  have hcost := mul_le_mul_of_nonneg_right hβ (sq_nonneg (s / 2))
  rw [hW]
  let A := |Chebyshev.psi (Real.exp s) - Real.exp s|
  let Q := (2 + (7 / 2) / 10) * (s / 2)
  calc
    _ ≤ -((16 * w * c + κ * v * (2 + (7 / 2) / 10) ^ 2 / 6) * (s / 2) ^ 2) := by
      rw [neg_mul]
      exact neg_le_neg hcost
    _ = -(4 * w * (c * s ^ 2)) - (4 * κ * v / 24) * Q ^ 2 := by
      dsimp only [Q]; ring
    _ ≤ -(4 * w * (A / Real.sqrt (Real.exp s))) - (4 * κ * v / 24) * (s + 7 / 2) ^ 2 :=
      sub_le_sub (neg_le_neg hψ) hV
    _ = 4 * (w / Real.sqrt (Real.exp s) * -A) - 4 * κ * ((s + 7 / 2) ^ 2 / 24 * v) := by ring
    _ ≤ _ := sub_le_sub_right (mul_le_mul_of_nonneg_left hsign (by norm_num only)) _

/-- The signed Lee–Nosal boundary on the K141 interval uses the lower
bound log(s) ≥ 16s/125 instead of a constant lower bound for log(s). -/
public theorem middle_signed_boundary_0503 (hRH : RiemannHypothesis) {s W w κ v : ℝ} (hs : 20 ≤ s)
    (hs' : s ≤ 25) (hw0 : 0 ≤ w) (hw : w ≤ 903 / 10000) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 7 / 1000)
    (hv0 : 0 ≤ v) (hv : v ≤ 14677708930678733 / 10 ^ 18) (hW : W = w / Real.sqrt (Real.exp s)) :
    -(503 / 10000) * (s / 2) ^ 2 ≤
      4 * (W * (Chebyshev.psi (Real.exp s) - Real.exp s + Real.log (2 * Real.pi))) -
        4 * κ * ((s + 7 / 2) ^ 2 / 24 * v) := by
  apply middle_signed_boundary_of_profile hRH hs hw0 hκ0 hv0 (c := 872 / 25125) _ _ hW
  · have hs₀ : 0 < s := by linarith only [hs]
    have he : Real.exp (16 / 5) ≤ (25 : ℝ) := by
      have he₅ : Real.exp (16 / 5) ^ 5 = Real.exp 1 ^ 16 := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
        norm_num only [Nat.cast_ofNat, mul_div_cancel₀, OfNat.ofNat_ne_zero, mul_one]
      have hb :=
        pow_le_pow_left₀ (Real.exp_nonneg 1)
          (show Real.exp 1 ≤ (27183 : ℝ) / 10000 by linarith only [Real.exp_one_lt_d9]) 16
      exact
        le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by norm_num only)
          (he₅.trans_le (hb.trans (by norm_num only)))
    have hlog25 := (Real.le_log_iff_exp_le (by norm_num only : (0 : ℝ) < 25)).mpr he
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by norm_num only : (0 : ℝ) < 25) hs₀)
    rw [Real.log_div (by norm_num only) hs₀.ne'] at hlog
    have hrat : 25 / s - 1 ≤ (16 / 125) * (25 - s) := by
      rw [← div_self hs₀.ne', ← sub_div]
      exact
        (div_le_iff₀ hs₀).mpr
          (by
            nlinarith only [mul_nonneg (sub_nonneg.mpr hs')
                (show 0 ≤ (16 / 125) * s - 1 by linarith only [hs])])
    have hlogs : (16 / 125) * s ≤ Real.log s := by linarith only [hlog25, hlog, hrat]
    have hπ : (201 / 8 : ℝ) ≤ 8 * Real.pi := by linarith only [Real.pi_gt_d20]
    calc
      _ ≤ ((109 / 125) * s ^ 2) / (8 * Real.pi) := by
        apply div_le_div_of_nonneg_right _ (by linarith only [hπ])
        nlinarith only [mul_le_mul_of_nonneg_left hlogs hs₀.le]
      _ ≤ ((109 / 125) * s ^ 2) / (201 / 8) :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num only) (sq_nonneg s)) (by norm_num only)
          hπ
      _ = _ := by ring
  · have hprod := mul_le_mul hκ hv hv0 (by norm_num only : (0 : ℝ) ≤ 7 / 1000)
    norm_num only at hprod ⊢
    linarith only [hw, hprod]

/-- On the K141 interval through 24, the sharper logarithm bound reduces
the signed boundary loss to 0.04999 times the squared half-logarithm. -/
public theorem middle_signed_boundary_04999 (hRH : RiemannHypothesis) {s W w κ v : ℝ} (hs : 20 ≤ s)
    (hs' : s ≤ 24) (hw0 : 0 ≤ w) (hw : w ≤ 903 / 10000) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 7 / 1000)
    (hv0 : 0 ≤ v) (hv : v ≤ 14677708930678733 / 10 ^ 18) (hW : W = w / Real.sqrt (Real.exp s)) :
    -(4999 / 100000) * (s / 2) ^ 2 ≤
      4 * (W * (Chebyshev.psi (Real.exp s) - Real.exp s + Real.log (2 * Real.pi))) -
        4 * κ * ((s + 7 / 2) ^ 2 / 24 * v) := by
  apply middle_signed_boundary_of_profile hRH hs hw0 hκ0 hv0 (c := 8676 / 251250) _ _ hW
  · have hs₀ : 0 < s := by linarith only [hs]
    have hlog24 : (1986 / 625 : ℝ) ≤ Real.log 24 := by
      rw [show (24 : ℝ) = 3 * 2 ^ 3 by norm_num only,
        Real.log_mul (by norm_num only) (by norm_num only), Real.log_pow]
      linarith only [Real.log_two_gt_d9, Real.log_three_gt_d9]
    have hexp : Real.exp 1 ≤ s := Real.exp_one_lt_three.le.trans (by linarith only [hs])
    have hm :=
      Real.log_div_self_antitoneOn (Set.mem_Ici.mpr hexp) (Set.mem_Ici.mpr (hexp.trans hs')) hs'
    have ha : (331 / 2500 : ℝ) ≤ Real.log 24 / 24 := by linarith only [hlog24]
    have hlogs : (331 / 2500 : ℝ) * s ≤ Real.log s := (le_div_iff₀ hs₀).mp (ha.trans hm)
    have hπ : (201 / 8 : ℝ) ≤ 8 * Real.pi := by linarith only [Real.pi_gt_d20]
    calc
      _ ≤ ((2169 / 2500) * s ^ 2) / (8 * Real.pi) := by
        apply div_le_div_of_nonneg_right _ (by linarith only [hπ])
        nlinarith only [mul_le_mul_of_nonneg_left hlogs hs₀.le]
      _ ≤ ((2169 / 2500) * s ^ 2) / (201 / 8) :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num only) (sq_nonneg s)) (by norm_num only)
          hπ
      _ = _ := by ring
  · have hprod := mul_le_mul hκ hv hv0 (by norm_num only : (0 : ℝ) ≤ 7 / 1000)
    norm_num only at hprod ⊢
    linarith only [hw, hprod]

end PseudoPrime.PrimeTestBounds.MillerRabin
