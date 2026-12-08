/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.PrimeSums.PsiError
import PseudoPrime.Analysis.LogarithmicPowerAbsorption

/-! # Unconditional Chebyshev error of arbitrary logarithmic order -/

namespace PseudoPrime.AnalyticNumberTheory.PrimeSums

/-- At height `y^(2k)`, the logarithm of the shifted cutoff is at most `(2k+1) log y`
when `y ≥ 2` and `k > 0`. -/
private theorem log_height_le {y : ℝ} (hy : 2 ≤ y) {k : ℕ} (hk : 0 < k) :
    Real.log (y ^ (2 * k) + 2) ≤ ((2 * k + 1 : ℕ) : ℝ) * Real.log y := by
  have hy₁ : 1 ≤ y := (by norm_num only : (1 : ℝ) ≤ 2).trans hy
  have hy₀ := zero_le_one.trans hy₁
  have hp : 2 ≤ y ^ (2 * k) := hy.trans (le_self_pow₀ hy₁ (Nat.mul_pos (by decide) hk).ne')
  have hb : 0 ≤ (y - 2) * y ^ (2 * k) := mul_nonneg (sub_nonneg.mpr hy) (pow_nonneg hy₀ _)
  have hh : y ^ (2 * k) + 2 ≤ y ^ (2 * k + 1) := by
    rw [pow_succ]
    nlinarith only [hp, hb]
  exact
    (Real.log_le_log (add_pos_of_nonneg_of_pos (pow_nonneg hy₀ _) (by norm_num only)) hh).trans_eq
      (Real.log_pow _ _)

/-- For a positive linear rate, any fixed multiple of the cubed logarithm is
bounded by that linear rate at sufficiently large arguments. -/
private theorem eventually_log_cube_const_le {K c : ℝ} (hc : 0 < c) :
    ∀ᶠ y : ℝ in Filter.atTop, K * Real.log y ^ 3 ≤ c * y := by
  have h := ((isLittleO_log_rpow_rpow_atTop (3 : ℝ) zero_lt_one).const_mul_left K).bound hc
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with y hy hy₁
  exact
    (le_abs_self _).trans
      (by
        simpa only [Real.rpow_ofNat, Real.rpow_one, Real.norm_eq_abs,
          abs_of_nonneg (zero_le_one.trans hy₁)] using hy)

/-- At a logarithmic height cutoff, convert the low-zero saving to an inverse
logarithmic power by comparing exponents. -/
private theorem low_zero_log_power {c x : ℝ} (hx : 1 < x) {k : ℕ} (hk : 0 < k)
    (hlog : 2 ≤ Real.log x)
    (h : (k : ℝ) * ((2 * k + 1 : ℕ) : ℝ) ^ 2 * Real.log (Real.log x) ^ 3 ≤ c * Real.log x) :
    x ^ (1 - c / Real.log ((Real.log x) ^ (2 * k) + 2) ^ 2) ≤ x / Real.log x ^ k := by
  let y := Real.log x
  let L := Real.log (y ^ (2 * k) + 2)
  let b := ((2 * k + 1 : ℕ) : ℝ)
  have hy : 0 < y := (by norm_num only : (0 : ℝ) < 2).trans_le hlog
  have hL : 0 < L :=
    Real.log_pos
      ((by norm_num only : (1 : ℝ) < 2).trans_le (le_add_of_nonneg_left (pow_nonneg hy.le _)))
  have hlogy : 0 ≤ Real.log y := Real.log_nonneg ((by norm_num only : (1 : ℝ) ≤ 2).trans hlog)
  have hLsq := pow_le_pow_left₀ hL.le (log_height_le hlog hk) 2
  change L ^ 2 ≤ (b * Real.log y) ^ 2 at hLsq
  have hm := mul_le_mul_of_nonneg_left hLsq (mul_nonneg (Nat.cast_nonneg k) hlogy)
  have hd : (k : ℝ) * Real.log y ≤ c * y / L ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
    change (k : ℝ) * b ^ 2 * Real.log y ^ 3 ≤ c * y at h
    nlinarith only [hm, h]
  have hx₀ := zero_lt_one.trans hx
  change x ^ (1 - c / L ^ 2) ≤ x / y ^ k
  calc
    _ = Real.exp (Real.log x * (1 - c / L ^ 2)) := Real.rpow_def_of_pos hx₀ _
    _ ≤ Real.exp (Real.log x - (k : ℝ) * Real.log y) := by
      apply Real.exp_le_exp.mpr
      change y * (1 - c / L ^ 2) ≤ y - (k : ℝ) * Real.log y
      rw [show y * (1 - c / L ^ 2) = y - c * y / L ^ 2 by ring]
      exact sub_le_sub_left hd _
    _ = _ := by
      rw [Real.exp_sub, Real.exp_log hx₀, mul_comm (k : ℝ), ← Real.rpow_def_of_pos hy,
        Real.rpow_natCast]

/-- For each fixed natural `k`, the unconditional error in the logarithmically weighted
Mangoldt sum is at most `B*x/(log x)^k` for all sufficiently large `x`.
Choose height `(log x)^(2k)` for `k > 0` and use the all-height zeta estimate. -/
public theorem exists_logWeighted_log_power (k : ℕ) :
    ∃ B : ℝ,
      0 ≤ B ∧
        ∀ᶠ x : ℝ in Filter.atTop,
          |Arithmetic.logWeightedMangoldtSum x - x| ≤ B * x / Real.log x ^ k := by
  by_cases hk : k = 0
  · subst k
    obtain ⟨B, hB, hb⟩ := exists_logWeighted_fourth_order
    refine
      ⟨B, hB,
        (hb.and
              ((Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop 1)).and
                (Filter.eventually_ge_atTop (1 : ℝ)))).mono
          (fun x ⟨hx, hl, hx₁⟩ ↦ ?_)⟩
    rw [pow_zero, div_one]
    exact hx.trans (div_le_self (mul_nonneg hB (zero_le_one.trans hx₁)) (one_le_pow₀ hl))
  have hk₀ : 0 < k := Nat.pos_of_ne_zero hk
  obtain ⟨c, C, M, A, hc, hC, hM, hA, hb⟩ := RiemannZeta.exists_logWeighted_cutoff_bound
  have hs :=
    Real.tendsto_log_atTop.eventually
      (eventually_log_cube_const_le (K := (k : ℝ) * ((2 * k + 1 : ℕ) : ℝ) ^ 2) hc)
  have ha := Analysis.eventually_mul_one_add_log_pow_lt_rpow hA zero_lt_one (k + 1)
  refine ⟨C + M + 1, add_nonneg (add_nonneg hC hM) zero_le_one, ?_⟩
  filter_upwards [hs, ha, Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop 2),
    Filter.eventually_gt_atTop (1 : ℝ)] with x hxlog ha' hl hx
  let y := Real.log x
  have hy : 0 < y := (by norm_num only : (0 : ℝ) < 2).trans_le hl
  have hT := pow_pos hy (2 * k)
  have hg := low_zero_log_power hx hk₀ hl hxlog
  change x ^ (1 - c / Real.log (y ^ (2 * k) + 2) ^ 2) ≤ x / y ^ k at hg
  have ht : (y ^ (2 * k)) ^ (-(1 : ℝ) / 2) = 1 / y ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le, Nat.cast_mul, Nat.cast_ofNat,
      show (2 : ℝ) * k * (-1 / 2) = -(k : ℝ) by ring, Real.rpow_neg hy.le, Real.rpow_natCast,
      one_div]
  have hcorr : A * (1 + y) ≤ x / y ^ k := by
    apply (le_div_iff₀ (pow_pos hy _)).mpr
    have hp := pow_le_pow_left₀ hy.le (le_add_of_nonneg_left zero_le_one : y ≤ 1 + y) k
    have hle := mul_le_mul_of_nonneg_left hp (mul_nonneg hA (add_nonneg zero_le_one hy.le))
    rw [show A * (1 + y) * (1 + y) ^ k = A * (1 + y) ^ (k + 1) by
        rw [mul_assoc, ← pow_succ']] at hle
    exact hle.trans ((by simpa only [Real.rpow_one] using ha') : A * (1 + y) ^ (k + 1) < x).le
  have h := hb x (y ^ (2 * k)) hx hT
  rw [ht] at h
  exact
    (h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hg hC) le_rfl) hcorr)).trans_eq
      (by ring)

/-- Move a weighted error at a point in `[x/2,2x]` to the common bound at `x`.
The logarithm at the chosen point is at least half of `log x`. -/
private theorem log_local_error {B x z : ℝ} (hB : 0 ≤ B) (hx : 0 < x) (hl : 2 ≤ Real.log x)
    (hz : x / 2 ≤ z ∧ z ≤ 2 * x) (k : ℕ)
    (h : |Arithmetic.logWeightedMangoldtSum z - z| ≤ B * z / Real.log z ^ k) :
    |Arithmetic.logWeightedMangoldtSum z - z| ≤ (2 ^ (k + 1) * B) * x / Real.log x ^ k := by
  have hl₀ : 0 < Real.log x := (by norm_num only : (0 : ℝ) < 2).trans_le hl
  have hz₀ : 0 < z := (half_pos hx).trans_le hz.1
  have hlog : Real.log x / 2 ≤ Real.log z := by
    have h := Real.log_le_log (half_pos hx) hz.1
    rw [Real.log_div hx.ne' (by norm_num only : (2 : ℝ) ≠ 0)] at h
    have ht := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)
    linarith only [h, ht, hl]
  calc
    _ ≤ B * z / Real.log z ^ k := h
    _ ≤ B * z / (Real.log x / 2) ^ k :=
      div_le_div_of_nonneg_left (mul_nonneg hB hz₀.le) (pow_pos (half_pos hl₀) _)
        (pow_le_pow_left₀ (half_pos hl₀).le hlog k)
    _ ≤ B * (2 * x) / (Real.log x / 2) ^ k :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz.2 hB)
        (pow_nonneg (half_pos hl₀).le _)
    _ = _ := by
      rw [div_pow, div_div_eq_mul_div, pow_succ]
      ring

/-- For each fixed natural `n` there is a nonnegative constant `C` such that
`|psi x - x| ≤ C*x/(log x)^n` for sufficiently large `x`, unconditionally.
Use the weighted estimate at three nearby points and the logarithmic secant stencil. -/
public theorem exists_psi_log_power (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in Filter.atTop, |Chebyshev.psi x - x| ≤ C * x / Real.log x ^ n := by
  let k := n + 2
  obtain ⟨B, hB, hb⟩ := exists_logWeighted_log_power (2 * k)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hb
  let D : ℝ := 2 ^ (2 * k + 1) * B
  have hD : 0 ≤ D := mul_nonneg (pow_nonneg (by norm_num only) _) hB
  let C := 1 + 4 * D
  have hC : 0 ≤ C := add_nonneg zero_le_one (mul_nonneg (by norm_num only) hD)
  refine ⟨C, hC, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 * X), Filter.eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (2 : ℝ))] with x hxX hx hl
  let p := Real.log x ^ k
  let h := x / p
  let E := D * x / p ^ 2
  have hx₀ := zero_lt_one.trans hx
  have hl₀ : 0 < Real.log x := (by norm_num only : (0 : ℝ) < 2).trans_le hl
  have hp₀ : 0 < p := pow_pos hl₀ _
  have hh : 0 < h := div_pos hx₀ hp₀
  have h₄ : 4 ≤ p := by
    have hsq := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 2) hl 2
    have hp :=
      pow_le_pow_right₀ ((by norm_num only : (1 : ℝ) ≤ 2).trans hl)
        (show 2 ≤ k from Nat.le_add_left 2 n)
    norm_num only at hsq
    exact hsq.trans hp
  have hlim : h ≤ x / 4 := div_le_div_of_nonneg_left hx₀.le (by norm_num only) h₄
  have hE : 0 ≤ E := div_nonneg (mul_nonneg hD hx₀.le) (sq_nonneg _)
  have hs (z : ℝ) (hz : x / 2 ≤ z ∧ z ≤ 2 * x) : |Arithmetic.logWeightedMangoldtSum z - z| ≤ E := by
    have hm := log_local_error hB hx₀ hl hz (2 * k) (hX z (by linarith only [hz.1, hxX]))
    dsimp only [E, D, p]
    rw [← pow_mul, mul_comm k 2]
    exact hm
  have hlh := hs (x - h) ⟨by linarith only [hlim, hx₀.le], by linarith only [hh, hx₀.le]⟩
  have hmh := hs x ⟨by linarith only [hx₀.le], by linarith only [hx₀.le]⟩
  have hrh := hs (x + h) ⟨by linarith only [hh, hx₀.le], by linarith only [hlim, hx₀.le]⟩
  have he :=
    Arithmetic.psi_error_le_of_log_shift_stencil (c := 0) (b := x) (by norm_num only : (0 : ℝ) ≤ 0)
      hh (by linarith only [hlim, hx₀]) le_rfl (by simpa only [zero_mul, add_zero] using hlh)
      (by simpa only [zero_mul, add_zero] using hmh) (by simpa only [zero_mul, add_zero] using hrh)
  rw [add_zero] at he
  have hb : 2 * E * (x + h) / h ≤ 4 * E * x / h := by
    apply div_le_div_of_nonneg_right _ hh.le
    nlinarith only [mul_nonneg hE (show 0 ≤ x - h by linarith only [hlim, hx₀])]
  have hr : 4 * E * x / h = 4 * D * x / p := by
    apply (div_eq_iff hh.ne').mpr
    dsimp only [E, h]
    ring
  have hp : Real.log x ^ n ≤ p :=
    pow_le_pow_right₀ ((by norm_num only : (1 : ℝ) ≤ 2).trans hl) (Nat.le_add_right _ _)
  calc
    _ ≤ h + 4 * E * x / h := he.trans (add_le_add_right hb h)
    _ = C * x / p := by
      rw [hr]; dsimp only [h, C]; ring
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hC hx₀.le) (pow_pos hl₀ _) hp

/-- For sufficiently large `X`, uniformly for `1 ≤ y ≤ X`, the unconditional
Chebyshev error is at most `C*X/(log X)^n` for each fixed natural `n`.
Use the Chebyshev upper bound below `sqrt X`, and the log-power estimate above it. -/
public theorem exists_psi_uniform_log_power (n : ℕ) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ᶠ X : ℝ in Filter.atTop,
          ∀ y : ℝ, 1 ≤ y → y ≤ X → |Chebyshev.psi y - y| ≤ C * X / Real.log X ^ n := by
  obtain ⟨B, hB, h⟩ := exists_psi_log_power n
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp h
  let C := 2 ^ n * B + 1
  have hC : 0 ≤ 2 ^ n * B := mul_nonneg (pow_nonneg (by norm_num only) _) hB
  have ha : 0 ≤ Real.log 4 + 5 := add_nonneg (Real.log_nonneg (by norm_num only)) (by norm_num only)
  refine ⟨C, add_nonneg hC zero_le_one, ?_⟩
  filter_upwards [Real.tendsto_sqrt_atTop.eventually_ge_atTop Y,
    Analysis.eventually_mul_one_add_log_pow_lt_rpow ha (by norm_num only : (0 : ℝ) < 1 / 2) n,
    Filter.eventually_gt_atTop (1 : ℝ)] with X hX hsmall hx y hy hyX
  have hx₀ := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  by_cases hys : y ≤ Real.sqrt X
  · have hbound : |Chebyshev.psi y - y| ≤ (Real.log 4 + 5) * Real.sqrt X := by
      have hψ := Chebyshev.psi_le_const_mul_self (zero_le_one.trans hy)
      have hh :=
        (abs_sub _ _).trans
          (add_le_add (le_of_eq (abs_of_nonneg (Chebyshev.psi_nonneg y)))
            (le_of_eq (abs_of_nonneg (zero_le_one.trans hy))))
      refine
        (hh.trans (by linarith only [hψ] : Chebyshev.psi y + y ≤ (Real.log 4 + 5) * y)).trans ?_
      exact mul_le_mul_of_nonneg_left hys ha
    have hp :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hlog.le (le_add_of_nonneg_left zero_le_one : Real.log X ≤ 1 + Real.log X)
          n)
        ha
    rw [← Real.sqrt_eq_rpow] at hsmall
    have hb : (Real.log 4 + 5) * Real.sqrt X ≤ X / Real.log X ^ n := by
      apply (le_div_iff₀ (pow_pos hlog _)).mpr
      have hm := mul_le_mul_of_nonneg_right (hp.trans hsmall.le) (Real.sqrt_nonneg X)
      rw [← pow_two, Real.sq_sqrt hx₀.le] at hm
      nlinarith only [hm]
    exact
      (hbound.trans hb).trans
        (div_le_div_of_nonneg_right (le_mul_of_one_le_left hx₀.le (le_add_of_nonneg_left hC))
          (pow_nonneg hlog.le _))
  · have hyy := (lt_of_not_ge hys).le
    have hlogy : Real.log X / 2 ≤ Real.log y := by
      have hh := Real.log_le_log (Real.sqrt_pos.2 hx₀) hyy
      rw [Real.log_sqrt hx₀.le] at hh
      exact hh
    calc
      _ ≤ B * y / Real.log y ^ n := hY y (hX.trans hyy)
      _ ≤ B * y / (Real.log X / 2) ^ n :=
        div_le_div_of_nonneg_left (mul_nonneg hB (zero_le_one.trans hy)) (pow_pos (half_pos hlog) _)
          (pow_le_pow_left₀ (half_pos hlog).le hlogy n)
      _ ≤ B * X / (Real.log X / 2) ^ n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hyX hB)
          (pow_nonneg (half_pos hlog).le _)
      _ = (2 ^ n * B) * X / Real.log X ^ n := by
        rw [div_pow, div_div_eq_mul_div]; ring
      _ ≤ _ :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hx₀.le)
          (pow_nonneg hlog.le _)

end PseudoPrime.AnalyticNumberTheory.PrimeSums
