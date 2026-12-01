/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.HalfScaleBudgetMonotonicity
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import PseudoPrime.Analysis.LogarithmicPowerAbsorption

/-! # Power and logarithmic bounds for uniform half-scale remainder absorption -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

/-- For scale at least two and threshold at least one half, the combined low-height
majorant is at most `(10+5 log 2) x^sigma (log(x)+1)^2`. Dominate the square-root
term by `x^sigma` and each logarithmic factor by the common square. This reduces
the low and intermediate strips to one power-log expression. -/
theorem lowMajorant_le_power_log_sq {x σ : ℝ} (hx : 2 ≤ x) (hσ : 1 / 2 ≤ σ) :
    regularizedLowHeightMajorant x σ ≤ (10 + 5 * Real.log 2) * x ^ σ * (Real.log x + 1) ^ 2 := by
  let L := Real.log x + 1
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith only [hx])
  have hL : 1 ≤ L := by
    dsimp only [L]; linarith only [hlog]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num only)
  have hp : 1 ≤ x ^ σ := Real.one_le_rpow (by linarith only [hx]) (by linarith only [hσ])
  have hsqrt : Real.sqrt x ≤ x ^ σ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) hσ
  have hlogsq : (Real.log x) ^ 2 ≤ L ^ 2 := by
    dsimp only [L]
    nlinarith only [hlog]
  have hleft :=
    mul_le_mul hsqrt hlogsq (sq_nonneg (Real.log x)) (Real.rpow_nonneg (by linarith only [hx]) σ)
  have hpl := mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg L)
  have hLsq : 1 ≤ L ^ 2 ∧ L ≤ L ^ 2 := by constructor <;> nlinarith only [hL, sq_nonneg (L - 1)]
  have hmid : Real.log 2 * L ≤ Real.log 2 * (x ^ σ * L ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith only [hpl, hLsq.2]) hlog2
  have hright :=
    mul_nonneg
      (mul_nonneg (by linarith only [hlog2] : 0 ≤ 8 + 4 * Real.log 2)
        (Real.rpow_nonneg (by linarith only [hx]) σ))
      (sub_nonneg.mpr hLsq.1)
  dsimp only [regularizedLowHeightMajorant]
  change _ ≤ (10 + 5 * Real.log 2) * x ^ σ * L ^ 2
  nlinarith only [hleft, hmid, hright]

/-- For any positive real exponent and natural logarithmic degree, the power of
`log x` divided by `x^delta` tends to zero at infinity. Specialize the proved
real-power logarithmic little-o theorem. This supplies scalar remainder decay. -/
theorem tendsto_log_pow_div_rpow {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ n / x ^ δ) Filter.atTop (nhds 0) := by
  simpa only [Real.rpow_natCast] using
    (isLittleO_log_rpow_rpow_atTop (n : ℝ) hδ).tendsto_div_nhds_zero

/-- For every positive exponent, `(log(x)+1)^3/x^delta` tends to zero at infinity.
Expand the cube and combine the four logarithmic power limits. The added one
allows one nonnegative common majorant for all logarithmic error terms. -/
theorem tendsto_log_add_one_cube_div_rpow {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun x : ℝ ↦ (Real.log x + 1) ^ 3 / x ^ δ) Filter.atTop (nhds 0) := by
  have h3 := tendsto_log_pow_div_rpow hδ 3
  have h2 := tendsto_log_pow_div_rpow hδ 2
  have h1 : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x ^ δ) Filter.atTop (nhds 0) := by
    simpa only [pow_one] using tendsto_log_pow_div_rpow hδ 1
  have h0 : Filter.Tendsto (fun x : ℝ ↦ 1 / x ^ δ) Filter.atTop (nhds 0) := by
    simpa only [pow_zero] using tendsto_log_pow_div_rpow hδ 0
  have hc := (h3.add (h2.const_mul 3)).add ((h1.const_mul 3).add h0)
  simp only [mul_zero, add_zero] at hc
  convert hc using 1
  funext x
  ring

/-- For a cutoff comparable to the argument, the left-strip, high-tail, and
arithmetic terms of the split formula together cost at most an absolute
constant times `sqrt x * (1 + log x)^3` per primitive character. -/
theorem split_half_remainders_le {q H : ℕ} {x : ℝ} (hq : 1 ≤ q) (hqx : (q : ℝ) ≤ x) (hx : 4 ≤ x)
    (hH : x ≤ ((H - 1 : ℕ) : ℝ)) (hH' : (H : ℝ) + 6 ≤ 2 * x) :
    let K := localMultiplicityCoeff
    let G :=
      12 + (LogFreeDensity.genusMassShift + LogFreeDensity.genusMassCenter) * (Real.log 4 + 1)
    ((3 * K * (Real.log q + Real.log 5 + 1)) * regularizedLowHeightMajorant x (1 / 2) +
          (4 * Real.sqrt x + 4 * Real.log 2) *
            (48 * K * (Real.log q + Real.log (4 + ((H + 1 : ℕ) : ℝ)) + 1))) +
        regularizedHighZeroTailMajorant q x H K +
        halfRemainderCoeff * (Real.log x + 1) ≤
      (3000 * K + 32 * (G + 1) + halfRemainderCoeff) * (Real.sqrt x * (1 + Real.log x) ^ 3) := by
  dsimp only
  let K := localMultiplicityCoeff
  let L := 1 + Real.log x
  let s := Real.sqrt x
  let G := 12 + (LogFreeDensity.genusMassShift + LogFreeDensity.genusMassCenter) * (Real.log 4 + 1)
  have hK := localMultiplicity_at.1.le
  have hx₀ : 0 < x := by linarith only [hx]
  have hL : 1 ≤ L := by
    dsimp only [L]
    linarith only [Real.log_nonneg (by linarith only [hx] : 1 ≤ x)]
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr (by linarith only [hx])
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hq
  have hqlog := Real.log_le_log hq₀ hqx
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)
  have hlog5 := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 5)
  have hlogH : Real.log (4 + ((H + 1 : ℕ) : ℝ)) ≤ Real.log 2 + Real.log x := by
    rw [← Real.log_mul (by norm_num only) (ne_of_gt hx₀), Nat.cast_add, Nat.cast_one]
    exact Real.log_le_log (by linarith only [Nat.cast_nonneg (α := ℝ) H]) (by linarith only [hH'])
  have hlogH' : Real.log (((H + 3 : ℕ) : ℝ)) ≤ Real.log 2 + Real.log x := by
    rw [← Real.log_mul (by norm_num only) (ne_of_gt hx₀), Nat.cast_add, Nat.cast_ofNat]
    exact Real.log_le_log (by linarith only [Nat.cast_nonneg (α := ℝ) H]) (by linarith only [hH'])
  have hlow :=
    lowMajorant_le_power_log_sq (by linarith only [hx] : 2 ≤ x) (le_rfl (a := (1 / 2 : ℝ)))
  rw [← Real.sqrt_eq_rpow, add_comm (Real.log x) 1] at hlow
  have hw : L ≤ s * L ^ 3 := by
    have hp : L ≤ L ^ 3 := le_self_pow₀ hL (by decide)
    exact hp.trans (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hL) _) hs)
  have hsL : s * L ≤ s * L ^ 3 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by decide)) (Real.sqrt_nonneg x)
  have ha :
    (3 * K * (Real.log q + Real.log 5 + 1)) * regularizedLowHeightMajorant x (1 / 2) ≤
      225 * K * (s * L ^ 3) := by
    have h₁ : Real.log q + Real.log 5 + 1 ≤ 5 * L := by
      dsimp only [L] at hL ⊢
      linarith only [hqlog, hlog5, hL]
    have h₂ : regularizedLowHeightMajorant x (1 / 2) ≤ 15 * s * L ^ 2 := by
      have hm :=
        mul_le_mul_of_nonneg_right (show 10 + 5 * Real.log 2 ≤ 15 by linarith only [hlog2])
          (mul_nonneg (Real.sqrt_nonneg x) (sq_nonneg L))
      rw [mul_assoc] at hlow
      exact
        hlow.trans
          (hm.trans_eq
            (by
              dsimp only [s]; ring))
    have hm :=
      mul_le_mul (mul_le_mul_of_nonneg_left h₁ (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 3) hK)) h₂
        (regularizedLowHeightMajorant_nonneg (by linarith only [hx]))
        (mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 3) hK)
          (mul_nonneg (by norm_num only) (zero_le_one.trans hL)))
    exact hm.trans_eq (by ring)
  have hb :
    (4 * s + 4 * Real.log 2) * (48 * K * (Real.log q + Real.log (4 + ((H + 1 : ℕ) : ℝ)) + 1)) ≤
      768 * K * (s * L ^ 3) := by
    have h₁ : 4 * s + 4 * Real.log 2 ≤ 8 * s := by linarith only [hs, hlog2]
    have h₂ : Real.log q + Real.log (4 + ((H + 1 : ℕ) : ℝ)) + 1 ≤ 2 * L := by
      dsimp only [L]
      linarith only [hqlog, hlogH, hlog2]
    have h₀ : 0 ≤ Real.log q + Real.log (4 + ((H + 1 : ℕ) : ℝ)) + 1 := by
      have hh : 1 ≤ 4 + ((H + 1 : ℕ) : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) (H + 1)]
      linarith only [Real.log_nonneg hh, Real.log_nonneg (by exact_mod_cast hq : (1 : ℝ) ≤ q)]
    have hm :=
      mul_le_mul h₁ (mul_le_mul_of_nonneg_left h₂ (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 48) hK))
        (mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 48) hK) h₀)
        (mul_nonneg (by norm_num only) (Real.sqrt_nonneg x))
    exact
      (hm.trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hsL (mul_nonneg (by norm_num only) hK))
  have hden : x ≤ (H : ℝ) + 3 :=
    hH.trans ((Nat.cast_le.mpr (Nat.sub_le H 1)).trans (by linarith only : (H : ℝ) ≤ (H : ℝ) + 3))
  have ht₁ : 24 * x * K * Real.log q / ((H - 1 : ℕ) : ℝ) ≤ 24 * K * L := by
    have hm : Real.log q ≤ L := by
      dsimp only [L]; linarith only [hqlog]
    apply (div_le_iff₀ (hx₀.trans_le hH)).mpr
    have ha := mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 24) hK)
    have hb :=
      mul_le_mul ha hH hx₀.le (mul_nonneg (mul_nonneg (by norm_num only) hK) (zero_le_one.trans hL))
    exact (show 24 * x * K * Real.log q = (24 * K * Real.log q) * x by ring).le.trans hb
  have ht₂ : 192 * x * K * (Real.log ((H + 3 : ℕ) : ℝ) + 2) / (H + 3) ≤ 576 * K * L := by
    have hm : Real.log ((H + 3 : ℕ) : ℝ) + 2 ≤ 3 * L := by
      dsimp only [L] at hL ⊢
      linarith only [hlogH', hlog2, hL]
    apply (div_le_iff₀ (hx₀.trans_le hden)).mpr
    have ha := mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 192) hK)
    have hb :=
      mul_le_mul ha hden hx₀.le
        (mul_nonneg (mul_nonneg (by norm_num only) hK)
          (mul_nonneg (by norm_num only) (zero_le_one.trans hL)))
    exact
      (show _ = (192 * K * (Real.log ((H + 3 : ℕ) : ℝ) + 2)) * x by ring).le.trans
        (hb.trans_eq (by ring))
  have hG : 0 ≤ G := by
    dsimp only [G]
    have hm :=
      mul_nonneg
        (add_nonneg LogFreeDensity.genusMassShift_pos.le LogFreeDensity.genusMassCenter_pos.le)
        (add_nonneg (Real.log_nonneg (by norm_num only : (1 : ℝ) ≤ 4)) zero_le_one)
    linarith only [hm]
  have hg : Real.log 2 * (32 * (G + Real.log q)) ≤ 32 * (G + 1) * L := by
    have h₁ : 0 ≤ 32 * (G + Real.log q) :=
      mul_nonneg (by norm_num only) (add_nonneg hG (Real.log_nonneg (by exact_mod_cast hq)))
    have hl : G + Real.log q ≤ (G + 1) * L := by
      dsimp only [L] at hL ⊢
      nlinarith only [hqlog, mul_nonneg hG (show 0 ≤ Real.log x by linarith only [hL])]
    nlinarith only [mul_le_mul_of_nonneg_right hlog2 h₁, hl]
  have ht : regularizedHighZeroTailMajorant q x H K ≤ (600 * K + 32 * (G + 1)) * L := by
    unfold regularizedHighZeroTailMajorant
    have he :
      12 + LogFreeDensity.genusMassShift * (Real.log 4 + 1) + Real.log q +
          LogFreeDensity.genusMassCenter * (Real.log 4 + 1) =
        G + Real.log q := by
      dsimp only [G]
      ring
    rw [he]
    linarith only [ht₁, ht₂, hg]
  have hr :=
    mul_le_mul_of_nonneg_left hw
      (add_nonneg
        (add_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 600) hK)
          (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 32) (add_nonneg hG zero_le_one)))
        logWeighted_half_regularized_at.1.le)
  have hsp : 0 ≤ s * L ^ 3 := mul_nonneg (Real.sqrt_nonneg x) (pow_nonneg (zero_le_one.trans hL) _)
  change _ ≤ (3000 * K + 32 * (G + 1) + halfRemainderCoeff) * (s * L ^ 3)
  rw [add_comm (Real.log x) 1]
  dsimp only [K] at *
  nlinarith only [ha, hb, ht, hr, mul_nonneg hK hsp]

/-- For θ below one half, the square-root remainder times any level q ≤ x^θ is o(x). -/
theorem eventually_level_sqrt_log_small_of_lt_half {M ε θ : ℝ} (hM : 0 ≤ M) (hε : 0 < ε)
    (ht : θ < 1 / 2) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ q : ℝ, q ≤ x ^ θ → q * (M * (Real.sqrt x * (1 + Real.log x) ^ 3)) ≤ ε * x := by
  have hd : 0 < 1 - (θ + 1 / 2 : ℝ) := by linarith only [ht]
  have habs := Analysis.eventually_mul_one_add_log_pow_lt_rpow (div_nonneg hM hε.le) hd 3
  filter_upwards [habs, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx₁
  intro q hq
  have hx₀ := zero_lt_one.trans_le hx₁
  have hlog : 0 ≤ 1 + Real.log x := by linarith only [Real.log_nonneg hx₁]
  have hcoef : M * (1 + Real.log x) ^ 3 ≤ ε * x ^ (1 - (θ + 1 / 2 : ℝ)) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hε, mul_comm (x ^ _)] at hx
    exact hx.le
  calc
    _ ≤ x ^ θ * (M * (Real.sqrt x * (1 + Real.log x) ^ 3)) :=
      mul_le_mul_of_nonneg_right hq
        (mul_nonneg hM (mul_nonneg (Real.sqrt_nonneg x) (pow_nonneg hlog _)))
    _ = (M * (1 + Real.log x) ^ 3) * x ^ (θ + 1 / 2 : ℝ) := by
      rw [Real.rpow_add hx₀, Real.sqrt_eq_rpow]
      ring
    _ ≤ (ε * x ^ (1 - (θ + 1 / 2 : ℝ))) * x ^ (θ + 1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hx₀.le _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hx₀, sub_add_cancel, Real.rpow_one]

/-- Multiplying the split half-scale remainder by the level still gives a
uniformly vanishing relative error when the level exponent is `83/200`.
The square-root term leaves a power saving of `17/200`. -/
theorem eventually_level_sqrt_log_small {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ q : ℝ, q ≤ x ^ (83 / 200 : ℝ) → q * (M * (Real.sqrt x * (1 + Real.log x) ^ 3)) ≤ ε * x := by
  exact eventually_level_sqrt_log_small_of_lt_half hM hε (by norm_num only)

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
