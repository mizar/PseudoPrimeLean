/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.UnconditionalLogOriginRegularization
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.ZeroInverseSquareTail

/-! # Unsmoothed primitive character sums under GRH -/

public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

/-- The dyadic cutoff lies between `sqrt x` and twice that value. Its
shell index times `log 2` is at most half the logarithm of `x`. -/
private theorem sqrt_dyadic_height {x : ℝ} (hx : 1 ≤ x) :
    ∃ n : ℕ,
      let H := 2 * (2 : ℝ) ^ n
      Real.sqrt x ≤ H ∧ H ≤ 2 * Real.sqrt x ∧ (n : ℝ) * Real.log 2 ≤ Real.log x / 2 := by
  have hx₀ := zero_lt_one.trans_le hx
  have hs := Real.sqrt_pos.mpr hx₀
  have h₂ := Real.log_pos (by norm_num only : (1 : ℝ) < 2)
  let v := Real.log (Real.sqrt x) / Real.log 2
  have hv : 0 ≤ v :=
    div_nonneg
      (Real.log_nonneg
        (by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx))
      h₂.le
  let n := ⌊v⌋₊
  have hn := (le_div_iff₀ h₂).mp (Nat.floor_le hv)
  have hn' := (div_lt_iff₀ h₂).mp (Nat.lt_floor_add_one v)
  have hH : 0 < 2 * (2 : ℝ) ^ n := mul_pos (by norm_num only) (pow_pos (by norm_num only) _)
  have hlog : Real.log (2 * (2 : ℝ) ^ n) = ((n : ℝ) + 1) * Real.log 2 := by
    rw [Real.log_mul (by norm_num only) (pow_ne_zero _ (by norm_num only)), Real.log_pow]
    ring
  refine ⟨n, ?_, ?_, ?_⟩
  · exact
      (Real.log_le_log_iff hs hH).mp
        (by
          rw [hlog]; exact hn'.le)
  · apply (Real.log_le_log_iff hH (mul_pos (by norm_num only) hs)).mp
    rw [hlog, Real.log_mul (by norm_num only) hs.ne']
    linarith only [hn]
  · change (n : ℝ) * Real.log 2 ≤ Real.log (Real.sqrt x) at hn
    rwa [Real.log_sqrt hx₀.le] at hn

/-- A nonprincipal primitive character of conductor `q ≤ x` has
unsmoothed Mangoldt sum of norm at most `2 * sqrt x * log x^2`
under GRH for `x ≥ 2^24`. The dyadic low-zero sum and the Poisson tail
are taken at a common height comparable to `sqrt x`. -/
theorem characterMangoldt_le_two_GRH {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hg : GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive) (hne : χ ≠ 1) {x : ℝ}
    (hx : 2 ^ 24 ≤ x) (hqx : (q : ℝ) ≤ x) :
    ‖Arithmetic.characterMangoldtSum x χ‖ ≤ 2 * Real.sqrt x * Real.log x ^ 2 := by
  let s := Real.sqrt x
  let L := Real.log x
  let b := x + s
  have hx₁ := (by norm_num only : (1 : ℝ) < 2 ^ 24).trans_le hx
  have hs := Real.sqrt_pos.mpr (zero_lt_one.trans hx₁)
  have hL : 16 ≤ L := by
    have hlog := Real.log_le_log (by norm_num only : (0 : ℝ) < 2 ^ 24) hx
    rw [Real.log_pow, Nat.cast_ofNat] at hlog
    linarith only [hlog, Real.log_two_gt_d9]
  have hL₀ : 0 ≤ L := by linarith only [hL]
  have hsL : 4096 ≤ s := by
    have h := Real.sqrt_le_sqrt hx
    rw [show (2 : ℝ) ^ 24 = 4096 ^ 2 by norm_num only, Real.sqrt_sq (by norm_num only)] at h
    exact h
  obtain ⟨n, hsH, hHs, hn⟩ := sqrt_dyadic_height hx₁.le
  let H := 2 * (2 : ℝ) ^ n
  have hH : 2 ≤ H := (by norm_num only : (2 : ℝ) ≤ 4096).trans (hsL.trans hsH)
  have hH₀ : 0 < H := zero_lt_two.trans_le hH
  have hq₀ : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hqlog := Real.log_le_log hq₀ hqx
  have h₂ : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have h₂' : Real.log 2 ≤ 7 / 10 := by linarith only [Real.log_two_lt_d9]
  have hn' : (n : ℝ) ≤ 3 / 4 * L := by
    have h := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg n)
    linarith only [h, hn]
  have hlow := completed_invNorm_le_dyadic_sum hq hg hp hne n
  rw [Real.log_mul hq₀.ne' (by norm_num only)] at hlow
  have hlinear : (n : ℝ) * Real.log q ≤ 3 / 4 * L ^ 2 := by
    nlinarith only [mul_le_mul hn' hqlog
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ q from (by decide : 1 ≤ 2).trans hq)))
        (mul_nonneg (by norm_num only) hL₀)]
  have hquadratic : Real.log 2 * (n : ℝ) * ((n : ℝ) - 1) / 2 ≤ 3 / 16 * L ^ 2 := by
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hh := mul_le_mul hn hn' hn₀ (by linarith only [hL] : 0 ≤ L / 2)
    have hc := mul_nonneg (by linarith only [h₂] : 0 ≤ Real.log 2) hn₀
    nlinarith only [hh, hc]
  have hlo :=
    hlow.trans
      (show _ ≤ (75 / 64 : ℝ) * L ^ 2 + (21 / 8) * L + 7 / 5 by
        nlinarith only [hlinear, hquadratic, hqlog, h₂', hn])
  have hb : b ≤ 2 * x := by
    have h := Real.sqrt_le_self_iff.mpr (Or.inr hx₁.le)
    dsimp only [b, s]
    linarith only [h]
  have hbl :=
    Real.log_le_log
      ((zero_lt_one.trans hx₁).trans_le (show x ≤ b from le_add_of_nonneg_right hs.le)) hb
  rw [Real.log_mul (by norm_num only) (zero_lt_one.trans hx₁).ne'] at hbl
  have hroot : Real.sqrt b + s ≤ (5 / 2 : ℝ) * H := by
    have hr := Real.sqrt_le_sqrt hb
    rw [Real.sqrt_mul (by norm_num only : (0 : ℝ) ≤ 2)] at hr
    have h₂s := Real.sqrt_le_sqrt (by norm_num only : (2 : ℝ) ≤ (3 / 2) ^ 2)
    rw [Real.sqrt_sq (by norm_num only)] at h₂s
    have hm := mul_le_mul_of_nonneg_right h₂s hs.le
    change Real.sqrt b ≤ Real.sqrt 2 * s at hr
    linarith only [hr, hm, hsH]
  have htail := (completed_normSq_tail_lt hq hg hp hne hH).le
  have hqH : Real.log ((q : ℝ) * H) ≤ (3 / 2 : ℝ) * L + 7 / 10 := by
    have h := Real.log_le_log hH₀ hHs
    rw [Real.log_mul (by norm_num only) hs.ne', Real.log_sqrt (zero_lt_one.trans hx₁).le] at h
    rw [Real.log_mul hq₀.ne' hH₀.ne']
    linarith only [h, hqlog, h₂']
  have htailLog : 0 ≤ Real.log ((q : ℝ) * H) := by
    apply Real.log_nonneg
    exact
      one_le_mul_of_one_le_of_one_le
        (by exact_mod_cast (show 1 ≤ q from (by decide : 1 ≤ 2).trans hq))
        ((by norm_num only : (1 : ℝ) ≤ 2).trans hH)
  have htop := mul_le_mul_of_nonneg_left htail (add_nonneg (Real.sqrt_nonneg b) hs.le)
  have htop' := htop.trans (mul_le_mul_of_nonneg_right hroot (div_nonneg htailLog hH₀.le))
  rw [mul_assoc, mul_div_cancel₀ _ hH₀.ne'] at htop'
  have hcorr := norm_log_sqrt_correction_le_three hq hg hp hne hx hqx
  have hsum := norm_characterMangoldt_le_zero_split hq hg hp hne hx₁ hH₀.le
  dsimp only at hcorr hsum
  refine hsum.trans ?_
  have hscalar : (75 / 64 : ℝ) * L ^ 2 + (59 / 8) * L + 7 ≤ 7 / 4 * L ^ 2 := by
    nlinarith only [hL, mul_nonneg hL₀ (sub_nonneg.mpr hL)]
  have h' := mul_le_mul_of_nonneg_left hscalar (add_nonneg hs.le zero_le_one)
  calc
    _ ≤ (s + 1) * ((75 / 64 : ℝ) * L ^ 2 + (59 / 8) * L + 7) := by
      apply mul_le_mul_of_nonneg_left _ (add_nonneg hs.le zero_le_one)
      linarith only [hlo, htop', hqH, hcorr, hbl, h₂']
    _ ≤ (s + 1) * (7 / 4 * L ^ 2) := h'
    _ ≤ _ := by
      have hm :=
        mul_le_mul_of_nonneg_right (show (s + 1) * (7 / 4) ≤ 2 * s by linarith only [hsL])
          (sq_nonneg L)
      simpa only [mul_assoc] using hm

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
