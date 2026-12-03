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

/-- A positive excess in the log conductor contributes at most that excess
to the correction over the square-root interval. -/
private theorem sqrt_interval_correction_excess {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hg : GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) {x Q : ℝ} (hx : 2 ^ 24 ≤ x) (hQ : 0 ≤ Q) (hqlog : Real.log q ≤ Real.log x + Q) :
    let b := x + Real.sqrt x
    ‖(dirichletLogResidueAt hne b 0 - dirichletLogResidueAt hne x 0) +
          (logarithmicTrivialCorrection χ b - logarithmicTrivialCorrection χ x)‖ ≤
      3 + Q := by
  let s := Real.sqrt x
  let b := x + s
  have hx₂ := (by norm_num only : (2 : ℝ) ≤ 2 ^ 24).trans hx
  have hx₀ := zero_lt_two.trans_le hx₂
  have hs := Real.sqrt_pos.mpr hx₀
  have hxb : x ≤ b := le_add_of_nonneg_right hs.le
  have hsL := Real.sqrt_le_sqrt hx
  rw [show (2 : ℝ) ^ 24 = 4096 ^ 2 by norm_num only, Real.sqrt_sq (by norm_num only)] at hsL
  change 4096 ≤ s at hsL
  have hlog := Real.log_le_sub_one_of_pos (div_pos hs (by norm_num only : (0 : ℝ) < 4096))
  rw [Real.log_div hs.ne' (by norm_num only : (4096 : ℝ) ≠ 0),
    show Real.log s = Real.log x / 2 from Real.log_sqrt hx₀.le,
    show (4096 : ℝ) = 2 ^ (12 : ℕ) by norm_num only, Real.log_pow, Nat.cast_ofNat] at hlog
  have hls : Real.log x ≤ s / 16 := by linarith only [hlog, hsL, Real.log_two_lt_d9]
  have hsq : s ^ 2 = x := Real.sq_sqrt hx₀.le
  have hsle : s ≤ x := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith only [hx₂]))
  have hbl : Real.log b ≤ 2 * Real.log x := by
    have hb : b ≤ x ^ 2 := by
      dsimp only [b]
      nlinarith only [hsle, mul_nonneg hx₀.le (sub_nonneg.mpr hx₂)]
    have h := Real.log_le_log (hx₀.trans_le hxb) hb
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hA : 270 + 2 * (2 * Real.log q + 152 / 5) + Real.log b ≤ (1 + Q) * s := by
    nlinarith only [hbl, hqlog, hls, hsL, mul_nonneg hQ (show 0 ≤ s - 4 by linarith only [hsL])]
  have hratio := Real.log_le_sub_one_of_pos (div_pos (hx₀.trans_le hxb) hx₀)
  have hratio' : Real.log (b / x) ≤ 1 / s := by
    refine hratio.trans_eq ?_
    dsimp only [b]
    rw [add_div, div_self hx₀.ne', add_sub_cancel_left, ← hsq, pow_two]
    simpa only [mul_one] using mul_div_mul_left (1 : ℝ) s hs.ne'
  have hl := Real.log_nonneg ((one_le_div hx₀).mpr hxb)
  have h := norm_log_interval_correction_GRH hq hg hp hne hx₂ hxb
  have hm := mul_le_mul hA hratio' hl (mul_nonneg (by linarith only [hQ]) hs.le)
  rw [mul_assoc, mul_one_div, div_self hs.ne', mul_one] at hm
  exact h.trans (by linarith only [hm])

/-- Keep the conductor excess separate in the square-root-height estimate. -/
private theorem characterMangoldt_le_excess {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hg : GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) {x Q : ℝ} (hx : 2 ^ 24 ≤ x) (hQ : 0 ≤ Q) (hqlog : Real.log q ≤ Real.log x + Q) :
    ‖Arithmetic.characterMangoldtSum x χ‖ ≤
      let L := Real.log x
      (Real.sqrt x + 1) * ((75 / 64) * L ^ 2 + (59 / 8) * L + 7 + (15 / 16 * L + 11 / 2) * Q) := by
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
  have h₂ : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have h₂' : Real.log 2 ≤ 7 / 10 := by linarith only [Real.log_two_lt_d9]
  have hn' : (n : ℝ) ≤ 3 / 4 * L := by
    have h := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg n)
    linarith only [h, hn]
  have hlow := completed_invNorm_le_dyadic_sum hq hg hp hne n
  rw [Real.log_mul hq₀.ne' (by norm_num only)] at hlow
  have hlinear : (n : ℝ) * Real.log q ≤ 3 / 4 * L * (L + Q) := by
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
      (show _ ≤ (75 / 64 : ℝ) * L ^ 2 + (21 / 8) * L + 7 / 5 + (15 / 16 * L + 2) * Q by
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
  have hqH : Real.log ((q : ℝ) * H) ≤ (3 / 2 : ℝ) * L + 7 / 10 + Q := by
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
  have hcorr := sqrt_interval_correction_excess hq hg hp hne hx hQ hqlog
  have hsum := norm_characterMangoldt_le_zero_split hq hg hp hne hx₁ hH₀.le
  dsimp only at hcorr hsum
  apply hsum.trans
  apply mul_le_mul_of_nonneg_left _ (add_nonneg hs.le zero_le_one)
  linarith only [hlo, htop', hqH, hcorr, hbl, h₂']

/-- The explicit GRH cost for a primitive nonprincipal character of conductor q
at x. The last term charges only the excess of the log conductor over log x. -/
noncomputable def characterMangoldtBudget (q : ℕ) (x : ℝ) : ℝ :=
  let L := Real.log x
  let Q := max L (Real.log q) - L
  (Real.sqrt x + 1) * ((75 / 64) * L ^ 2 + (59 / 8) * L + 7 + (15 / 16 * L + 11 / 2) * Q)

/-- When the conductor logarithm is at least the sample logarithm, the
conductor excess in the explicit GRH budget is their difference. -/
theorem characterMangoldt_budget_of_log_le {q : ℕ} {x : ℝ} (h : Real.log x ≤ Real.log q) :
    characterMangoldtBudget q x =
      (Real.sqrt x + 1) *
        ((75 / 64) * Real.log x ^ 2 + (59 / 8) * Real.log x + 7 +
          (15 / 16 * Real.log x + 11 / 2) * (Real.log q - Real.log x)) := by
  simp only [characterMangoldtBudget, max_eq_right h]

/-- Under GRH the primitive character Mangoldt sum is bounded by the explicit
budget from height 2^24 onward, with the excess conductor cost kept separate. -/
theorem characterMangoldt_le_budget {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hg : GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive) (hne : χ ≠ 1) {x : ℝ}
    (hx : 2 ^ 24 ≤ x) : ‖Arithmetic.characterMangoldtSum x χ‖ ≤ characterMangoldtBudget q x := by
  let Q := max (Real.log x) (Real.log q) - Real.log x
  have hQ : 0 ≤ Q := sub_nonneg.mpr (le_max_left _ _)
  have hqlog : Real.log q ≤ Real.log x + Q := by
    dsimp only [Q]
    rw [add_sub_cancel]
    exact le_max_right _ _
  exact characterMangoldt_le_excess hq hg hp hne hx hQ hqlog

/-- For x ≥ 2^24, the explicit budget is bounded by the simpler expression using
the maximum of the two logarithms. This gives a short interface for consumers. -/
theorem characterMangoldt_budget_le {q : ℕ} {x : ℝ} (hx : 2 ^ 24 ≤ x) :
    characterMangoldtBudget q x ≤
      2 * Real.sqrt x * (Real.log x * max (Real.log x) (Real.log q)) := by
  let s := Real.sqrt x
  let L := Real.log x
  let Q := max L (Real.log q) - L
  have hQ : 0 ≤ Q := sub_nonneg.mpr (le_max_left _ _)
  have hL : 16 ≤ L := by
    have hlog := Real.log_le_log (by norm_num only : (0 : ℝ) < 2 ^ 24) hx
    rw [Real.log_pow, Nat.cast_ofNat] at hlog
    linarith only [hlog, Real.log_two_gt_d9]
  have hL₀ : 0 ≤ L := by linarith only [hL]
  have hsL : 4096 ≤ s := by
    have h := Real.sqrt_le_sqrt hx
    rw [show (2 : ℝ) ^ 24 = 4096 ^ 2 by norm_num only, Real.sqrt_sq (by norm_num only)] at h
    exact h
  have hbase : (75 / 64 : ℝ) * L ^ 2 + 59 / 8 * L + 7 ≤ 7 / 4 * L ^ 2 := by
    nlinarith only [hL, mul_nonneg hL₀ (sub_nonneg.mpr hL)]
  have hcoef : 15 / 16 * L + 11 / 2 ≤ 7 / 4 * L := by linarith only [hL]
  have hscalar :
    (75 / 64 : ℝ) * L ^ 2 + (59 / 8) * L + 7 + (15 / 16 * L + 11 / 2) * Q ≤
      7 / 4 * (L ^ 2 + L * Q) := by
    nlinarith only [hbase, mul_le_mul_of_nonneg_right hcoef hQ]
  calc
    _ ≤ (s + 1) * (7 / 4 * (L ^ 2 + L * Q)) :=
      mul_le_mul_of_nonneg_left hscalar (add_nonneg (Real.sqrt_nonneg x) zero_le_one)
    _ ≤ 2 * s * (L ^ 2 + L * Q) := by
      have hm :=
        mul_le_mul_of_nonneg_right (show (s + 1) * (7 / 4) ≤ 2 * s by linarith only [hsL])
          (add_nonneg (sq_nonneg L) (mul_nonneg hL₀ hQ))
      simpa only [mul_assoc] using hm
    _ = _ := by
      dsimp only [Q, L, s]; ring

/-- Under GRH the unsmoothed Mangoldt sum for a nonprincipal primitive
character at x ≥ 2^24 is bounded with only linear dependence on log q.
The conductor q need not be below x. -/
theorem characterMangoldt_log_conductor {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hg : GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive) (hne : χ ≠ 1) {x : ℝ}
    (hx : 2 ^ 24 ≤ x) :
    ‖Arithmetic.characterMangoldtSum x χ‖ ≤
      2 * Real.sqrt x * (Real.log x * max (Real.log x) (Real.log q)) :=
  (characterMangoldt_le_budget hq hg hp hne hx).trans (characterMangoldt_budget_le hx)

/-- A nonprincipal primitive character of conductor q ≤ x has
unsmoothed Mangoldt sum of norm at most 2 sqrt(x) log(x)^2
under GRH for x ≥ 2^24. -/
theorem characterMangoldt_le_two_GRH {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hg : GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive) (hne : χ ≠ 1) {x : ℝ}
    (hx : 2 ^ 24 ≤ x) (hqx : (q : ℝ) ≤ x) :
    ‖Arithmetic.characterMangoldtSum x χ‖ ≤ 2 * Real.sqrt x * Real.log x ^ 2 := by
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos q)) hqx
  simpa only [max_eq_left hlog, pow_two] using characterMangoldt_log_conductor hq hg hp hne hx

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
