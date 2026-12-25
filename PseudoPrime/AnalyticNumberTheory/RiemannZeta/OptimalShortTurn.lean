/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortAmplitude
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortLog
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortCenter
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPhaseMove
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortMul

/-! # Computing the two shared endpoint rotations -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The endpoint offset is one millionth, hence one thousand billionths.
Its phase uses the same quadrant evaluator as the center. -/
@[expose]
def shortTurn (p : ℕ) : ℤ × ℤ :=
  shortAmplitude p (quarterPhase (shortIndex 1000 (shortLog p).1))

/-- For the tiny offset the floor and log errors are well below a
decimal phase tick of size 10^(-17). -/
private theorem turn_index {p : ℕ} (hp : 0 < p) (hu : p ≤ 1600) :
    let x := shortIndex 1000 (shortLog p).1
    (x : ℝ) / 10 ^ 24 ≤ 60000 ∧ |1 / 1000000 * Real.log p - (x : ℝ) / 10 ^ 24| ≤ 1 / 10 ^ 17 := by
  obtain ⟨hl, hh, he⟩ := short_log_ticks hp hu
  obtain ⟨ha, hb⟩ := short_index_bounds 1000 (shortLog p).1
  rw [Nat.cast_ofNat] at ha hb
  dsimp only
  rw [abs_le]
  exact ⟨by linarith only [ha, hl, he], by linarith only [ha, hl], by linarith only [hb, hh]⟩

/-- The decimal phase grid has enough spare precision to cover the
argument error before rounding the final rotated amplitude. -/
private theorem turn_phase {p : ℕ} (hp : 0 < p) (hu : p ≤ 1600) :
    ‖Analysis.rationalComplexCast
            (Analysis.gridPair (10 ^ 21) (quarterPhase (shortIndex 1000 (shortLog p).1))) -
          Complex.exp (↑(-(1 / 1000000 * Real.log p)) * Complex.I)‖ ≤
      31 / 10 ^ 17 := by
  obtain ⟨hx, he⟩ := turn_index hp hu
  have h := quarter_phase_error hx
  rw [mul_comm Complex.I, ← Complex.ofReal_ratCast, Rat.cast_div, Rat.cast_neg, Rat.cast_natCast,
    Rat.cast_pow, Rat.cast_ofNat, neg_div] at h
  rw [norm_sub_rev]
  refine
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (phase_character_le _ _) h).trans ?_)
  rw [neg_sub_neg, abs_sub_comm]
  linarith only [he]

/-- Isolate the real amplitude and phase of a positive integer power. -/
private theorem turn_split {p : ℕ} (hp : 0 < p) (δ : ℝ) :
    (p : ℂ) ^ (-(↑(1 / 2 : ℝ) + ↑δ * Complex.I)) =
      ↑((Real.sqrt p)⁻¹ : ℝ) * Complex.exp (↑(-(δ * Real.log p)) * Complex.I) := by
  have h := short_split hp δ 0
  rw [add_zero, Complex.ofReal_zero, zero_mul, add_zero, mul_comm (Complex.exp _)] at h
  rw [h, Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg p),
    Complex.ofReal_cpow (Nat.cast_nonneg p), Complex.ofReal_natCast, Complex.ofReal_neg (1 / 2)]

/-- The product of rounded amplitude and decimal phase has error
below 7 times 10^(-16). The exact phase has modulus one. -/
private theorem turn_product {p : ℕ} (hp : 0 < p) {a b : ℂ} (hb : ‖b‖ = 1)
    (ha : ‖a - b‖ ≤ 31 / 10 ^ 17) :
    ‖Complex.ofReal (shortRoot p / 10 ^ 21) * a - ↑((Real.sqrt p)⁻¹ : ℝ) * b‖ ≤ 7 / 10 ^ 16 := by
  let r := Complex.ofReal (shortRoot p / 10 ^ 21)
  let c := Complex.ofReal (Real.sqrt p)⁻¹
  have he : ‖r - c‖ ≤ 1 / 10 ^ 21 := by
    rw [show r - c = Complex.ofReal (shortRoot p / 10 ^ 21 - (Real.sqrt p)⁻¹) by
        rw [Complex.ofReal_sub],
      Complex.norm_real, Real.norm_eq_abs]
    exact short_root_error hp
  have hc : ‖c‖ ≤ 1 := by
    rw [show c = Complex.ofReal (Real.sqrt p)⁻¹ from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    apply inv_le_one_of_one_le₀
    rw [Real.le_sqrt (by norm_num only) (Nat.cast_nonneg p), one_pow]
    exact_mod_cast hp
  have hr : ‖r‖ ≤ 2 := by linarith only [norm_sub_norm_le r c, hc, he]
  change ‖r * a - c * b‖ ≤ _
  rw [show r * a - c * b = r * (a - b) + (r - c) * b by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hb, mul_one]
  exact
    (add_le_add (mul_le_mul hr ha (norm_nonneg _) (by norm_num only)) he).trans (by norm_num only)

/-- The right endpoint uses the negative small rotation. Rounding and
the two analytic errors fit one 48-bit unit. -/
theorem short_turn_error {p : ℕ} (hp : 0 < p) (hu : p ≤ 1600) :
    ‖shortDecode (shortTurn p) - (p : ℂ) ^ (-(↑(1 / 2 : ℝ) + ↑(1 / 1000000 : ℝ) * Complex.I))‖ ≤
      1 / 2 ^ 48 := by
  rw [shortTurn, turn_split hp]
  refine
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (short_amplitude_error p _)
            (turn_product hp (Complex.norm_exp_ofReal_mul_I _) (turn_phase hp hu))).trans
        ?_)
  norm_num only

/-- The opposite endpoint uses the conjugate integer pair, so the
square root and the short Taylor evaluation are shared. -/
@[expose]
def shortLeft (p : ℕ) : ℤ × ℤ :=
  ((shortTurn p).1, -(shortTurn p).2)

/-- Integer conjugation is exact on the binary grid. -/
private theorem short_left_decode (p : ℕ) :
    shortDecode (shortLeft p) = (starRingEnd ℂ) (shortDecode (shortTurn p)) := by
  apply Complex.ext
  · rw [Complex.conj_re, (short_coords _).1, (short_coords _).1]
    rfl
  · rw [Complex.conj_im, (short_coords _).2, (short_coords _).2]
    simp only [shortLeft, Int.cast_neg, neg_div]

/-- The exact powers at opposite offsets are conjugates because their
amplitude is real and their exponential arguments are opposite. -/
private theorem turn_conj {p : ℕ} (hp : 0 < p) (δ : ℝ) :
    (p : ℂ) ^ (-(↑(1 / 2 : ℝ) + ↑(-δ) * Complex.I)) =
      (starRingEnd ℂ) ((p : ℂ) ^ (-(↑(1 / 2 : ℝ) + ↑δ * Complex.I))) := by
  rw [turn_split hp, turn_split hp, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, neg_mul, neg_neg, Complex.ofReal_neg, neg_mul_neg]

/-- The shared conjugate gives the same one-unit bound on the left. -/
theorem short_left_error {p : ℕ} (hp : 0 < p) (hu : p ≤ 1600) :
    ‖shortDecode (shortLeft p) - (p : ℂ) ^ (-(↑(1 / 2 : ℝ) + ↑(-(1 / 1000000 : ℝ)) * Complex.I))‖ ≤
      1 / 2 ^ 48 := by
  rw [short_left_decode, turn_conj hp, ← map_sub, Complex.norm_conj]
  exact short_turn_error hp hu

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
